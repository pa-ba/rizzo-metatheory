import Rizzo.Equality.Calc.Cast
import Rizzo.Util.Check
import Rizzo.Equality.Calc.Normalize

/-!
The side goals of the step engine: typing and closedness (by the checker), usage and
dup bounds, substitution conditions, `decide`, `omega` and assumption. Usage and
dup bounds are proved from generated per-constructor equations, so the kernel never
unfolds `Term.usage`/`Term.dup`. A type nothing determines defaults to `𝟭`.
-/

open Lean Meta Elab Tactic

namespace EqCalc

-------------------------
-- Side goals          --
-------------------------

/-- A term argument with no metavariables left. -/
def ready (e : Expr) : MetaM Bool := return !(← instantiateMVars e).hasExprMVar

/-- The generated lemma about an atom, if there is one. -/
def atomLemma? (t : Expr) (suffix : String) : MetaM (Option Name) := do
  let some c := headConst? t | return none
  unless isAtom (← getEnv) c do return none
  let n := c.appendAfter suffix
  return if (← getEnv).contains n then some n else none

/-- A proof of `p` by the lemma `l`, its arguments found by unification. -/
def byLemma? (l : Name) (p : Expr) : MetaM (Option Expr) := do
  let lem ← mkConstFresh l
  let (args, _, ty) ← forallMetaTelescope (← inferType lem)
  if ← isDefEq ty p then return some (← instantiateMVars (mkAppN lem args)) else return none

/-- `NoVar` from an upper bound on the usage of the variable. -/
theorem noVar_of_usage_le {k} {t : _root_.Term} {v} : t.usage k false ≤ v → v ≤ .zero → t.NoVar k :=
  fun h hv => Usage.le_trans h hv

/-- `NowOnly` from an upper bound on the usage of the variable. -/
theorem nowOnly_of_usage_le {k} {t : _root_.Term} {v} : t.usage k false ≤ v → v ≤ .many →
    t.NowOnly k :=
  fun h hv => Usage.le_trans h hv

/-- `Affine` from an upper bound on the usage of the variable. -/
theorem affine_of_usage_le {k} {t : _root_.Term} {v} : t.usage k false ≤ v → v ≤ .one →
    t.Affine k :=
  fun h hv => Usage.le_trans h hv

/-- The usage at a variable: at most once. -/
theorem ite_one_zero_le_one {p : Prop} [Decidable p] :
    (if p then Usage.one else Usage.zero) ≤ Usage.one := by
  split <;> decide

/-- The usage at another variable: none. -/
theorem ite_one_zero_le_zero {p : Prop} [Decidable p] : ¬p →
    (if p then Usage.one else Usage.zero) ≤ Usage.zero :=
  fun h => Usage.ite_one_zero_le_zero.mpr h

/-- The usage predicates: the predicate, its level, and the lemma proving it from a bound. -/
def usagePreds : List (Name × Usage × Name) :=
  [(``Term.NoVar, .zero, ``noVar_of_usage_le), (``Term.NowOnly, .many, ``nowOnly_of_usage_le),
   (``Term.Affine, .one, ``affine_of_usage_le)]

/-- A usage as an expression. -/
def usageExpr : Usage → Expr
  | .zero => mkConst ``Usage.zero
  | .one => mkConst ``Usage.one
  | .many => mkConst ``Usage.many
  | .thunk => mkConst ``Usage.thunk

/-- `a ≤ b` between usages, built without instance synthesis. -/
def mkUsageLe (a b : Expr) : Expr :=
  mkApp4 (mkConst ``LE.le [Level.zero]) (mkConst ``Usage) (mkConst ``Usage.instLE) a b

/-- A proof of `a ≤ b` between known usages, by `Usage.le_of_ble` on their ranks. -/
def leOfBle (a b : Usage) : Expr :=
  mkApp3 (mkConst ``Usage.le_of_ble) (usageExpr a) (usageExpr b) (boolRefl true)

/-- `Term.usage k fn t`. -/
def mkUsage (k : Nat) (fn : Bool) (t : Expr) : Expr :=
  mkApp3 (mkConst ``Term.usage) (mkNatLit k) (toExpr fn) t

/-- `Term.dup n t`. -/
def mkDup (n : Nat) (t : Expr) : Expr := mkApp2 (mkConst ``Term.dup) (mkNatLit n) t

/-- The usage that an expression is, if it is one. -/
def usageOf? (e : Expr) : Option Usage :=
  if e.isConstOf ``Usage.zero then some .zero
  else if e.isConstOf ``Usage.one then some .one
  else if e.isConstOf ``Usage.many then some .many
  else if e.isConstOf ``Usage.thunk then some .thunk
  else none

/-- The name of the generated equation of `Term.usage` at constructor `c` and flag `fn`. -/
def usageLemmaName (c : Name) (fn : Bool) : Name :=
  `EqCalc.usageLemma ++ .mkSimple c.getString! ++ .mkSimple (toString fn)

/-- The clause equation of `f` at constructor `c`, as statement `∀ ns xs, lhs ns xs = R ns xs`
and proof; `none` if no equation of `f` has that left-hand side. -/
def eqnLemma? (f c : Name) (ps : Array Name) (lhs : Array Expr → Array Expr → Expr) :
    MetaM (Option (Expr × Expr)) := do
  let some eqns ← getEqnsFor? f | throwError "no equations for {f}"
  forallTelescope (← inferType (mkConst c)) fun xs _ =>
    withLocalDeclsDND (ps.map (·, mkConst ``Nat)) fun ns => do
      let lhs := lhs ns xs
      for eq in eqns do
        let (args, _, ty) ← forallMetaTelescopeReducing (← inferType (mkConst eq))
        let some (_, l, r) := ty.eq? | continue
        if ← withReducible (isDefEq l lhs) then
          let r ← instantiateMVars r
          let prf ← instantiateMVars (mkAppN (mkConst eq) args)
          if r.hasExprMVar || prf.hasExprMVar then continue
          return some (← mkForallFVars (ns ++ xs) (← mkEq lhs r), ← mkLambdaFVars (ns ++ xs) prf)
      return none

/-- The instance of the equation `eqn` at `args`, and its right-hand side. -/
def eqnInstance (eqn : Name) (args : Array Expr) : MetaM (Expr × Expr) := do
  let ty ← instantiateForall (← getConstInfo eqn).type args
  let some (_, _, r) := ty.eq? | throwError "{eqn} is not an equation"
  return (mkAppN (mkConst eqn) args, r)

/- The equations of `Term.usage` per constructor: proofs built from them avoid unfolding
`Term.usage` in the kernel, which is several times slower. -/
run_meta do
  let some (.inductInfo ii) := (← getEnv).find? ``_root_.Term | throwError "no Term"
  for c in ii.ctors do
    for fn in [false, true] do
      let some (type, value) ← eqnLemma? ``Term.usage c #[`k] fun ks xs =>
          mkApp3 (mkConst ``Term.usage) ks[0]! (toExpr fn) (mkAppN (mkConst c) xs)
        | throwError "no equation of Term.usage at {c}"
      addDecl <| .thmDecl { name := usageLemmaName c fn, levelParams := [], type, value }

mutual

/-- An upper bound `v` on the usage of variable `k` in the evaluated term `t`, with a proof
of `t.usage k fn ≤ v` (cached). Exact unless a variable index is unknown. -/
partial def usageBound (k : Nat) (fn : Bool) (t : Expr) : MetaM (Usage × Expr) := do
  let store? ← if t.hasExprMVar then pure none else checkStore?
  if let some store := store? then
    if let some r := (← store.get).usage.get? (k, fn, t) then return r
  let (v, prf) ← usageBoundCore k fn t
  let prf ← mkExpectedTypeHint prf (mkUsageLe (mkUsage k fn t) (usageExpr v))
  if let some store := store? then
    unless prf.hasExprMVar do
      store.modify fun st => { st with usage := st.usage.insert (k, fn, t) (v, prf) }
  return (v, prf)

partial def usageBoundCore (k : Nat) (fn : Bool) (t : Expr) : MetaM (Usage × Expr) := do
  let lhs := mkUsage k fn t
  if let some l ← atomLemma? t "_usage" then
    if let some h ← byLemma? l (← mkEq lhs (mkConst ``Usage.zero)) then
      return (.zero, mkApp4 (mkConst ``Usage.le_of_eq_of_le) lhs (mkConst ``Usage.zero)
        (mkConst ``Usage.zero) h |>.app (mkApp (mkConst ``Usage.le_refl) (mkConst ``Usage.zero)))
  match termCtor? t with
  | some (c, args) =>
      let (eq, rhs) ← eqnInstance (usageLemmaName c fn) (#[mkNatLit k] ++ args)
      let (v, hr) ← usageBoundRhs rhs
      return (v, mkAppN (mkConst ``Usage.le_of_eq_of_le) #[lhs, rhs, usageExpr v, eq, hr])
  | none =>
      -- a definition that is neither a constructor nor an atom, such as `letIn`
      let some t' ← unfoldDefinition? t | throwError "cannot bound the usage of a variable in{indentExpr t}"
      let (v, h) ← usageBound k fn t'
      return (v, h)

/-- An upper bound on the right-hand side of an equation of `Term.usage`, with a proof. -/
partial def usageBoundRhs (e : Expr) : MetaM (Usage × Expr) := do
  let typed (v : Usage) (prf : Expr) : MetaM (Usage × Expr) := do
    return (v, ← mkExpectedTypeHint prf (mkUsageLe e (usageExpr v)))
  if let some v := usageOf? e then return (v, mkApp (mkConst ``Usage.le_refl) e)
  if e.isAppOfArity ``Term.usage 3 then
    let args := e.getAppArgs
    let some k ← natVal? args[0]! | throwError "an index that is not known:{indentExpr e}"
    let fn := args[1]!.isConstOf ``Bool.true
    let (v, h) ← usageBound k fn args[2]!
    return (v, h)
  if e.isAppOfArity ``HAdd.hAdd 6 then
    let a := e.appFn!.appArg!
    let b := e.appArg!
    let (va, ha) ← usageBoundRhs a
    let (vb, hb) ← usageBoundRhs b
    return ← typed (va + vb)
      (mkAppN (mkConst ``Usage.add_le_add) #[a, b, usageExpr va, usageExpr vb, ha, hb])
  if e.isAppOfArity ``Max.max 4 then
    let a := e.appFn!.appArg!
    let b := e.appArg!
    let (va, ha) ← usageBoundRhs a
    let (vb, hb) ← usageBoundRhs b
    return ← typed (max va vb)
      (mkAppN (mkConst ``Usage.max_le_max) #[a, b, usageExpr va, usageExpr vb, ha, hb])
  if e.isAppOfArity ``Usage.later 1 then
    let a := e.appArg!
    let (va, ha) ← usageBoundRhs a
    return ← typed va.later (mkAppN (mkConst ``Usage.later_le_later) #[a, usageExpr va, ha])
  -- `recur` steps: `va + va` if the functor is strongly polynomial (by kernel computation)
  if e.isAppOfArity ``Usage.steps 3 then
    let args := e.getAppArgs
    let (p, inst, a) := (args[0]!, args[1]!, args[2]!)
    let (va, ha) ← usageBoundRhs a
    if let some hp ← decideProof? p inst then
      return ← typed (va + va)
        (mkAppN (mkConst ``Usage.steps_le_add) #[p, inst, a, usageExpr va, hp, ha])
    return ← typed va.later
      (mkAppN (mkConst ``Usage.steps_le_later_of) #[p, inst, a, usageExpr va, ha])
  if e.isAppOfArity ``ite 5 then
    let p := e.getAppArgs[1]!
    let inst := e.getAppArgs[2]!
    if p.isAppOfArity ``Eq 3 then
      if let (some x, some k) := (← natVal? p.appFn!.appArg!, ← natVal? p.appArg!) then
        if x != k then
          let ne := mkApp3 (mkConst ``of_decide_eq_false) p inst (boolRefl false)
          return (.zero, mkApp3 (mkConst ``ite_one_zero_le_zero) p inst ne)
    return (.one, mkApp2 (mkConst ``ite_one_zero_le_one) p inst)
  throwError "cannot bound the usage{indentExpr e}"

end

/-- Prove `NoVar k`, `NowOnly k` or `Affine k` of an evaluated term by bounding the usage. -/
def proveUsagePred (p : Expr) : MetaM Expr := do
  let p ← instantiateMVars p
  if let some prf ← cachedProp? p then return prf
  let some (_, level, lem) := usagePreds.find? fun (pred, _, _) => p.isAppOfArity pred 2
    | throwError "not a side condition on the uses of a variable:{indentExpr p}"
  let args := p.getAppArgs
  let some k ← natVal? args[0]! | throwError "cannot prove{indentExpr p}"
  let t := args[1]!
  let (v, h) ← usageBound k false t
  unless decide (v ≤ level) do throwError "cannot prove{indentExpr p}"
  let prf := mkAppN (mkConst lem) #[args[0]!, t, usageExpr v, h, leOfBle v level]
  rememberProp p prf
  return prf

/-- Prove `Ctx.Closed Γ₀` for a list literal. -/
partial def proveCtxClosed (g : MVarId) : TacticM Unit := do
  let ty ← instantiateMVars (← g.getType)
  let Γ ← whnfR ty.appArg!
  if Γ.isAppOfArity ``List.nil 1 then
    g.assign (mkConst ``Ctx.Closed.nil)
  else
    let gs ← g.apply (mkConst ``Ctx.Closed.cons) { newGoals := .nonDependentOnly }
    for g' in gs do
      let ty' ← instantiateMVars (← g'.getType)
      if ty'.isAppOf ``Ctx.Closed then proveCtxClosed g' else solveWf g'

/-- Is `T` a value type, by its formers or a hypothesis? Not yet if it has metavariables. -/
partial def isValueTypeE (T : Expr) : MetaM Bool := do
  let T ← whnf (← instantiateMVars T)
  if T.hasExprMVar then return false
  match T.getAppFnArgs with
  | (``Typ.unit, #[]) | (``Typ.var, #[_]) => return true
  | (``Typ.prod, #[A, B]) | (``Typ.sum, #[A, B]) => return (← isValueTypeE A) && (← isValueTypeE B)
  | (``Typ.mu, #[A]) => isValueTypeE A
  | _ => (← getLCtx).anyM fun d => do
      if d.isImplementationDetail then return false
      let ty ← whnfR (← instantiateMVars d.type)
      if ty.isAppOfArity ``Typ.IsValueType 1 then withNewMCtxDepth (isDefEq ty.appArg! T)
      else return false

----------------------------------
-- The duplicability of a term --
----------------------------------

/-- The count of an equation of `Term.dup`: `0`, `n + 1`, or any `n`. -/
inductive CountKind where
  | zero | succ | any
  deriving BEq

def CountKind.name : CountKind → String
  | .zero => "zero"
  | .succ => "succ"
  | .any => "any"

def CountKind.count (kind : CountKind) (n : Expr) : Expr :=
  match kind with
  | .zero => mkNatLit 0
  | .succ => mkApp (mkConst ``Nat.succ) n
  | .any => n

/-- The name of the generated equation of `Term.dup` at constructor `c`. -/
def dupLemmaName (c : Name) (kind : CountKind) : Name :=
  `EqCalc.dupLemma ++ .mkSimple c.getString! ++ .mkSimple kind.name

/- The equations of `Term.dup` per constructor (split at `0`/`n + 1` where the clause
looks at the count), so the kernel need not unfold `Term.dup`. -/
run_meta do
  let some (.inductInfo ii) := (← getEnv).find? ``_root_.Term | throwError "no Term"
  for c in ii.ctors do
    let lemma? (kind : CountKind) :=
      eqnLemma? ``Term.dup c (if kind == .zero then #[] else #[`n]) fun ns xs =>
        mkApp2 (mkConst ``Term.dup) (kind.count (ns[0]?.getD (mkNatLit 0))) (mkAppN (mkConst c) xs)
    let lemmas ← match ← lemma? .any with
      | some l => pure [(CountKind.any, l)]
      | none => [CountKind.zero, .succ].mapM fun kind => do
          let some l ← lemma? kind | throwError "no equation of Term.dup at {c}"
          return (kind, l)
    for (kind, type, value) in lemmas do
      addDecl <| .thmDecl { name := dupLemmaName c kind, levelParams := [], type, value }

/-- The equation of `Term.dup` at `c` for count `n`: kind, leading arguments, count. -/
def dupLemmaFor (c : Name) (n : Nat) : MetaM (CountKind × Array Expr × Expr) := do
  if (← getEnv).contains (dupLemmaName c .any) then
    return (.any, #[mkNatLit n], mkNatLit n)
  if n == 0 then return (.zero, #[], mkNatLit 0)
  return (.succ, #[mkNatLit (n - 1)], mkApp (mkConst ``Nat.succ) (mkNatLit (n - 1)))

mutual

/-- A lower bound `v` on `t.dup n` for the evaluated term `t`, with a proof (cached).
Signals and folds are taken apart by hand (`dup_sig_never`, `dup_recur`), since
their equations test the tail or functor; otherwise falls back to `1`. -/
partial def dupBound (n : Nat) (t : Expr) : MetaM (Usage × Expr) := do
  let store? ← if t.hasExprMVar then pure none else checkStore?
  if let some store := store? then
    if let some r := (← store.get).dup.get? (n, t) then return r
  let (v, prf) ← dupBoundCore n t
  let prf ← mkExpectedTypeHint prf (mkUsageLe (usageExpr v) (mkDup n t))
  if let some store := store? then
    unless prf.hasExprMVar do
      store.modify fun st => { st with dup := st.dup.insert (n, t) (v, prf) }
  return (v, prf)

partial def dupBoundCore (n : Nat) (t : Expr) : MetaM (Usage × Expr) := do
  match termCtor? t with
  | some (``Term.sig, #[A, s, d]) =>
      if n == 0 && (ctorArgs? ``Term.never d).isSome then
        let (v, h) ← dupBound 0 s
        return (v, mkAppN (mkConst ``Usage.le_of_le_of_eq)
          #[usageExpr v, mkDup 0 s, mkDup 0 t, h, mkApp2 (mkConst ``Term.dup_sig_never) A s])
      return (.one, mkApp2 (mkConst ``Term.one_le_dup) t (mkNatLit n))
  | some (``Term.recur, #[F, B, s, u]) =>
      if n == 0 then
        if let some hF ← decideProof? (mkApp (mkConst ``Typ.Polynomial) F)
            (mkApp (mkConst ``Typ.Polynomial.decidable) F) then
          let eq := mkAppN (mkConst ``Term.dup_recur) #[F, B, s, u, hF]
          let some (_, lhs, rhs) := (← inferType eq).eq? | throwError "not an equation"
          let (v, hr) ← dupBoundRhs rhs
          return (v, mkAppN (mkConst ``Usage.le_of_le_of_eq) #[usageExpr v, rhs, lhs, hr, eq])
      return (.one, mkApp2 (mkConst ``Term.one_le_dup) t (mkNatLit n))
  | some (c, args) =>
      let (kind, ns, count) ← dupLemmaFor c n
      let (eq, rhs) ← eqnInstance (dupLemmaName c kind) (ns ++ args)
      let (v, hr) ← dupBoundRhs rhs
      let lhs := mkApp2 (mkConst ``Term.dup) count t
      return (v, mkAppN (mkConst ``Usage.le_of_le_of_eq) #[usageExpr v, rhs, lhs, hr, eq])
  | none =>
      if isAtomApp (← getEnv) t then
        if let some d ← unfoldDefinition? t then
          return ← dupBound n (← evalT d)
      return (.one, mkApp2 (mkConst ``Term.one_le_dup) t (mkNatLit n))

/-- A lower bound on the right-hand side of an equation of `Term.dup`, with a proof. -/
partial def dupBoundRhs (e : Expr) : MetaM (Usage × Expr) := do
  if let some v := usageOf? e then return (v, mkApp (mkConst ``Usage.le_refl) e)
  if e.isAppOfArity ``Term.dup 2 then
    let some n ← natVal? e.appFn!.appArg! | throwError "a count that is not known:{indentExpr e}"
    return ← dupBound n e.appArg!
  if e.isAppOfArity ``Min.min 4 then
    let a := e.appFn!.appArg!
    let b := e.appArg!
    let (va, ha) ← dupBoundRhs a
    let (vb, hb) ← dupBoundRhs b
    let prf := mkAppN (mkConst ``Usage.min_le_min) #[usageExpr va, usageExpr vb, a, b, ha, hb]
    return (min va vb, ← mkExpectedTypeHint prf (mkUsageLe (usageExpr (min va vb)) e))
  throwError "cannot bound the duplicability{indentExpr e}"

end

/-- A lower bound on `u.dupAt T` from the duplicability of `u` alone, with a proof. -/
def dupAtBound (T u : Expr) : MetaM (Usage × Expr) := do
  let gat := mkApp2 (mkConst ``Term.dupAt) T u
  let (v, h) ← dupBound 0 u
  return (v, mkAppN (mkConst ``Usage.le_trans)
    #[usageExpr v, mkDup 0 u, gat, h,
      mkApp2 (mkConst ``Term.dup_le_dupAt) u T])

/-- `u.dupAt T` as far as known: at least `ω` at a known value type. -/
def dupAtKnown (T u : Expr) : MetaM Usage := do
  let g ← dupE 0 u
  if decide (Usage.many ≤ g) then return g
  if ← isValueTypeE T then return .many
  return g

/-- Does body `b` use variable `0` (of type `T`) no more than `u` supplies? -/
def dupLeHolds (T b u : Expr) : MetaM Bool := do
  let g ← dupAtKnown T u
  if g == .thunk then return true
  return decide ((← usageE 0 false b) ≤ g)

/-- A usage or a duplicability as the paper writes it. -/
def usageStr : Usage → String
  | .zero => "0"
  | .one => "1"
  | .many => "ω"
  | .thunk => "Ω"

/-- The error message: `u` of dup `G` may not replace a variable of usage `U`. -/
def dupMsg (names : List String) (u : Expr) (G U : Usage) : MetaM MessageData :=
  return m!"the term{indentD (← ppTerm names u)}\nof dup {usageStr G} may not replace a variable of usage {usageStr U}"

/-- Prove `t.Stable n` by a hypothesis or a dup bound `Ω`. -/
def proveStable (g : MVarId) (names : List String := []) : MetaM Unit := do
  if ← g.assumptionCore then return
  let ty ← instantiateMVars (← g.getType)
  let some n ← natVal? ty.appFn!.appArg! | throwError "a count that is not known:{indentExpr ty}"
  let t ← evalT ty.appArg!
  let (v, h) ← dupBound n t
  unless v == .thunk do
    throwError "the term{indentD (← ppTerm names t)}\nof dup {usageStr v} is not stable"
  let g ← g.replaceTargetDefEq (mkApp2 (mkConst ``Term.Stable) (mkNatLit n) t)
  g.assign (mkApp3 (mkConst ``Term.Stable.of_thunk_le) t (mkNatLit n) h)

/-- Prove `Typ.IsValueType T` by a hypothesis or `decide`. -/
def proveValueType (g : MVarId) : TacticM Unit := do
  if ← g.assumptionCore then return
  let ty ← instantiateMVars (← g.getType)
  unless ← isValueTypeE ty.appArg! do throwError "not a value type:{indentExpr ty.appArg!}"
  let gs ← Tactic.run g (evalTactic (← `(tactic| decide)))
  unless gs.isEmpty do throwError "cannot prove{indentExpr ty}"

/-- Prove `x ≤ u.dupAt T`, the side condition of β: from the duplicability of `u`, or `ω` at a data
type. -/
def proveDupLe (x T u : Expr) (names : List String) : TacticM Expr := do
  let (G, hG) ← dupAtBound T u
  let gat := mkApp2 (mkConst ``Term.dupAt) T u
  let trans (a b c h₁ h₂ : Expr) : Expr := mkAppN (mkConst ``Usage.le_trans) #[a, b, c, h₁, h₂]
  if G == .thunk then
    return trans x (usageExpr .thunk) gat (mkApp (mkConst ``Usage.le_thunk) x) hG
  let (U, hU) ← usageBoundRhs x
  if decide (U ≤ G) then
    return trans x (usageExpr U) gat hU (trans (usageExpr U) (usageExpr G) gat (leOfBle U G) hG)
  if decide (U ≤ .many) then
    if ← isValueTypeE T then
      let hD ← mkFreshExprMVar (mkApp (mkConst ``Typ.IsValueType) T)
      proveValueType hD.mvarId!
      let hω := mkAppN (mkConst ``Term.many_le_dupAt) #[u, T, hD]
      return trans x (usageExpr U) gat hU
        (trans (usageExpr U) (usageExpr .many) gat (leOfBle U .many) hω)
  throwError (← dupMsg names u (← dupAtKnown T u) U)

/-- `x` with the term of a `Term.usage` evaluated. -/
def evalUsage (x : Expr) : MetaM Expr := do
  unless x.isAppOfArity ``Term.usage 3 do return x
  let args := x.getAppArgs
  return mkApp3 (mkConst ``Term.usage) args[0]! args[1]! (← evalT args[2]!)

/-- May `u` replace variable `0` (of type `T`) in the sides `s` and `t` (`SubstCond`)? -/
def substCondHolds (T u s t : Expr) : MetaM Bool := do
  return (← dupLeHolds T s u) && (← dupLeHolds T t u)

/-- The index of the first term of `σ` that may not replace its variable (of type in `Γ₀`)
in a lemma with sides `s`, `t`, if any. -/
def substBlocked? (Γ₀ σ : List Expr) (s t : Expr) : MetaM (Option Nat) := do
  let mut s := s
  let mut t := t
  let mut rest := σ.zip Γ₀
  let mut idx := 0
  while !rest.isEmpty do
    let (u, T) := rest.head!
    rest := rest.tail!
    unless ← substCondHolds T u s t do return some idx
    let u' ← shiftNE rest.length u
    s ← instE s 0 u'
    t ← instE t 0 u'
    idx := idx + 1
  return none

/-- May `σ` replace the variables (of types `Γ₀`) of a lemma with sides `s`, `t` (`SubstOK`)? -/
def substAllowed (Γ₀ σ : List Expr) (s t : Expr) : MetaM Bool :=
  return (← substBlocked? Γ₀ σ s t).isNone

/-- For `EqJ.instantiate_let`: the index `j` of the one term of `σ` that may not replace its
variable, and `σ` with a `let`-bound variable in its place, others weakened. -/
def letInstance? (Γ₀ σ : List Expr) (l r : Expr) : MetaM (Option (Nat × List Expr)) := do
  let some j ← substBlocked? Γ₀ σ l r | return none
  let mut σ₁ := []
  for (v, i) in σ.zip (List.range σ.length) do
    σ₁ := σ₁ ++ [← if i == j then pure (mkVar 0) else shiftE 0 v]
  unless ← substAllowed Γ₀ σ₁ l r do return none
  unless ← affineE 0 (← substsE σ₁ l) do return none
  return some (j, σ₁)

/-- One step on a side goal: `none` if it must wait for metavariables, else the goals left.
`relaxed` takes up typing goals with an open context or an open `λ` binder type, letting
the check fix them. -/
def solveSide1 (g : MVarId) (relaxed := false) (names : List String := []) :
    TacticM (Option (List MVarId)) := g.withContext do
  if ← g.isAssigned then return some []
  let ty ← instantiateMVars (← g.getType)
  if ty.isAppOf ``HasType then
    let some tg := parseHasType? ty | return none
    unless ← ready tg.t do return none
    unless relaxed || (← ready tg.Γ) do return none
    if !relaxed && (← waits g) then return none
    return some (← runCheck g (names := names))
  if ty.isAppOf ``Typ.Wf || ty.isAppOf ``Typ.Closed then
    unless ← ready ty do return none
    solveWf g
    return some []
  if ty.isAppOf ``Ctx.Closed then
    unless ← ready ty do return none
    proveCtxClosed g
    return some []
  if ty.isAppOfArity ``Term.Stable 2 then
    unless ← ready ty do return none
    proveStable g names
    return some []
  if usagePreds.any fun (pred, _, _) => ty.isAppOf pred then
    unless ← ready ty do return none
    -- the term may hold substitutions: prove for its evaluation, cast back
    let t ← evalT ty.appArg!
    let p := mkApp ty.appFn! t
    let prf ← try proveUsagePred p catch ex =>
      if ty.isAppOf ``Term.Affine then
        let ns := freshName names :: names
        let x := match (← natVal? ty.appFn!.appArg!) with
          | some k => ns[k]?.getD s!"#{k}"
          | none => "?"
        throwError "the variable `{x}` is used more than once, or not now, in{indentD (← ppTerm ns t)}"
      throw ex
    g.assign (← castArg ty.appFn! ty.appArg! t prf)
    return some []
  if ty.isAppOf ``Typ.IsValueType then
    unless ← ready ty do return none
    proveValueType g
    return some []
  if ty.isAppOf ``Equality.SubstOK then
    let a := ty.getAppArgs
    -- the lemma's context types may be open: the substituted terms' typings fix them
    unless (← ready a[1]!) && (← ready a[3]!) && (← ready a[4]!) && (← ready a[5]!) do
      return none
    let Γ₀ ← whnfR a[2]!
    let σ ← whnfR a[3]!
    if Γ₀.isAppOfArity ``List.nil 1 && σ.isAppOfArity ``List.nil 1 then
      g.assign (← mkAppOptM ``Equality.SubstOK.nil
        #[some a[0]!, some a[1]!, some a[4]!, some a[5]!])
      return some []
    unless σ.isAppOfArity ``List.cons 3 do throwError "SubstOK: not a list{indentExpr σ}"
    return some (← g.apply (mkConst ``Equality.SubstOK.cons) { newGoals := .nonDependentOnly })
  if ty.isAppOf ``Equality.SubstCond then
    let a := ty.getAppArgs
    unless (← ready a[1]!) && (← ready a[2]!) && (← ready a[3]!) do return none
    let u ← evalT a[1]!
    for side in [a[2]!, a[3]!] do
      let b ← evalT side
      unless ← dupLeHolds a[0]! b u do
        throwError (← dupMsg names u (← dupAtKnown a[0]! u) (← usageE 0 false b))
    return some (← g.apply (mkConst ``Equality.SubstCond.intro) { newGoals := .nonDependentOnly })
  -- β's side condition `x ≤ u.dupAt T`
  if ty.isAppOfArity ``LE.le 4 && ty.appArg!.isAppOfArity ``Term.dupAt 2 then
    let x := ty.appFn!.appArg!
    let T := ty.appArg!.appFn!.appArg!
    unless (← ready x) && (← ready ty.appArg!.appArg!) do return none
    let x' ← evalUsage x
    let u₀ := ty.appArg!.appArg!
    let u ← evalT u₀
    let prf ← proveDupLe x' T u names
    -- cast back to the unevaluated terms, sparing the kernel their evaluation by unfolding
    let dupAt (z : Expr) := mkApp2 (mkConst ``Term.dupAt) T z
    let prf ← if x.isAppOfArity ``Term.usage 3 && x'.isAppOfArity ``Term.usage 3 then
        let usage (z : Expr) := mkApp x.appFn! z
        castArg (.lam `z (mkConst ``_root_.Term) (mkUsageLe (usage (.bvar 0)) (dupAt u)) .default)
          x.appArg! x'.appArg! prf
      else pure prf
    g.assign (← castArg (.lam `z (mkConst ``_root_.Term) (mkUsageLe x (dupAt (.bvar 0))) .default)
      u₀ u prf)
    return some []
  if ty.isAppOfArity ``LE.le 4 && ty.appArg!.isAppOfArity ``Term.dup 2 then
    unless ← ready ty do return none
    let some v := usageOf? ty.appFn!.appArg! | throwError "cannot prove{indentExpr ty}"
    let some n ← natVal? ty.appArg!.appFn!.appArg! | throwError "cannot prove{indentExpr ty}"
    let t ← evalT ty.appArg!.appArg!
    let (G, hG) ← dupBound n t
    unless decide (v ≤ G) do
      throwError "the term{indentD (← ppTerm names t)}\nhas dup {usageStr G}, not {usageStr v}"
    let g ← g.replaceTargetDefEq (mkUsageLe (usageExpr v) (mkDup n t))
    g.assign (mkAppN (mkConst ``Usage.le_trans) #[usageExpr v, usageExpr G, mkDup n t,
      leOfBle v G, hG])
    return some []
  if ty.isAppOf ``LT.lt || ty.isAppOf ``LE.le then
    unless ← ready ty do return none
    let gs ← Tactic.run g (evalTactic (← `(tactic| omega)))
    unless gs.isEmpty do throwError "cannot prove{indentExpr ty}"
    return some []
  if ← g.assumptionCore then return some []
  unless ← ready ty do return none
  throwError "cannot prove the side condition{indentExpr ty}"

/-- One pass over the side goals; in a relaxed pass a failing goal is put back. -/
def solvePass (pending : List MVarId) (relaxed : Bool) (names : List String) :
    TacticM (List MVarId × Bool) := do
  let mut rest := []
  let mut progress := false
  for g in pending do
    let s ← saveState
    let r ← if relaxed then
        try solveSide1 g true names catch _ => s.restore; pure none
      else solveSide1 g (names := names)
    match r with
    | some new =>
        progress := true
        rest := rest ++ new
    | none => rest := rest ++ [g]
  return (rest, progress)

/-- Solve side goals in any order, retrying waiting goals after progress. -/
partial def solveSide (gs : List MVarId) (names : List String := []) : TacticM Unit := do
  let mut pending := gs
  while !pending.isEmpty do
    let (rest, progress) ← solvePass pending false names
    pending := rest
    if progress then continue
    let (rest, progress) ← solvePass pending true names
    pending := rest
    unless progress do
      -- last resort, only closedness goals left: an undetermined type becomes `𝟭`
      -- (e.g. the unused summand of an injection)
      let onlyWf ← pending.allM fun g => do
        let ty ← instantiateMVars (← g.getType)
        return ty.isAppOf ``Typ.Closed || ty.isAppOf ``Typ.Wf || ty.isAppOf ``Ctx.Closed
      let mut defaulted := false
      if onlyWf then
        for g in pending do
          for m in ← getMVars (← instantiateMVars (← g.getType)) do
            if !(← m.isAssigned) && (← instantiateMVars (← m.getType)).isConstOf ``Typ then
              m.assign (mkConst ``Typ.unit)
              defaulted := true
      unless defaulted do
        let tys ← pending.mapM fun g => do instantiateMVars (← g.getType)
        throwError "side conditions not determined:{indentD (MessageData.joinSep (tys.map toMessageData) Format.line)}"

end EqCalc
