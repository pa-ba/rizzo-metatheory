import Rizzo.Util.Print

/-!
The type checker behind `eq_tc` and `type_check`, and the closedness tactics
`solve_wf` and `norm_recty`. A goal is proved by the direct typing (`typingRule`,
`fastTyping`) where it applies; elsewhere (μ-types, channels, Lean variables for
terms) a worklist checker applies one rule per subterm, a `λ` whose binder type is
unknown waiting. Proofs and types with no metavariables are cached within a tactic.
-/

open Lean Meta Elab Tactic

/-- Close a well-formedness goal about a ground type by computing `Typ.wfB`. -/
elab "wf_ground" : tactic => do
  let ty ← instantiateMVars (← (← getMainGoal).getType)
  if ty.hasExprMVar || ty.hasFVar then throwError "wf_ground: not ground"
  evalTactic (← `(tactic| exact Typ.wfB_iff.mp rfl))

/-- Prove well-formedness goals `A.Wf n` and `A.Closed`. -/
macro "solve_wf" : tactic =>
  `(tactic|
    repeat' first
      | wf_ground
      | assumption
      | exact Typ.Wf.unit
      | apply Typ.Wf.prod
      | apply Typ.Wf.sum
      | apply Typ.Wf.arr
      | apply Typ.Wf.delayA
      | apply Typ.Wf.delayE
      | apply Typ.Wf.sig
      | apply Typ.Wf.chan
      | apply Typ.Wf.mu
      | (apply Typ.Wf.var; omega)
      | apply Typ.Wf.subAt
      | apply Typ.Wf.shift_closed
      | apply Typ.Wf.weaken
      | omega)

/-- `solve_wf` on a goal with no metavariables, failing on another. -/
elab "solve_wf_grounded" : tactic => do
  let ty ← instantiateMVars (← (← getMainGoal).getType)
  if ty.hasExprMVar then throwError "solve_wf_grounded: goal has metavariables"
  else evalTactic (← `(tactic| solve_wf))

/-- Carry out the substitutions in the types of a goal (of an unfolded μ-type). -/
macro "norm_recty" : tactic =>
  `(tactic| set_option linter.unusedSimpArgs false in
      simp (disch := solve_wf_grounded) only
        [Typ.sub, ↓Typ.subAt_closed, ↓Typ.shift_closed, Typ.subAt, Typ.shift,
         reduceIte, Nat.reduceAdd, Nat.reduceEqDiff, Nat.reduceLT])

namespace EqCalc

/-- A typing goal `HasType H Δ Γ t T`, taken apart. -/
structure TyGoal where
  H : Expr
  Δ : Expr
  Γ : Expr
  t : Expr
  T : Expr

def parseHasType? (e : Expr) : Option TyGoal :=
  if e.isAppOfArity ``HasType 5 then
    let a := e.getAppArgs
    some ⟨a[0]!, a[1]!, a[2]!, a[3]!, a[4]!⟩
  else none

def TyGoal.toExpr (g : TyGoal) : Expr := mkAppN (mkConst ``HasType) #[g.H, g.Δ, g.Γ, g.t, g.T]

/-- The empty heap typing `∅`, synthesised once per cached tactic. -/
def emptyHeap : MetaM Expr := do
  if let some { heap := some H, .. } := checkCacheExt.getState (← getEnv) then return H
  let H ← instantiateMVars (← mkAppOptM ``EmptyCollection.emptyCollection #[some (mkConst ``HeapTy), none])
  modifyEnv (checkCacheExt.modifyState · (·.map ({ · with heap := some H })))
  return H

/-- Close a goal that reduces to a true equation, such as `A ∈ Γ[n]?`. -/
def closeByRfl (g : MVarId) : MetaM Unit := do
  let ty ← whnfD (← instantiateMVars (← g.getType))
  match ty.eq? with
  | some (_, a, b) =>
      unless ← isDefEq a b do throwError "eq_tc: {a} is not {b}"
      g.assign (← mkEqRefl a)
  | none => throwError "eq_tc: cannot close {ty}"

/-- Does a type still have pending substitutions (of a μ-type)? With `open_`, only
substitutions with a metavariable in them count. -/
def hasTypSubst (e : Expr) (open_ := false) : Bool :=
  (e.find? fun e => (e.isAppOf ``Typ.sub || e.isAppOf ``Typ.subAt || e.isAppOf ``Typ.shift) &&
    (!open_ || e.hasExprMVar)).isSome

/-- `hasTypSubst` of a typing goal; `termClean` skips the term. -/
def goalHasTypSubst (tg : TyGoal) (termClean : Bool) (open_ := false) : Bool :=
  hasTypSubst tg.H open_ || hasTypSubst tg.Δ open_ || hasTypSubst tg.Γ open_ ||
    hasTypSubst tg.T open_ || (!termClean && hasTypSubst tg.t open_)

def inScope (fvars : Array FVarId) : MetaM Bool := do
  let lctx ← getLCtx
  return fvars.all lctx.contains

/-- A cached proof of the typing goal `ty` whose variables are in scope; with
`closed := false`, also one leaving closedness premises open. -/
def cachedProof? (ty : Expr) (closed : Bool) : MetaM (Option Expr) := do
  let some c := checkCacheExt.getState (← getEnv) | return none
  let found := match (← c.store.get).proofs.get? ty with
    | some r => some r
    | none => if closed then none else c.proofs.find? ty
  let some (p, fvars) := found | return none
  unless ← inScope fvars do return none
  return some p

/-- Cache the proofs of typing goals with no metavariables, never an incomplete
one over a complete one. -/
def rememberProofs (goals : Array (Expr × Expr)) : MetaM Unit := do
  let some c := checkCacheExt.getState (← getEnv) | return
  let mut fv : CollectFVars.State := {}
  let mut ps := #[]
  -- innermost first: an outer proof holds the inner ones, instantiated once
  for (ty, p) in goals.reverse do
    let p ← instantiateMVars p
    fv := collectFVars fv p
    ps := ps.push (ty, p)
  let fvars := fv.fvarIds
  let (complete, open_) := ps.partition fun (_, p) => !p.hasMVar
  c.store.modify fun st =>
    { st with proofs := complete.foldl (fun m (ty, p) => m.insert ty (p, fvars)) st.proofs }
  if open_.isEmpty then return
  let proofs := (← c.store.get).proofs
  let incomplete := open_.foldl (init := c.proofs) fun m (ty, p) =>
    if proofs.contains ty then m else m.insert ty (p, fvars)
  modifyEnv (checkCacheExt.setState · (some { c with proofs := incomplete }))

/-- A cached proof of a closedness goal or side condition `p`. -/
def cachedProp? (p : Expr) : MetaM (Option Expr) := do
  let some store ← checkStore? | return none
  let some (prf, fvars) := (← store.get).props.get? p | return none
  unless ← inScope fvars do return none
  return some prf

/-- Remember the proof `prf` of `p`, if neither has metavariables. -/
def rememberProp (p prf : Expr) : MetaM Unit := do
  let some store ← checkStore? | return
  if p.hasExprMVar || prf.hasExprMVar then return
  let fvars := (collectFVars {} prf).fvarIds
  store.modify fun st => { st with props := st.props.insert p (prf, fvars) }

/-- `A ∈ (A :: Γ)[0]?`, the base of `ctxMemProof`. -/
theorem ctx_mem_zero {A : Typ} {Γ : Ctx} : A ∈ (A :: Γ)[0]? := rfl

/-- `A ∈ (B :: Γ)[n + 1]?` from `A ∈ Γ[n]?`; `n.succ` so the kernel matches a numeral. -/
theorem ctx_mem_succ {A B : Typ} {Γ : Ctx} {n : Nat} (h : A ∈ Γ[n]?) :
    A ∈ (B :: Γ)[n.succ]? := h

/-- A proof of `A ∈ Γ[n]?` for a list literal `Γ`, by `ctx_mem_succ`/`ctx_mem_zero`:
the kernel checks it several times faster than computing `Γ[n]?`. Cached. -/
partial def ctxMemProof (Γ : Expr) (n : Nat) (A : Expr) : MetaM Expr := do
  let store? ← if Γ.hasExprMVar || A.hasExprMVar then pure none else checkStore?
  if let some store := store? then
    if let some p := (← store.get).ctxMem.get? (Γ, n, A) then return p
  let Γ' ← whnfR Γ
  unless Γ'.isAppOfArity ``List.cons 3 do throwError "not a list{indentExpr Γ}"
  let p ← if n == 0 then pure (mkApp2 (mkConst ``ctx_mem_zero) A Γ'.appArg!)
    else
      let h ← ctxMemProof Γ'.appArg! (n - 1) A
      pure (mkApp5 (mkConst ``ctx_mem_succ) A Γ'.appFn!.appArg! Γ'.appArg! (mkRawNatLit (n - 1)) h)
  if let some store := store? then
    store.modify fun st => { st with ctxMem := st.ctxMem.insert (Γ, n, A) p }
  return p

/-- Close `Γ ⊢[Δ, H] var x ⦂ A` for a list literal `Γ` and numeral `x` by
`ctxMemProof`; `false` with nothing done otherwise. -/
def tryVar (g : MVarId) (tg : TyGoal) (names : List String) : MetaM Bool := do
  let some (``Term.var, #[x]) := termCtor? tg.t | return false
  let some Γs ← listLit? tg.Γ | return false
  let some n ← natVal? x | return false
  let name := (ctxNames names Γs.length)[n]?.getD s!"#{n}"
  let some A := Γs[n]? | throwError "eq_tc: the variable `{name}` is not in the context"
  unless ← isDefEq A tg.T do
    throwError "eq_tc: the variable `{name}` has type{indentExpr A}\nbut is used at type{indentExpr tg.T}"
  g.assign (mkApp6 (mkConst ``HasType.var) tg.H tg.Δ tg.Γ x A (← ctxMemProof tg.Γ n A))
  return true

structure CheckState where
  /-- typing goals still to check -/
  pending : Array MVarId := #[]
  /-- closedness goals, proved once their types are known -/
  wf : Array MVarId := #[]
  /-- the typing goals with no metavariables checked, for the cache -/
  checked : Array (Expr × MVarId) := #[]
  /-- typing goals whose terms are evaluated and free of type substitutions -/
  evaluated : Std.HashSet MVarId := {}
  /-- whether the closedness premises are proved -/
  closed : Bool := true
  /-- the context's variable names, variable `0` first, for messages -/
  names : List String := []
  /-- the goal on which the direct typing already failed -/
  fastFailed : Option MVarId := none
  /-- judgements with no metavariables the direct typing proved, for the cache -/
  fastNodes : Array (Expr × Expr) := #[]
  /-- the closedness hypotheses of the local context, once looked up -/
  hyps : Option (Array (Expr × Nat × Expr)) := none

abbrev CheckM := StateRefT CheckState TacticM

/-- File a premise: typing goals are queued, closedness goals kept for the end,
others closed now. -/
def pushGoal (g : MVarId) : CheckM Unit := do
  let ty ← instantiateMVars (← g.getType)
  if ty.isAppOf ``HasType then
    modify fun s => { s with pending := s.pending.push g }
  else if ty.isAppOf ``Typ.Wf || ty.isAppOf ``Typ.Closed then
    -- not by `assumption`: that would unify an unknown type with a hypothesis's
    modify fun s => { s with wf := s.wf.push g }
  else
    try closeByRfl g
    catch _ =>
      unless ← g.assumptionCore do
        throwError "eq_tc: cannot prove the premise {ty}"

/-- Must this goal wait: a `λ` with unknown binder type, a `fix` with unknown
type, or a type substitution with a metavariable? -/
def waits (g : MVarId) (termClean := false) : MetaM Bool := do
  let ty ← instantiateMVars (← g.getType)
  let some tg := parseHasType? ty | return false
  if ty.hasExprMVar && goalHasTypSubst tg termClean (open_ := true) then return true
  let t ← if (termCtor? tg.t).isSome then pure tg.t else evalT tg.t
  match termCtor? t with
  | some (``Term.lam, _) =>
      let T ← whnfR tg.T
      if T.isMVar then return true
      if T.isAppOfArity ``Typ.arr 2 then return (← whnfR T.appFn!.appArg!).isMVar
      return false
  | some (``Term.fix, _) => return (← whnfR tg.T).isMVar
  | _ => return false

/-- Apply a rule or lemma to a typing goal, filing its premises. -/
def applyRule (g : MVarId) (rule : Expr) : CheckM Unit := do
  let gs ← g.apply rule { newGoals := .nonDependentOnly }
  for g' in gs do pushGoal g'

/-- Try the typing lemmas of `t`'s head; all of them if `t` is a `fix` (an
unfolded atom). -/
def tryAtoms (g : MVarId) (t : Expr) : CheckM Bool := do
  let lemmas ← match headConst? t with
    | some c => if c == ``Term.fix then allTypingLemmas else typingLemmas c
    | none => pure #[]
  for l in lemmas do
    let s ← Tactic.saveState
    try
      let gs ← g.apply l { newGoals := .nonDependentOnly }
      for g' in gs do pushGoal g'
      return true
    catch _ => s.restore
  return false

/-- Close a goal by a hypothesis of the local context. -/
def tryHyps (g : MVarId) : MetaM Bool := do
  let ty ← instantiateMVars (← g.getType)
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if !(← instantiateMVars d.type).consumeMData.isAppOf ``HasType then continue
    let s ← saveState
    if ← isDefEq d.type ty then
      g.assign d.toExpr
      return true
    s.restore
  return false

/-- `norm_recty` on a typing goal, if it has type substitutions. -/
def normTypes (g : MVarId) (termClean := false) : TacticM MVarId := do
  let ty ← instantiateMVars (← g.getType)
  let subst := match parseHasType? ty with
    | some tg => goalHasTypSubst tg termClean
    | none => hasTypSubst ty
  if !subst then return g
  let s ← saveState
  try
    match ← Tactic.run g (evalTactic (← `(tactic| norm_recty))) with
    | [g'] => return g'
    | _ => s.restore; return g
  catch _ => s.restore; return g

/-- The closedness hypotheses `h : A.Wf m` / `h : A.Closed` of the local context,
as `(A, m, h)`. -/
def wfHyps : MetaM (Array (Expr × Nat × Expr)) := do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.isAppOfArity ``Typ.Closed 1 then
      out := out.push (ty.appArg!, 0, d.toExpr)
    else if ty.isAppOfArity ``Typ.Wf 2 then
      if let some m ← natVal? ty.appFn!.appArg! then
        out := out.push (ty.appArg!, m, d.toExpr)
  return out

/-- A proof of `a ≤ b` for closed numerals, by kernel evaluation of `Nat.ble`. -/
def natLeProof (a b : Expr) : Expr :=
  mkApp3 (mkConst ``Nat.le_of_ble_eq_true) a b (boolRefl true)

/-- A proof of `A.Wf n` (`nE` of value `n`) without search: a hypothesis, else
the rule of `A`'s former, else `A.Wf (n - 1)` weakened. -/
partial def wfProof? (hyps : Array (Expr × Nat × Expr)) (nE : Expr) (n : Nat) (A : Expr) :
    MetaM (Option Expr) := do
  -- the last matching hypothesis, as `assumption` picks
  for (B, m, h) in hyps.reverse do
    if m == n && (B == A || (← withNewMCtxDepth (isDefEq B A))) then return some h
  let A ← whnfD A
  let a := A.getAppArgs
  let zero := mkNatLit 0
  let weakened : MetaM (Option Expr) := do
    if n == 0 then return none
    let mE := mkNatLit (n - 1)
    let some p ← wfProof? hyps mE (n - 1) A | return none
    return mkApp3 (mkConst ``Typ.Wf.weaken) mE A p
  match A.getAppFn.constName?, a.size with
  | some ``Typ.unit, 0 => return mkApp (mkConst ``Typ.Wf.unit) nE
  | some ``Typ.prod, 2 =>
      let some p ← wfProof? hyps nE n a[0]! | return none
      let some q ← wfProof? hyps nE n a[1]! | return none
      return mkApp5 (mkConst ``Typ.Wf.prod) a[0]! a[1]! nE p q
  | some ``Typ.sum, 2 =>
      let some p ← wfProof? hyps nE n a[0]! | return none
      let some q ← wfProof? hyps nE n a[1]! | return none
      return mkApp5 (mkConst ``Typ.Wf.sum) nE a[0]! a[1]! p q
  | some ``Typ.arr, 2 =>
      let some p ← wfProof? hyps zero 0 a[0]! | return none
      let some q ← wfProof? hyps nE n a[1]! | return none
      return mkApp5 (mkConst ``Typ.Wf.arr) a[0]! a[1]! nE p q
  | some ``Typ.var, 1 =>
      let some i ← natVal? a[0]! | return none
      unless i < n do return none
      return mkApp3 (mkConst ``Typ.Wf.var) a[0]! nE (natLeProof (mkNatLit (i + 1)) nE)
  | some ``Typ.mu, 1 =>
      let some p ← wfProof? hyps (mkNatAdd nE (mkNatLit 1)) (n + 1) a[0]! | return none
      return mkApp3 (mkConst ``Typ.Wf.mu) a[0]! nE p
  | some ``Typ.sig, 1 =>
      let some p ← wfProof? hyps nE n a[0]! | return none
      return mkApp3 (mkConst ``Typ.Wf.sig) a[0]! nE p
  | some c, 1 =>
      if c == ``Typ.delayA || c == ``Typ.delayE || c == ``Typ.chan then
        let some p ← wfProof? hyps zero 0 a[0]! | return none
        return mkApp3 (mkConst (Name.str ``Typ.Wf c.getString!)) a[0]! nE p
      weakened
  | some ``Typ.subAt, 3 =>
      let some k ← natVal? a[1]! | return none
      unless k ≤ n do return none
      let some p ← wfProof? hyps (mkNatAdd nE (mkNatLit 1)) (n + 1) a[0]! | return none
      let some q ← wfProof? hyps nE n a[2]! | return none
      return mkAppN (mkConst ``Typ.Wf.subAt) #[a[0]!, nE, a[1]!, a[2]!, p, natLeProof a[1]! nE, q]
  | some ``Typ.shift, 2 =>
      if n != 0 then return ← weakened
      let some p ← wfProof? hyps zero 0 a[1]! | return none
      return mkApp3 (mkConst ``Typ.Wf.shift_closed) a[1]! a[0]! p
  | _, _ => weakened

/-- A proof of a closedness goal `A.Wf n` or `A.Closed`, by `wfProof?`. -/
def wfGoalProof? (ty : Expr) : MetaM (Option Expr) := do
  let (nE, A) ← if ty.isAppOfArity ``Typ.Closed 1 then pure (mkNatLit 0, ty.appArg!)
    else if ty.isAppOfArity ``Typ.Wf 2 then pure (ty.appFn!.appArg!, ty.appArg!)
    else return none
  let some n ← natVal? nE | return none
  wfProof? (← wfHyps) nE n A

/-- Prove a closedness goal with a known type: directly, else by `solve_wf`. -/
def solveWf (g : MVarId) : TacticM Unit := do
  let ty ← instantiateMVars (← g.getType)
  if ty.hasExprMVar then
    throwError "eq_tc: a type is not determined:{indentExpr ty}"
  if let some p ← g.withContext (cachedProp? ty) then
    g.assign p
    return
  if let some p ← g.withContext (wfGoalProof? ty) then
    g.assign p
    g.withContext (rememberProp ty p)
    return
  let gs ← Tactic.run g (evalTactic (← `(tactic| solve_wf)))
  unless gs.isEmpty do
    throwError "eq_tc: cannot prove{indentExpr ty}"

/-! ### Contexts and types -/

/-- The type at index `n` of a list-literal context. -/
partial def ctxLookup (Γ : Expr) (n : Nat) : MetaM (Option Expr) := do
  let Γ ← whnfR Γ
  unless Γ.isAppOfArity ``List.cons 3 do return none
  if n == 0 then return some Γ.appFn!.appArg!
  ctxLookup Γ.appArg! (n - 1)

def ctxCons (A Γ : Expr) : Expr := mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Typ) A Γ

def freshTyp : MetaM Expr := mkFreshExprMVar (mkConst ``Typ)

/-- The types `c A` and `c A B`, for a former `c` of `Typ`. -/
def typ1 (c : Name) (A : Expr) : Expr := mkApp (mkConst c) A
def typ2 (c : Name) (A B : Expr) : Expr := mkApp2 (mkConst c) A B

def unifyTy (A B : Expr) : MetaM Unit := do
  unless ← isDefEq A B do throwError "the type{indentExpr A}\nis not{indentExpr B}"

/-- The typing lemma of the combinator `t`, applied to metavariables, with its
conclusion. -/
def atomTypingOf (t : Expr) : MetaM (Expr × TyGoal) := do
  let some c := headConst? t | throwError "not a combinator{indentExpr t}"
  let #[lem] ← typingLemmas c | throwError "{c} does not have exactly one typing lemma"
  let (args, _, concl) ← forallMetaTelescopeReducing (← inferType lem)
  let some tg := parseHasType? concl | throwError "{lem} does not conclude a typing judgement"
  unifyTy tg.t t
  return (mkAppN lem args, tg)

/-! ### The rules -/

/-- The direct typing's open closedness premises and proved judgements. -/
structure FastState where
  wf : Array MVarId := #[]
  nodes : Array (Expr × Expr) := #[]

abbrev FastM := StateRefT FastState MetaM

/-- How `typingRule` meets premises (subterm typings, closedness, variable
lookups): by proofs, or by placeholders when only the type is wanted. -/
structure Premises where
  sub : Expr → Expr → Expr → FastM Expr
  closed : Expr → FastM Expr
  mem : Expr → Nat → Expr → FastM Expr
  proofs : Bool := true

/-- The `HasType` rule for the former of the evaluated term `t`, read as type
inference: open types are metavariables fixed by unification. A combinator is typed
by its lemma. Fails on μ-types, channels, locations and non-constructor terms. -/
def typingRule (P : Premises) (H Δ Γ t T : Expr) : FastM Expr := do
  let go := P.sub
  let cl := P.closed
  match termCtor? t with
  | some (``Term.var, #[x]) =>
      let some n ← natVal? x | throwError "not a variable"
      let some A ← ctxLookup Γ n | throwError "not in the context"
      unifyTy T A
      return mkApp6 (mkConst ``HasType.var) H Δ Γ x A (← P.mem Γ n A)
  | some (``Term.unit, _) =>
      unifyTy T (mkConst ``Typ.unit)
      return mkApp3 (mkConst ``HasType.unit) H Δ Γ
  | some (``Term.lam, #[b]) =>
      let A ← freshTyp
      let B ← freshTyp
      unifyTy T (typ2 ``Typ.arr A B)
      let pb ← go (ctxCons A Γ) b B
      return mkAppN (mkConst ``HasType.lam) #[H, Δ, A, Γ, b, B, ← cl A, pb]
  | some (``Term.app, #[f, a]) =>
      let A ← freshTyp
      if let some (``Term.lam, #[b]) := termCtor? f then
        -- a `let`: the bound term first, to fix the binder type
        let pa ← go Γ a A
        let A ← instantiateMVars A
        let pb ← go (ctxCons A Γ) b T
        let pf := mkAppN (mkConst ``HasType.lam) #[H, Δ, A, Γ, b, T, ← cl A, pb]
        return mkAppN (mkConst ``HasType.app) #[H, Δ, Γ, f, A, T, a, pf, pa]
      let pf ← go Γ f (typ2 ``Typ.arr A T)
      let pa ← go Γ a A
      return mkAppN (mkConst ``HasType.app) #[H, Δ, Γ, f, A, T, a, pf, pa]
  | some (``Term.case, #[x, b₁, b₂]) =>
      let A₁ ← freshTyp
      let A₂ ← freshTyp
      let px ← go Γ x (typ2 ``Typ.sum A₁ A₂)
      let A₁ ← instantiateMVars A₁
      let A₂ ← instantiateMVars A₂
      let p₁ ← go (ctxCons A₁ Γ) b₁ T
      let p₂ ← go (ctxCons A₂ Γ) b₂ T
      return mkAppN (mkConst ``HasType.case)
        #[H, Δ, Γ, x, A₁, A₂, b₁, T, b₂, ← cl A₁, ← cl A₂, px, p₁, p₂]
  | some (``Term.in1, #[a]) =>
      let A ← freshTyp
      let B ← freshTyp
      unifyTy T (typ2 ``Typ.sum A B)
      let pa ← go Γ a A
      return mkAppN (mkConst ``HasType.in1) #[H, Δ, Γ, a, A, B, ← cl B, pa]
  | some (``Term.in2, #[b]) =>
      let A ← freshTyp
      let B ← freshTyp
      unifyTy T (typ2 ``Typ.sum A B)
      let pb ← go Γ b B
      return mkAppN (mkConst ``HasType.in2) #[H, Δ, Γ, b, B, A, ← cl A, pb]
  | some (``Term.pair, #[a, b]) =>
      let A ← freshTyp
      let B ← freshTyp
      unifyTy T (typ2 ``Typ.prod A B)
      let pa ← go Γ a A
      let pb ← go Γ b B
      return mkAppN (mkConst ``HasType.pair) #[H, Δ, Γ, a, A, b, B, pa, pb]
  | some (``Term.pr1, #[p]) =>
      let B ← freshTyp
      let pp ← go Γ p (typ2 ``Typ.prod T B)
      return mkAppN (mkConst ``HasType.pr1) #[H, Δ, Γ, p, T, B, pp]
  | some (``Term.pr2, #[p]) =>
      let A ← freshTyp
      let pp ← go Γ p (typ2 ``Typ.prod A T)
      return mkAppN (mkConst ``HasType.pr2) #[H, Δ, Γ, p, A, T, pp]
  | some (``Term.delay, #[u]) =>
      let A ← freshTyp
      unifyTy T (typ1 ``Typ.delayA A)
      let pu ← go Γ u A
      return mkAppN (mkConst ``HasType.delay) #[H, Δ, Γ, u, A, pu]
  | some (``Term.never, _) =>
      let A ← freshTyp
      unifyTy T (typ1 ``Typ.delayE A)
      return mkAppN (mkConst ``HasType.never) #[H, Δ, Γ, A, ← cl A]
  | some (``Term.newchan, #[A]) =>
      unifyTy T (typ1 ``Typ.chan A)
      return mkAppN (mkConst ``HasType.newchan) #[H, Δ, Γ, A, ← cl A]
  | some (``Term.wait, #[u]) =>
      let A ← freshTyp
      unifyTy T (typ1 ``Typ.delayE A)
      let pu ← go Γ u (typ1 ``Typ.chan A)
      return mkAppN (mkConst ``HasType.wait) #[H, Δ, Γ, u, A, pu]
  | some (``Term.select, #[a, b]) =>
      let A ← freshTyp
      let B ← freshTyp
      unifyTy T (typ1 ``Typ.delayE (typ2 ``Typ.sum (typ2 ``Typ.sum A B) (typ2 ``Typ.prod A B)))
      let pa ← go Γ a (typ1 ``Typ.delayE A)
      let pb ← go Γ b (typ1 ``Typ.delayE B)
      return mkAppN (mkConst ``HasType.select) #[H, Δ, Γ, a, A, b, B, ← cl A, ← cl B, pa, pb]
  | some (``Term.appE, #[d, e]) =>
      let A ← freshTyp
      let B ← freshTyp
      unifyTy T (typ1 ``Typ.delayE B)
      let pd ← go Γ d (typ1 ``Typ.delayA (typ2 ``Typ.arr A B))
      let pe ← go Γ e (typ1 ``Typ.delayE A)
      return mkAppN (mkConst ``HasType.appE) #[H, Δ, Γ, d, A, B, e, pd, pe]
  | some (``Term.appA, #[d, e]) =>
      let A ← freshTyp
      let B ← freshTyp
      unifyTy T (typ1 ``Typ.delayA B)
      let pd ← go Γ d (typ1 ``Typ.delayA (typ2 ``Typ.arr A B))
      let pe ← go Γ e (typ1 ``Typ.delayA A)
      return mkAppN (mkConst ``HasType.appA) #[H, Δ, Γ, d, A, B, e, pd, pe]
  | some (``Term.head, #[u]) =>
      let pu ← go Γ u (typ1 ``Typ.sig T)
      return mkAppN (mkConst ``HasType.head) #[H, Δ, Γ, u, T, pu]
  | some (``Term.tail, #[u]) =>
      let A ← freshTyp
      unifyTy T (typ1 ``Typ.delayE (typ1 ``Typ.sig A))
      let pu ← go Γ u (typ1 ``Typ.sig A)
      return mkAppN (mkConst ``HasType.tail) #[H, Δ, Γ, u, A, pu]
  | some (``Term.sig, #[A, h, tl]) =>
      unifyTy T (typ1 ``Typ.sig A)
      let ph ← go Γ h A
      let ptl ← go Γ tl (typ1 ``Typ.delayE (typ1 ``Typ.sig A))
      return mkAppN (mkConst ``HasType.sig) #[H, Δ, Γ, h, A, tl, ph, ptl]
  | some (``Term.fix, #[b]) =>
      let pb ← go (ctxCons (typ1 ``Typ.delayA T) Γ) b T
      return mkAppN (mkConst ``HasType.fix) #[H, Δ, T, Γ, b, ← cl T, pb]
  | some (``Term.watch, #[u]) =>
      let A ← freshTyp
      unifyTy T (typ1 ``Typ.delayE A)
      let pu ← go Γ u (typ1 ``Typ.sig (typ2 ``Typ.sum A (mkConst ``Typ.unit)))
      return mkAppN (mkConst ``HasType.watch) #[H, Δ, Γ, u, A, pu]
  | some (c, _) => throwError "no rule for {c}"
  | none =>
      let (p, tg) ← atomTypingOf t
      unifyTy tg.T T
      unless P.proofs do return p
      unifyTy tg.Γ Γ
      unifyTy tg.Δ Δ
      unifyTy tg.H H
      for a in p.getAppArgs do
        let .mvar m := a | continue
        if ← m.isAssigned then continue
        let aty ← instantiateMVars (← m.getType)
        if aty.isAppOfArity ``Typ.Closed 1 then m.assign (← cl aty.appArg!)
        else if let some tg' := parseHasType? aty then
          -- a typing of a term the combinator takes, not evaluated with it
          unless (← isDefEq tg'.H H) && (← isDefEq tg'.Δ Δ) do
            throwError "a premise in another context{indentExpr aty}"
          m.assign (← go tg'.Γ (← evalT tg'.t) tg'.T)
        else if !aty.isConstOf ``Typ && !aty.isConstOf ``_root_.Term then
          -- a side condition: by computation, or by a hypothesis
          try closeByRfl m
          catch _ => unless ← m.assumptionCore do throwError "a premise{indentExpr aty}"
      return p

/-- Does `typingRule` know every former of the evaluated term `t`? -/
partial def fastKnows (env : Environment) (t : Expr) : Bool :=
  match termCtor? t with
  | some (c, args) =>
      !(c == ``Term.cons || c == ``Term.recur || c == ``Term.chan || c == ``Term.loc) &&
        (args.zip (ctorArgs c).get!).all fun (a, k) => k matches .other || fastKnows env a
  | none =>
      match headConst? t with
      | some c => typingLemmaCount env c == 1
      | none => false

/-! ### Type inference without proofs -/

mutual

/-- The type of `t` in `Γ` by `typingRule` without proofs: much faster than the
checker. A type with no metavariables is the principal type. Cached, failures too. -/
partial def quickTy (Δ Γ t : Expr) : MetaM Expr := do
  let store? ← if t.hasExprMVar || Γ.hasExprMVar then pure none else checkStore?
  let key := mkApp3 (mkConst ``HasType) Δ Γ t
  if let some store := store? then
    if let some r := (← store.get).quick.get? key then
      let some T := r | throwError "no type for{indentExpr t}"
      return T
  let r ← try some <$> quickTyCore Δ Γ t catch _ => pure none
  if let some store := store? then
    let r ← r.mapM instantiateMVars
    if r.all (!·.hasExprMVar) then
      store.modify fun st => { st with quick := st.quick.insert key r }
  let some T := r | throwError "no type for{indentExpr t}"
  return T

partial def quickTyCore (Δ Γ t : Expr) : MetaM Expr := do
  let T ← freshTyp
  let placeholder := mkConst ``True.intro
  let infer : Premises := {
    sub := fun Γ' u U => do unifyTy (← quickTy Δ Γ' u) U; return placeholder
    closed := fun _ => pure placeholder
    mem := fun _ _ _ => pure placeholder
    proofs := false }
  discard <| (typingRule infer placeholder Δ Γ t T).run {}
  let T ← instantiateMVars T
  if hasTypSubst T then throwError "a substitution in a type"
  return T

end

/-! ### Typing proofs built directly -/

/-- A proof of `A.Closed`: now if `A` is known and `closed`, else a premise for
the end. -/
def fastClosed (hyps : Array (Expr × Nat × Expr)) (closed : Bool) (A : Expr) : FastM Expr := do
  let A ← instantiateMVars A
  let ty := mkApp (mkConst ``Typ.Closed) A
  if closed && !A.hasExprMVar then
    if let some p ← cachedProp? ty then return p
    if let some p ← wfProof? hyps (mkNatLit 0) 0 A then
      rememberProp ty p
      return p
  let m ← mkFreshExprMVar ty
  modify fun s => { s with wf := s.wf.push m.mvarId! }
  return m

/-- A proof of `HasType H Δ Γ t T` for an evaluated `t` by `typingRule`. An open
`T` is first fixed by `quickTy`, so that cached proofs are found. -/
partial def fastTyping (hyps : Array (Expr × Nat × Expr)) (closed : Bool) (H Δ Γ t T : Expr) :
    FastM Expr := do
  if T.hasExprMVar && !t.hasExprMVar && !Γ.hasExprMVar then
    if let some T' ← (try some <$> quickTy Δ Γ t catch _ => pure none) then
      let T' ← instantiateMVars T'
      if !T'.hasExprMVar then unifyTy T T'
  let T ← instantiateMVars T
  let ty := mkAppN (mkConst ``HasType) #[H, Δ, Γ, t, T]
  if !ty.hasExprMVar then
    if let some p ← cachedProof? ty closed then return p
  let prove : Premises := {
    sub := fastTyping hyps closed H Δ
    closed := fastClosed hyps closed
    mem := fun Γ n A => ctxMemProof Γ n A }
  let p ← typingRule prove H Δ Γ t T
  modify fun s => { s with nodes := s.nodes.push (ty, p) }
  return p

/-- Prove `g` by `fastTyping`, returning the open closedness premises and the
proved judgements with no metavariables (outermost first). -/
def fastProve (g : MVarId) (tg : TyGoal) (hyps : Array (Expr × Nat × Expr)) (closed : Bool) :
    MetaM (Array MVarId × Array (Expr × Expr)) := do
  let (p, st) ← (fastTyping hyps closed tg.H tg.Δ tg.Γ tg.t tg.T).run {}
  g.assign p
  let nodes ← st.nodes.filterMapM fun (ty, p) => do
    let ty ← instantiateMVars ty
    return if ty.hasExprMVar then none else some (ty, p)
  return (← st.wf.filterM fun w => return !(← w.isAssigned), nodes.reverse)

/-- `wfHyps`, looked up once (none if closedness premises are not proved). -/
def checkHyps : CheckM (Array (Expr × Nat × Expr)) := do
  let s ← get
  if !s.closed then return #[]
  if let some hyps := s.hyps then return hyps
  let hyps ← wfHyps
  modify fun s => { s with hyps := some hyps }
  return hyps

/-- Prove a checker goal by the direct typing, if `fastKnows` the term and its
types have no substitutions. -/
def tryFast (g : MVarId) (termClean : Bool) : CheckM Bool := do
  let some tg := parseHasType? (← instantiateMVars (← g.getType)) | return false
  if goalHasTypSubst tg termClean || !fastKnows (← getEnv) tg.t then return false
  let s ← Tactic.saveState
  try
    let (wf, nodes) ← fastProve g tg (← checkHyps) (← get).closed
    modify fun st => { st with wf := st.wf ++ wf, fastNodes := st.fastNodes ++ nodes }
    return true
  catch _ =>
    s.restore
    return false

/-- Check one typing goal: by `tryFast`, else by one rule, filing its premises. -/
partial def checkOne (g₀ : MVarId) : CheckM Unit := g₀.withContext do
  let ty ← instantiateMVars (← g₀.getType)
  let some tg := parseHasType? ty | throwError "eq_tc: not a typing goal: {ty}"
  if !ty.hasMVar then
    if let some p ← cachedProof? ty (← get).closed then
      g₀.assign p
      return
    modify fun s => { s with checked := s.checked.push (ty, g₀) }
  let known := (← get).evaluated.contains g₀
  let t ← if known then pure tg.t else evalT tg.t
  let g₁ ← if t == tg.t then pure g₀ else g₀.replaceTargetDefEq { tg with t }.toExpr
  -- checked for type substitutions once, not per subterm
  let clean := known || (!t.hasExprMVar && !hasTypSubst t)
  let g ← normTypes g₁ clean
  if (← get).fastFailed != some g₀ || g != g₁ then
    if ← tryFast g clean then return
  match termCtor? t with
  | some (``Term.var, _) =>
      -- re-read: `normTypes` may have rewritten the types
      if let some tg := parseHasType? (← instantiateMVars (← g.getType)) then
        if ← tryVar g tg (← get).names then return
      let gs ← g.apply (mkConst ``HasType.var) { newGoals := .nonDependentOnly }
      for g' in gs do closeByRfl g'
  | some (c, _) =>
      if c == ``Term.fix then
        if ← tryAtoms g t then return
      let n := (← get).pending.size
      applyRule g (mkConst (Name.str ``HasType c.getString!))
      if clean then
        modify fun s => { s with evaluated := s.pending[n:].foldl (·.insert ·) s.evaluated }
  | none =>
      if ← tryAtoms g t then return
      if ← tryHyps g then return
      match ← unfoldHead? t with
      | some t' =>
          let g' ← g.replaceTargetDefEq { tg with t := t' }.toExpr
          modify fun s => { s with pending := s.pending.push g' }
      | none =>
          let ns := ctxNames (← get).names ((← listLit? tg.Γ).map (·.length) |>.getD 0)
          throwError "eq_tc: cannot type{indentD (← ppTerm ns t)}"

/-- Check the queued goals, waiting ones last. When all wait, a `λ` is checked
with its binder type open (else a `let` of a function waits forever). -/
partial def drain : CheckM Unit := do
  let s ← get
  if s.pending.isEmpty then return
  let mut idx := none
  for i in [:s.pending.size] do
    if !(← waits s.pending[i]! (s.evaluated.contains s.pending[i]!)) then
      idx := some i
      break
  match idx with
  | some i =>
      let g := s.pending[i]!
      modify fun s => { s with pending := s.pending.eraseIdxIfInBounds i }
      checkOne g
      drain
  | none =>
      let mut lamIdx := none
      for i in [:s.pending.size] do
        let ty ← instantiateMVars (← s.pending[i]!.getType)
        if let some tg := parseHasType? ty then
          if let some (``Term.lam, _) := termCtor? (← evalT tg.t) then
            lamIdx := some i
            break
      match lamIdx with
      | some i =>
          let g := s.pending[i]!
          modify fun s => { s with pending := s.pending.eraseIdxIfInBounds i }
          let ty ← instantiateMVars (← g.getType)
          let some tg := parseHasType? ty | throwError "eq_tc: not a typing goal"
          let t ← evalT tg.t
          let g ← if t == tg.t then pure g else g.replaceTargetDefEq { tg with t }.toExpr
          g.withContext <| applyRule g (mkConst ``HasType.lam)
          drain
      | none =>
          let g := s.pending[0]!
          let some tg := parseHasType? (← instantiateMVars (← g.getType)) | throwError "eq_tc: not a typing goal"
          let ns := ctxNames s.names ((← listLit? tg.Γ).map (·.length) |>.getD 0)
          throwError "eq_tc: the type of a bound variable cannot be inferred in{indentD (← ppTerm ns tg.t)}"

/-- The closedness premises `wf` with open types, after proving the others if `closed`;
the proofs `nodes` are remembered. -/
def finishWf (wf : Array MVarId) (closed : Bool) (nodes : Array (Expr × Expr)) :
    TacticM (List MVarId) := do
  let mut rest := []
  for w in wf do
    if (← instantiateMVars (← w.getType)).hasExprMVar then rest := rest ++ [w]
    else if closed then solveWf w
  rememberProofs nodes
  return rest

/-- `runCheck` by the direct typing alone; `none` where it does not apply. -/
def fastCheck? (g : MVarId) (closed : Bool) : TacticM (Option (List MVarId)) := g.withContext do
  let some tg := parseHasType? (← instantiateMVars (← g.getType)) | return none
  if goalHasTypSubst tg false then return none
  let s ← saveState
  try
    let hyps ← if closed then wfHyps else pure #[]
    let (wf, nodes) ← fastProve g { tg with t := ← evalT tg.t } hyps closed
    return some (← finishWf wf closed nodes)
  catch _ =>
    s.restore
    return none

/-- Check a typing goal, returning the closedness premises with open types.
`closed := false` skips the rest of them (enough to learn a type). -/
def runCheck (g : MVarId) (closed := true) (names : List String := []) :
    TacticM (List MVarId) := do
  if let some rest ← fastCheck? g closed then return rest
  let ((), s) ← (do pushGoal g; drain).run { closed, names, fastFailed := some g }
  finishWf s.wf closed (s.checked.map (fun (ty, g) => (ty, mkMVar g)) ++ s.fastNodes)

/-- The type of `t` in `Γ`, if the checker finds one. -/
def inferTy? (H Δ Γ t : Expr) : TacticM (Option Expr) := do
  let key ← instantiateMVars (mkAppN (mkConst ``HasType) #[H, Δ, Γ, t])
  let store? ← if key.hasMVar then pure none else checkStore?
  if let some store := store? then
    if let some T := (← store.get).types.get? key then
      let lctx ← getLCtx
      unless T.hasAnyFVar (!lctx.contains ·) do
        return some T
  let s ← saveState
  try
    let T ← mkFreshExprMVar (mkConst ``Typ)
    let p ← mkFreshExprMVar ({ H, Δ, Γ, t, T : TyGoal }.toExpr)
    let _ ← runCheck p.mvarId! (closed := false)
    let T ← instantiateMVars T
    if let some store := store? then
      unless T.hasMVar do store.modify fun st => { st with types := st.types.insert key T }
    return some T
  catch _ =>
    s.restore
    return none

/-- Prove the main typing goal with the checker. -/
def checkMainGoal : TacticM Unit := do
  let (g, names) ← takeNames (← getMainGoal)
  for w in ← runCheck g (names := names) do solveWf w
  replaceMainGoal []

/-- `eq_tc`: prove a typing goal `Γ ⊢[Δ, H] t ⦂ T` with the checker. -/
elab "eq_tc" : tactic => withCheckCache checkMainGoal

/-- The typing lemmas `lemmas`, indexed by the head of the term each types. -/
def givenTypingLemmas (lemmas : Array Syntax) : TacticM (NameMap (Array Expr)) := do
  let mut out : NameMap (Array Expr) := {}
  for stx in lemmas do
    let lem ← instantiateMVars (← elabTermForApply stx (mayPostpone := false))
    if lem.hasMVar then throwError "type_check: the typing lemma{indentExpr lem}\nhas metavariables"
    let head ← forallTelescopeReducing (← inferType lem) fun _ concl => do
      let some tg := parseHasType? concl.consumeMData
        | throwError "type_check: {lem} does not conclude a typing judgement"
      match headConst? (← instantiateMVars tg.t) with
      | some c => if (ctorArgs c).isNone then return c
                  else throwError "type_check: {lem} types a constructor application"
      | none => throwError "type_check: {lem} does not type a combinator"
    out := out.insert head ((out.getD head #[]).push lem)
  return out

/-- `type_check [defs] using [lemmas]`: unfold `defs`, then `eq_tc`, typing terms
headed by a lemma's head by that lemma (kept folded). -/
syntax "type_check" (" [" Lean.Parser.Tactic.simpLemma,* "]")? (" using " "[" term,* "]")? :
  tactic

elab_rules : tactic
  | `(tactic| type_check $[[$args,*]]? $[using [$lems,*]]?) => do
      if let some args := args then
        unless args.getElems.isEmpty do
          evalTactic (← `(tactic| simp only [$args,*]))
      if (← getGoals).isEmpty then return
      let lemmas ← givenTypingLemmas ((lems.map (·.getElems)).getD #[])
      withCheckCache checkMainGoal (lemmas := lemmas)

end EqCalc
