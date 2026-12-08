import Rizzo.Util.Atoms
import Rizzo.Equality.Instantiate

/-!
The normaliser of the calculations: a reduction sequence (not a proof), one
leftmost-outermost redex whose side condition holds at a time, each with its
rule; `Step.lean` proves the steps. Leftmost-outermost matters: a `λ` bound by a
`let` is substituted before its inside is reduced, where its type is known.
Stuck redexes with unstable arguments are taken apart through `let`s. Without
types, β and `case` at value types are left to hints.
-/

open Lean Meta

namespace EqCalc

/-- The arguments of an application of the constructor `c` of `Term`. -/
def ctorArgs? (c : Name) (e : Expr) : Option (Array Expr) :=
  match termCtor? e with
  | some (c', args) => if c == c' then some args else none
  | none => none

/-- A proof of `p` by `decide` with the instance `inst` (else synthesised), if `decide p`
reduces to `true`; `none` if `p` has free variables or metavariables. -/
def decideProof? (p : Expr) (inst? : Option Expr := none) : MetaM (Option Expr) := do
  let p ← instantiateMVars p
  if p.hasExprMVar || p.hasFVar then return none
  let inst ← match inst? with
    | some inst => pure inst
    | none => synthInstance (mkApp (mkConst ``Decidable) p)
  unless (← whnfD (mkApp2 (mkConst ``Decidable.decide) p inst)).isConstOf ``Bool.true do
    return none
  return some (mkApp3 (mkConst ``of_decide_eq_true) p inst (boolRefl true))

/-- `Typ.Polynomial F`, decided. -/
def polynomialE (F : Expr) : MetaM Bool := do
  return (← decideProof? (mkApp (mkConst ``Typ.Polynomial) F)
    (mkApp (mkConst ``Typ.Polynomial.decidable) F)).isSome

/-- `Typ.StronglyPolynomial F`, decided. -/
def stronglyPolynomialE (F : Expr) : MetaM Bool := do
  return (← decideProof? (mkApp (mkConst ``Typ.StronglyPolynomial) F)
    (mkApp (mkConst ``Typ.StronglyPolynomial.decidable) F)).isSome

/-- `Term.usage k fn` on an evaluated term (`fn`: applied on the spot). A variable
of unknown index counts as one use; an unknown non-constructor as `Ω`. -/
partial def usageE (k : Nat) (fn : Bool) (e : Expr) : MetaM Usage := do
  match termCtor? e with
  | some (``Term.var, #[x]) =>
      match ← natVal? x with
      | some n => return if n == k then .one else .zero
      | none => return .one
  | some (``Term.app, #[s, t]) => return (← usageE k true s) + (← usageE k false t)
  | some (``Term.case, #[t, b₁, b₂]) =>
      return (← usageE k false t) + max (← usageE (k + 1) false b₁) (← usageE (k + 1) false b₂)
  | some (``Term.recur, #[F, _, s, t]) =>
      let u ← usageE (k + 1) false s
      return (if ← stronglyPolynomialE F then u + u else u.later) + (← usageE k false t)
  | some (``Term.delay, #[t]) => return (← usageE k false t).later
  | some (``Term.lam, #[b]) =>
      let u ← usageE (k + 1) false b
      return if fn then u else u.later
  | some (``Term.fix, #[b]) => return (← usageE (k + 1) false b).later
  | some (c, args) =>
      let ks := (ctorArgs c).get!
      let mut u := Usage.zero
      for (a, kind) in args.zip ks do
        if let .term b := kind then u := u + (← usageE (k + b) false a)
      return u
  | none =>
      if isAtomApp (← getEnv) e then return .zero
      match ← unfoldDefinition? e with
      | some d => usageE k fn (← evalT d)
      | none => return .thunk

/-- `NowOnly k` on an evaluated term. -/
def nowOnlyE (k : Nat) (e : Expr) : MetaM Bool := return decide ((← usageE k false e) ≤ .many)

/-- `Affine k` on an evaluated term. -/
def affineE (k : Nat) (e : Expr) : MetaM Bool := return decide ((← usageE k false e) ≤ .one)

/-- The body and the bound term of a `let`, `(λ b) t`. -/
def letParts? (e : Expr) : Option (Expr × Expr) :=
  match ctorArgs? ``Term.app e with
  | some #[f, t] =>
      match ctorArgs? ``Term.lam f with
      | some #[b] => some (b, t)
      | _ => none
  | _ => none

/-- `Term.dup n` on an evaluated term. A registered combinator is unfolded;
an unknown non-constructor has dup `1`. -/
partial def dupE (n : Nat) (e : Expr) : MetaM Usage := do
  match termCtor? e with
  | some (c, args) =>
      if c == ``Term.var || c == ``Term.unit || c == ``Term.chan || c == ``Term.never ||
          c == ``Term.delay then
        return if n == 0 then .thunk else .one
      if c == ``Term.lam then
        if n == 0 then return .thunk
        return ← dupE (n - 1) args[0]!
      if c == ``Term.app then
        return min (← dupE (n + 1) args[0]!) (← dupE 0 args[1]!)
      if c == ``Term.case then
        return min (← dupE 0 args[0]!) (min (← dupE n args[1]!) (← dupE n args[2]!))
      if c == ``Term.fix then return ← dupE n args[0]!
      unless n == 0 do return .one
      if c == ``Term.in1 || c == ``Term.in2 || c == ``Term.wait || c == ``Term.tail ||
          c == ``Term.watch || c == ``Term.pr1 || c == ``Term.pr2 then
        return ← dupE 0 args[0]!
      if c == ``Term.cons then return ← dupE 0 args[1]!
      if c == ``Term.pair || c == ``Term.select || c == ``Term.appE || c == ``Term.appA then
        return min (← dupE 0 args[0]!) (← dupE 0 args[1]!)
      if c == ``Term.head then return min .many (← dupE 0 args[0]!)
      if c == ``Term.sig && (ctorArgs? ``Term.never args[2]!).isSome then
        return ← dupE 0 args[1]!
      if c == ``Term.recur && (← polynomialE args[0]!) then
        return min (← dupE 0 args[2]!) (← dupE 0 args[3]!)
      return .one
  | none =>
      unless isAtomApp (← getEnv) e do return .one
      let some d ← unfoldDefinition? e | return .one
      dupE n (← evalT d)

/-- An evaluated term is stable (dup `Ω`). -/
def stableE (e : Expr) : MetaM Bool := return (← dupE 0 e) == .thunk

/-- The usage of `b`'s variable is at most the duplicability of `u` (ignoring the
extra duplicability at value types, unknown without types). -/
def usageLeDupE (b u : Expr) : MetaM Bool := do
  let g ← dupE 0 u
  if g == .thunk then return true
  return decide ((← usageE 0 false b) ≤ g)

/-- The redex at the root, if its side condition holds: contractum and rule. -/
def redex? (e : Expr) : MetaM (Option (Expr × Name)) := do
  if let some #[f, u] := ctorArgs? ``Term.app e then
    if let some #[b] := ctorArgs? ``Term.lam f then
      if ← usageLeDupE b u then return some (← instE b 0 u, ``Equality.EqJ.beta)
      return none
    -- `(let x = u in b) v = let x = u in b v`, when the `let`'s own redex is stuck
    if let some #[f', u'] := ctorArgs? ``Term.app f then
      if let some #[b] := ctorArgs? ``Term.lam f' then
        unless ← usageLeDupE b u' do
          return some (appT (lamT (appT b (← shiftE 0 u))) u', ``Equality.EqJ.app_letIn)
    return none
  if let some #[d₁, d₂] := ctorArgs? ``Term.appA e then
    if let (some #[s], some #[t]) := (ctorArgs? ``Term.delay d₁, ctorArgs? ``Term.delay d₂) then
      return some (mkApp (mkConst ``Term.delay) (appT s t), ``Equality.EqJ.appA_delay)
    return none
  if let some #[s] := ctorArgs? ``Term.head e then
    if let some #[_, h, _] := ctorArgs? ``Term.sig s then return some (h, ``Equality.EqJ.head_sig)
    return none
  if let some #[p] := ctorArgs? ``Term.pr1 e then
    if let some #[a, _] := ctorArgs? ``Term.pair p then return some (a, ``Equality.EqJ.pr1_beta)
    return none
  if let some #[p] := ctorArgs? ``Term.pr2 e then
    if let some #[_, b] := ctorArgs? ``Term.pair p then return some (b, ``Equality.EqJ.pr2_beta)
    return none
  if let some #[u, b₁, b₂] := ctorArgs? ``Term.case e then
    if let some #[v] := ctorArgs? ``Term.in1 u then
      if ← usageLeDupE b₁ v then return some (← instE b₁ 0 v, ``Equality.EqJ.case_beta1)
    if let some #[v] := ctorArgs? ``Term.in2 u then
      if ← usageLeDupE b₂ v then return some (← instE b₂ 0 v, ``Equality.EqJ.case_beta2)
    return none
  -- δ, for a definition that is neither a constructor nor a registered combinator
  if (termCtor? e).isNone && !isAtomApp (← getEnv) e then
    if let some _ := headConst? e then
      if let some d ← unfoldDefinition? e then return some (← evalT d, Name.anonymous)
  return none

/-- `c` with `c.inst 0 (head x₀) = t`, abstracting the reads of `head x₀` now
(also in `let` bodies), so that `NowOnly 0 c`; `none` if there are none. -/
partial def absHeadE (t : Expr) : MetaM (Option Expr) := do
  let (c, found) ← (go 0 (← shiftE 0 t)).run false
  return if found then some c else none
where
  /-- The term at binder depth `depth`, with whether a head was found. -/
  go (depth : Nat) (e : Expr) : StateT Bool MetaM Expr := do
    if let some #[x] := ctorArgs? ``Term.head e then
      if (← varIdx? x) == some (depth + 1) then
        set true
        return mkVar depth
    if let some (b, u) := letParts? e then
      return appT (lamT (← go (depth + 1) b)) (← go depth u)
    match termCtor? e with
    | some (``Term.lam, _) | some (``Term.delay, _) | some (``Term.fix, _) => return e
    | some (``Term.recur, #[F, B, st, t]) => return mkApp4 (mkConst ``Term.recur) F B st (← go depth t)
    | some (c, args) => mapCtorArgsM (fun b a => go (depth + b) a) c args
    | none => return e

/-- `(λ b) (a :: d)` for a stable `a`, `b` reading the head now: replace the head
by `a` (`beta` backwards, `head_let_stable`, `beta`). -/
def sigHeadSteps? (b A a d : Expr) : MetaM (Option (Array (Expr × Name))) := do
  let some c ← absHeadE b | return none
  let S := mkApp3 (mkConst ``Term.sig) A a d
  let a₁ ← shiftE 0 a
  let e₁ := appT (lamT (appT (lamT c) (mkApp (mkConst ``Term.head) (mkVar 0)))) S
  let e₂ := appT (lamT (appT (lamT c) a₁)) S
  let e₃ := appT (lamT (← instE c 0 a₁)) S
  return some #[(e₁, ``Equality.EqJ.beta), (e₂, ``Equality.EqJ.head_let_stable),
    (e₃, ``Equality.EqJ.beta)]

/-- `(λ b) v[p/x]` as `let x = p in (λ b↑) v` (`beta` backwards), then the inner redex
reduced: `let x = p in b↑[v]`. -/
def letOut (b v p : Expr) : MetaM (Array (Expr × Name)) := do
  let b₁ ← shiftE 1 b
  return #[(appT (lamT (appT (lamT b₁) v)) p, ``Equality.EqJ.beta),
    (appT (lamT (← instE b₁ 0 v)) p, ``Equality.EqJ.beta)]

/-- The steps that take a stuck redex apart through `let`s, so that no unstable
argument is evaluated twice. -/
def letSteps? (e : Expr) : MetaM (Option (Array (Expr × Name))) := do
  if let some #[f, u] := ctorArgs? ``Term.app e then
    let some #[b] := ctorArgs? ``Term.lam f | return none
    match termCtor? u with
    | some (``Term.sig, #[A, a, d]) =>
        if ← stableE a then return ← sigHeadSteps? b A a d
        -- the head bound by a `let` of its own first
        let b₁ ← shiftE 1 b
        let d₁ ← shiftE 0 d
        let some inner ← sigHeadSteps? b₁ A (mkVar 0) d₁ | return none
        let e₀ := appT (lamT (appT (lamT b₁) (mkApp3 (mkConst ``Term.sig) A (mkVar 0) d₁))) a
        return some (#[(e₀, ``Equality.EqJ.beta)] ++
          inner.map fun (x, r) => (appT (lamT x) a, r))
    | some (``Term.pair, #[p, q]) =>
        let pv ← stableE p
        let qv ← stableE q
        if pv && qv then return none
        let pair (x y : Expr) := mkApp2 (mkConst ``Term.pair) x y
        if !pv && qv then return some (← letOut b (pair (mkVar 0) (← shiftE 0 q)) p)
        if pv && !qv then return some (← letOut b (pair (← shiftE 0 p) (mkVar 0)) q)
        -- both: `(λ x . (λ y . (λ b↑↑) (x, y)) q↑) p`
        let q₁ ← shiftE 0 q
        let e₀ := appT (lamT (appT (lamT (← shiftE 1 b)) (pair (mkVar 0) q₁))) p
        let inner ← letOut (← shiftE 1 b) (pair (mkVar 1) (mkVar 0)) q₁
        return some (#[(e₀, ``Equality.EqJ.beta)] ++ inner.map fun (x, r) => (appT (lamT x) p, r))
    | some (c, #[p]) =>
        unless c == ``Term.in1 || c == ``Term.in2 do return none
        if ← stableE p then return none
        return some (← letOut b (mkApp (mkConst c) (mkVar 0)) p)
    | _ => return none
  if let some #[u, b₁, b₂] := ctorArgs? ``Term.case e then
    for (inj, bk, rule) in [(``Term.in1, b₁, ``Equality.EqJ.case_beta1),
        (``Term.in2, b₂, ``Equality.EqJ.case_beta2)] do
      if let some #[p] := ctorArgs? inj u then
        if ← stableE p then return none
        unless ← nowOnlyE 0 bk do return none
        -- `case (inj p) b₁ b₂ = (λ x . case (inj x) b₁↑ b₂↑) p = (λ bₖ) p`
        let c₀ := mkApp3 (mkConst ``Term.case) (mkApp (mkConst inj) (mkVar 0)) (← shiftE 1 b₁)
          (← shiftE 1 b₂)
        return some #[(appT (lamT c₀) p, ``Equality.EqJ.beta), (appT (lamT bk) p, rule)]
  return none

/-- Root redexes reduced only once nothing inside can be: `arg_letIn` and
`letSteps?`. -/
def lateRedex? (e : Expr) : MetaM (Option (Array (Expr × Name))) := do
  if let some #[f, u] := ctorArgs? ``Term.app e then
    if let some #[_] := ctorArgs? ``Term.lam f then
      -- `(λ b) (let y = u' in b') = let y = u' in (λ b↑) b'`
      if let some #[f', u'] := ctorArgs? ``Term.app u then
        if let some #[b'] := ctorArgs? ``Term.lam f' then
          return some #[(appT (lamT (appT (← shiftE 0 f) b')) u', ``Equality.EqJ.arg_letIn)]
  letSteps? e

/-- The steps of `step` from `e` until it finds none, at most `fuel` steps. -/
def chainBy {m : Type → Type} [Monad m] [MonadError m]
    (step : Expr → m (Option (Array (Expr × Name)))) (e : Expr) (fuel : Nat) :
    m (Array (Expr × Name)) := do
  let mut out := #[]
  let mut cur := e
  for _ in [:fuel] do
    match ← step cur with
    | some steps =>
        out := out ++ steps
        cur := steps.back!.1
    | none => return out
  throwError "the normaliser did not terminate on{indentExpr e}"

/-- The next step (or group of steps) at the leftmost-outermost redex. The state
caches terms known to be normal; a step changes only the path to its redex. -/
partial def normStepIn? (e : Expr) :
    StateRefT (Std.HashSet Expr) MetaM (Option (Array (Expr × Name))) := do
  if (← get).contains e then return none
  if let some r ← redex? e then return some #[r]
  let some (c, args) := termCtor? e | modify (·.insert e); return none
  let ks := (ctorArgs c).get!
  for i in [:args.size] do
    if let .term _ := ks[i]! then
      if let some steps ← normStepIn? args[i]! then
        return some (steps.map fun (a, r) => (mkAppN (mkConst c) (args.set! i a), r))
  let r ← lateRedex? e
  if r.isNone then modify (·.insert e)
  return r

/-- The reduction sequence of an evaluated term, with rules. The normal-term
cache persists across calls within a tactic. -/
def normChain (e : Expr) (fuel : Nat := 1000) : MetaM (Array (Expr × Name)) := do
  let go : StateRefT (Std.HashSet Expr) MetaM _ := chainBy normStepIn? e fuel
  let store? ← if e.hasExprMVar then pure none else checkStore?
  -- taken out of the store while computing, so it is updated in place
  let normal ← match store? with
    | some store => store.modifyGet fun st => (st.normal, { st with normal := {} })
    | none => pure {}
  let (out, normal) ← go.run normal
  if let some store := store? then store.modify fun st => { st with normal }
  return out

/-- The last term of `steps` from `e`. -/
def chainEnd (e : Expr) (steps : Array (Expr × Name)) : Expr := (steps.back?.map (·.1)).getD e

/-- The next term down the weak-head spine of `e` (the argument of a stuck `(λ b) a`, else the
function of an application, the scrutinee of a `case`, the argument of `head`, `tail`, `pr1`
or `pr2`), with the function that puts a term in its place. -/
def spineChild? (e : Expr) : Option (Expr × (Expr → Expr)) :=
  match termCtor? e with
  | some (``Term.app, #[f, a]) =>
      if (ctorArgs? ``Term.lam f).isSome then some (a, appT f) else some (f, (appT · a))
  | some (``Term.case, #[x, b₁, b₂]) => some (x, (mkApp3 (mkConst ``Term.case) · b₁ b₂))
  | some (c, #[x]) =>
      if c == ``Term.head || c == ``Term.tail || c == ``Term.pr1 || c == ``Term.pr2 then
        some (x, mkApp (mkConst c))
      else none
  | _ => none

mutual

/-- A redex on the weak-head spine below the root, contracted, with its rule. -/
partial def spineRedex? (e : Expr) : MetaM (Option (Expr × Name)) := do
  let some (x, put) := spineChild? e | return none
  return (← headRedex? x).map fun (x', r) => (put x', r)

/-- The redex at the root, or else on the weak-head spine. -/
partial def headRedex? (e : Expr) : MetaM (Option (Expr × Name)) := do
  if let some r ← redex? e then return some r
  spineRedex? e

end

/-- The reduction sequence to weak-head normal form, with rules. -/
def whnfChain (e : Expr) (fuel : Nat := 1000) : MetaM (Array (Expr × Name)) :=
  chainBy (fun e => return (← headRedex? e).map (#[·])) e fuel

/-- Unfolds a combinator heading the spine once, with the rule: `c a₁ … aₙ` becomes
`(t.inst 0 (delay c)) a₁ … aₙ` by `fix_unfold_of` for `c = fix t`, else is unfolded by δ
(no rule). -/
partial def combinatorBody? (e : Expr) : MetaM (Option (Expr × Name)) := do
  if let some #[f, a] := ctorArgs? ``Term.app e then
    return (← combinatorBody? f).map fun (f', r) => (appT f' a, r)
  unless isAtomApp (← getEnv) e do return none
  let some d ← unfoldDefinition? e | return none
  let d ← evalT d
  if let some #[t] := ctorArgs? ``Term.fix d then
    return some (← instE t 0 (mkApp (mkConst ``Term.delay) e), ``Equality.EqJ.fix_unfold_of)
  return some (d, .anonymous)

end EqCalc
