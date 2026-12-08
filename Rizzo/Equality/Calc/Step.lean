import Rizzo.Equality.Calc.Hint

/-!
The step engine of the calculational proofs, `eq_step [h₁, …, hₙ]`, for equations and
owned equations. The sides are compared top-down: hints are tried at each
position (both directions) before congruence. An unfolding hint's instance is compared
after normalisation, reducing only where the sides differ; failing that, combinators
named by the hints are unfolded lazily, each at most once per side along a path.
-/

open Lean Meta Elab Tactic

namespace EqCalc

-------------------------
-- The engine          --
-------------------------

/-- Record a difference that could not be justified. -/
def recordFailure (s t : Expr) (stored : Bool) (notes : Array MessageData) : EngineM Unit := do
  let names := (← read).names
  modify fun fs => fs.push { names, s, t, stored, notes }

/-- Run `x`; on failure restore the state, drop its recorded failures, return `none`. -/
def withRollback {α : Type} (x : EngineM α) : EngineM (Option α) := do
  let saved ← Tactic.saveState
  let before := (← get).size
  try some <$> x
  catch _ =>
    saved.restore
    modify (·.extract 0 before)
    return none

/-- The names for a subgoal's context: one more if it is under a binder. -/
def namesFor (Γ Γ' : Expr) : EngineM (List String) := do
  let names := (← read).names
  let Γ' ← instantiateMVars Γ'
  if Γ'.isAppOfArity ``List.cons 3 && Γ'.appArg! == (← instantiateMVars Γ) then
    return freshName names :: names
  return names

/-- Fix the open type of an equation (with `ctx`, also of its context) by typing its
sides. Needed for `case` branches whose summand type the scrutinee leaves open, which
`solveSide` would otherwise default to `𝟭`. -/
def fixType (g : MVarId) (stored : Bool) (ctx := false) : TacticM Unit := g.withContext do
  let some eg := parseRel? stored (← instantiateMVars (← g.getType)) | return
  unless (← instantiateMVars eg.A).hasExprMVar ||
      (ctx && (← instantiateMVars eg.Γ).hasExprMVar) do return
  let H ← emptyHeap
  for side in [eg.s, eg.t] do
    let s ← saveState
    let T? ← try some <$> quickTy eg.Δ (← instantiateMVars eg.Γ) (← instantiateMVars side)
      catch _ => do s.restore; inferTy? H eg.Δ eg.Γ side
    match T? with
    | some T =>
        if ← isDefEq eg.A T then
          unless (← instantiateMVars eg.A).hasExprMVar ||
              (ctx && (← instantiateMVars eg.Γ).hasExprMVar) do return
        else s.restore
    | none => s.restore

/-- The combinator heading the application spine of `e`, and its number of arguments. -/
partial def spineHead? (e : Expr) (k : Nat := 0) : MetaM (Option (Name × Nat)) := do
  match ctorArgs? ``Term.app e with
  | some #[f, _] => spineHead? f (k + 1)
  | _ =>
      let some c := headConst? e | return none
      return if isAtom (← getEnv) c then some (c, k) else none

/-- An application of one of `cs` at the weak head of `e` (including the argument of a
stuck β-redex), with the function that puts a term in its place. -/
partial def weakHeadSpine? (cs : List Name) (e : Expr) :
    MetaM (Option (Expr × (Expr → Expr))) := do
  if let some (c, _) ← spineHead? e then
    if cs.contains c then return some (e, id)
  let some (x, put) := spineChild? e | return none
  -- the argument of a stuck β-redex only at its head
  if (letParts? e).isSome then
    return if (← spineHead? x).any (cs.contains ·.1) then some (x, put) else none
  return (← weakHeadSpine? cs x).map fun (u, put') => (u, put ∘ put')

/-- An application spine `f a₁ … aₙ` cut `m` arguments from its end:
`f a₁ … aₙ₋ₘ`, and `aₙ₋ₘ₊₁ … aₙ`. -/
def spineCut (e : Expr) : Nat → Expr × Array Expr
  | 0 => (e, #[])
  | m + 1 =>
      match ctorArgs? ``Term.app e with
      | some #[f, a] => let (p, args) := spineCut f m; (p, args.push a)
      | _ => (e, #[])

/-- The right side of `c`'s unfolding lemma for `k` arguments, instantiated at `e`. -/
def unfoldInstance? (c : Name) (e : Expr) (k : Nat) : MetaM (Option Expr) := do
  let n := unfoldLemmaName c k
  unless (← getEnv).contains n do return none
  let (_, _, concl) ← forallMetaTelescopeReducing (← inferType (← mkConstFresh n))
  let some hg := parseRel? false (← whnfR (← instantiateMVars concl)) | return none
  let some Γ₀ ← listLit? hg.Γ | return none
  let l ← evalT hg.s
  let r ← evalT (← instantiateMVars hg.t)
  let some σ ← matchInst Γ₀.length l e r e | return none
  let σ ← σ.mapM fun u => do evalT (← instantiateMVars u)
  -- as `applyTermHint`: a non-substitutable argument is bound by a `let`
  unless ← substAllowed Γ₀ σ.toList l r do
    if let some (j, σ₁) ← letInstance? Γ₀ σ.toList l r then
      return some (appT (lamT (← substsE σ₁ r)) σ[j]!)
  return some (← substsE σ.toList r)

/-- The one term argument in which two applications of the same constructor differ, if unique. -/
def diffArg? (a b : Expr) : Option (Name × Nat) := Id.run do
  let some (c, xs) := termCtor? a | return none
  let some (c', ys) := termCtor? b | return none
  unless c == c' do return none
  let ks := (ctorArgs c).get!
  let mut found := none
  for i in [:xs.size] do
    unless xs[i]! == ys[i]! do
      unless ks[i]! matches .term _ do return none
      if found.isSome then return none
      found := some i
  return found.map (c, ·)

/-- The rules of `≗` at a former whose term arguments are all result positions. -/
def ownCongrs : List (Name × Name) :=
  [(``Term.lam, ``Equality.EqJ.own_lam), (``Term.pair, ``Equality.EqJ.own_pair),
   (``Term.sig, ``Equality.EqJ.own_sig),
   (``Term.in1, ``Equality.EqJ.own_in1), (``Term.in2, ``Equality.EqJ.own_in2),
   (``Term.pr1, ``Equality.EqJ.own_pr1), (``Term.pr2, ``Equality.EqJ.own_pr2),
   (``Term.cons, ``Equality.EqJ.own_cons), (``Term.head, ``Equality.EqJ.own_head),
   (``Term.tail, ``Equality.EqJ.own_tail), (``Term.watch, ``Equality.EqJ.own_watch),
   (``Term.wait, ``Equality.EqJ.own_wait)]

/-- The rules of `≗` at a former with one argument the sides must share, and its index:
the argument of an application and of `⊛`, the scrutinee of `case`, the function of `⧁`. -/
def ownCongrsFixed : List (Name × Nat × Name) :=
  [(``Term.app, 1, ``Equality.EqJ.own_app), (``Term.case, 0, ``Equality.EqJ.own_case),
   (``Term.appE, 0, ``Equality.EqJ.own_appE), (``Term.appA, 1, ``Equality.EqJ.own_appA)]

/-- The goal `g`, an equation (owned, if `stored`), with its sides evaluated. -/
def evalGoal (g : MVarId) (stored : Bool) (who := "eq_step") : MetaM (MVarId × EqGoal) := do
  let some eg := parseRel? stored (← whnfR (← instantiateMVars (← g.getType)))
    | throwError "{who}: not an {if stored then "owned equation" else "equation"}:{indentExpr (← g.getType)}"
  let eg := { eg with s := ← evalT eg.s, t := ← evalT eg.t }
  return (← g.replaceTargetDefEq eg.toExpr, eg)

/-- A term equal to itself by `rule` (`refl` or `own_refl`), with its typing premise. -/
def reflBy (g : MVarId) (rule : Name) : EngineM Unit := do
  let gs ← g.apply (mkConst rule) { newGoals := .nonDependentOnly }
  solveSide gs (← read).names

/-- Run the engine with the hints (none by default), failing with its report. -/
def runEngine {α} (names : List String) (x : EngineM α) (hints : Array Hint := #[])
    (consts? : Option HintConsts := none) : TacticM α := do
  let hintConsts ← match consts? with
    | some consts => pure consts
    | none => IO.mkRef {}
  let (res, fs) ← ((try Except.ok <$> x catch ex => pure (.error ex)).run
    { hints, names, hintConsts }).run #[]
  match res with
  | .ok a => return a
  | .error ex => failWith ex fs

mutual

/-- Try the hints at `g`; the reasons they failed, for the report. -/
partial def tryHints (g : MVarId) (stored : Bool) : EngineM (Bool × Array MessageData) := do
  let mut notes := #[]
  for h in (← read).hints do
    -- a term hint, and whether its instance is compared after normalisation
    let (stx, norm) : Lean.Term × Bool ← match h with
      | .sorry_ =>
          admitGoal g
          return (true, notes)
      | .norm => continue
      | .tactic tac =>
          if stored then continue
          let pos := tac.raw.getPos?.map (·.byteIdx)
          let broken ← match (← read).hintErrors with
            | some ref => pure ((← ref.get).any (·.1 == pos))
            | none => pure false
          if broken then continue
          let s ← Tactic.saveState
          let n ← messageCount
          -- not `try`: it would restore the state, and the errors with it
          let res ← Tactic.tryCatch (Except.ok <$> Tactic.run g (evalTactic tac))
            (pure ∘ .error)
          -- an error the tactic logged (and recovered from) is one in the hint: `runStep`
          -- reports it once the engine is done
          let errs ← errorsSince n
          if !errs.isEmpty then
            if let some ref := (← read).hintErrors then
              s.restore
              ref.modify (·.push (pos, errs))
              continue
          match res with
          | .ok [] => return (true, notes)
          | .ok _ =>
              s.restore
              notes := notes.push m!"by {tac}: goals remain"
              continue
          | .error ex =>
              s.restore
              notes := notes.push m!"by {tac}: {ex.toMessageData}"
              continue
      | .unfold _ n => pure (mkIdent n, true)
      | .normalized stx => pure (stx, true)
      | .term stx => pure (stx, false)
    if stored && norm then continue
    for fwd in [true, false] do
      let s ← Tactic.saveState
      let out ← try applyTermHint g stx fwd stored (← read).hintConsts (← read).names
        catch ex => pure (.side ex.toMessageData)
      let out ← match out, norm with
        | .gives e, true => do
            s.restore
            try applyNormalized g stx fwd e
            catch ex => pure (.side ex.toMessageData)
        | out, _ => pure out
      match out with
      | .ok => return (true, notes)
      | .noMatch => s.restore
      | .gives e =>
          s.restore
          let e' ← ppTerm (← read).names e
          notes := notes.push
            m!"{stx} {if fwd then "" else "(backwards) "}matches, but gives{indentD e'}"
      | .side msg =>
          s.restore
          notes := notes.push
            m!"{stx} {if fwd then "" else "(backwards) "}matches, but{indentD msg}"
  return (false, notes)

/-- Apply hint `stx` whose instance `e` is not literally the other side: succeed if the
two have the same normal form, proving the gap by reducing only where they differ. -/
partial def applyNormalized (g : MVarId) (stx : Lean.Term) (fwd : Bool) (e : Expr) :
    EngineM Outcome := g.withContext do
  let some eg := parseRel? false (← instantiateMVars (← g.getType)) | return .noMatch
  let other := if fwd then eg.t else eg.s
  let steps ← normChain e
  let nf := chainEnd e steps
  let otherSteps ← if ← isDefEq nf other then pure #[] else normChain other
  if steps.isEmpty && otherSteps.isEmpty then return .gives e
  unless ← isDefEq nf (chainEnd other otherSteps) do return .gives nf
  let h ← mkFreshExprSyntheticOpaqueMVar
    ((if fwd then { eg with t := e } else { eg with s := e }).toExpr)
  match ← applyTermHint h.mvarId! stx fwd false (← read).hintConsts (← read).names with
  | .ok => pure ()
  | out => return out
  let m ← mkFreshExprSyntheticOpaqueMVar
    ((if fwd then { eg with s := e, t := other } else { eg with s := other, t := e }).toExpr)
  let before := (← get).size
  try
    withReader (fun c => { c with hints := #[], normalise := true })
      (proveEq m.mvarId!)
  catch ex =>
    let fs ← get
    modify fun fs' => fs'.extract 0 before
    failWith ex (fs.extract before fs.size)
  let proof ← mkAppM ``Equality.EqJ.trans (if fwd then #[h, m] else #[m, h])
  unless ← isDefEq (← inferType proof) (← g.getType) do return .gives nf
  g.assign proof
  return .ok

/-- Prove `s = t` along a reduction sequence from `s`; consecutive steps inside one
constructor argument share a single congruence. -/
partial def proveChain (eg : EqGoal) (s : Expr) (steps : Array (Expr × Name)) :
    EngineM Expr :=
  proveSteps eg (#[s] ++ steps.map (·.1)) (steps.map (·.2)) 0 steps.size

/-- `terms[lo] = terms[hi]`, step `k` of `terms` being by `rules[k]`. -/
partial def proveSteps (eg : EqGoal) (terms : Array Expr) (rules : Array Name) (lo hi : Nat) :
    EngineM Expr := do
  let mut proofs := #[]
  let mut k := lo
  while k < hi do
    match diffArg? terms[k]! terms[k + 1]! with
    | some (c, i) =>
        let mut m := k + 1
        while m < hi && diffArg? terms[m]! terms[m + 1]! == some (c, i) do m := m + 1
        let p ← match ← withRollback (proveInside eg terms rules c i k m) with
          | some p => pure p
          | none => do
              let mut ps := #[]
              for j in [k:m] do ps := ps.push (← proveStep eg terms[j]! terms[j + 1]! rules[j]!)
              transChain ps
        proofs := proofs.push p
        k := m
    | none =>
        proofs := proofs.push (← proveStep eg terms[k]! terms[k + 1]! rules[k]!)
        k := k + 1
  if proofs.isEmpty then
    let p ← mkFreshExprSyntheticOpaqueMVar
      ({ eg with s := terms[lo]!, t := terms[lo]! }.toExpr)
    reflBy p.mvarId! ``Equality.EqJ.refl
    return p
  transChain proofs

/-- Steps `lo` to `m`, all inside argument `i` of constructor `c`, by its congruence. -/
partial def proveInside (eg : EqGoal) (terms : Array Expr) (rules : Array Name) (c : Name)
    (i lo m : Nat) : EngineM Expr := do
  let s := terms[lo]!
  let t := terms[m]!
  let args := (terms.extract lo (m + 1)).map fun e => ((termCtor? e).map (·.2[i]!)).getD e
  let g ← mkFreshExprSyntheticOpaqueMVar ({ eg with s, t }.toExpr)
  let prove (g' : MVarId) (stored : Bool) : EngineM Unit := g'.withContext do
    let g' ← if stored then ownEq g' else pure g'
    if let some eg' := parseRel? false (← instantiateMVars (← g'.getType)) then
      if eg'.s == args[0]! && eg'.t == args.back! then
        g'.assign (← proveSteps eg' args (rules.extract lo m) 0 (m - lo))
        return
    proveEq g'
  congr g.mvarId! c (some prove)
  return g

/-- One step `s = t` of a reduction sequence, with its rule as the only hint. -/
partial def proveStep (eg : EqGoal) (s t : Expr) (rule : Name) : EngineM Expr := do
  let p ← mkFreshExprSyntheticOpaqueMVar ({ eg with s, t }.toExpr)
  let hints := if rule.isAnonymous then #[] else #[.term (mkIdent rule)]
  runEngine (← read).names (proveEq p.mvarId!) hints (← read).hintConsts
  return p

/-- Lazy unfolding: normalise both sides; if already normal, unfold a hinted combinator
at a side's weak head and compare again (each combinator once per side along a path). -/
partial def lazyUnfold (g : MVarId) : EngineM Bool := g.withContext do
  let ctx ← read
  let atoms := ctx.hints.foldl (init := ([] : List Name)) fun acc h =>
    match h with
    | .unfold c _ => if acc.contains c then acc else acc ++ [c]
    | _ => acc
  if atoms.isEmpty && !ctx.normalise && !(ctx.hints.any (· matches .norm)) then return false
  let some eg := parseRel? false (← instantiateMVars (← g.getType)) | return false
  let s ← evalT eg.s
  let t ← evalT eg.t
  let cs ← normChain s
  let ct ← normChain t
  if !cs.isEmpty || !ct.isEmpty then
    return (← withRollback (proveViaChains g { eg with s, t } cs ct)).isSome
  for left in [true, false] do
    let (side, other) := if left then (s, t) else (t, s)
    for c in atoms do
      if ctx.unfolded.contains (left, c) then continue
      let some (u, put) ← weakHeadSpine? [c] side | continue
      let some (_, k) ← spineHead? u | continue
      -- also try lemmas for fewer arguments: the normaliser's `beta` may then substitute
      -- an unstable argument that the full lemma would bind by a `let`
      for k' in (List.range k).reverse do
        let (pre, args) := spineCut u (k - (k' + 1))
        let some pre' ← unfoldInstance? c pre (k' + 1) | continue
        let u' := args.foldl appT pre'
        let done ← withRollback do
          let side' ← evalT (put u')
          let pu ← mkFreshExprSyntheticOpaqueMVar ({ eg with s := side, t := side' }.toExpr)
          withReader (fun c' => { c' with unfolded := atoms.map ((true, ·)) ++ atoms.map ((false, ·)) })
            (proveEq pu.mvarId!)
          let cn ← normChain side'
          let side'' := chainEnd side' cn
          let mut pside := pu
          if !cn.isEmpty then
            pside ← mkAppM ``Equality.EqJ.trans
              #[pside, ← proveChain { eg with s := side', t := side'' } side' cn]
          let rest ← mkFreshExprSyntheticOpaqueMVar ((if left then { eg with s := side'', t := other }
            else { eg with s := other, t := side'' }).toExpr)
          withReader (fun c' => { c' with unfolded := (left, c) :: ctx.unfolded })
            (proveEq rest.mvarId!)
          let p ← if left then mkAppM ``Equality.EqJ.trans #[pside, rest]
            else mkAppM ``Equality.EqJ.trans #[rest, ← mkAppM ``Equality.EqJ.sym #[pside]]
          g.assign p
        if done.isSome then return true
  return false

/-- Prove an equation `Γ ⊢[Δ] s = t ⦂ A`. -/
partial def proveEq (g : MVarId) : EngineM Unit := g.withContext do
  let (g, eg) ← evalGoal g false
  let (s, t) := (eg.s, eg.t)
  if s == t then return ← reflBy g ``Equality.EqJ.refl
  let (ok, notes) ← tryHints g false
  if ok then return
  if (← read).normalise && (← read).whnfFirst then
    if ← whnfFirst g eg then return
  match termCtor? s, termCtor? t with
  | some (c, _), some (c', _) =>
      if c == c' && c != ``Term.var then
        let before := (← get).size
        let st ← Tactic.saveState
        try return ← congr g c
        catch ex =>
          let fs ← get
          st.restore
          modify fun fs' => fs'.extract 0 before
          if ← lazyUnfold g then return
          set fs
          if (← get).size == before then
            st.restore
            recordFailure s t false (notes.push m!"congruence: {ex.toMessageData}")
          else if !notes.isEmpty then
            -- a hint matched here but failed: report it, not congruence's failures below
            modify fun fs => fs.extract 0 before
            recordFailure s t false notes
          throw ex
  | _, _ => pure ()
  if ← isDefEq s t then return ← reflBy g ``Equality.EqJ.refl
  if ← lazyUnfold g then return
  recordFailure s t false notes
  throwError "eq_step: a difference is not justified"

/-- Prove `g` by first reducing both sides to weak-head normal form; `false` if both
already are. -/
partial def whnfFirst (g : MVarId) (eg : EqGoal) : EngineM Bool := do
  let cs ← whnfChain eg.s
  let ct ← whnfChain eg.t
  if cs.isEmpty && ct.isEmpty then return false
  if (← withRollback (proveViaChains g eg cs ct)).isNone then
    withReader (fun c => { c with whnfFirst := false }) (proveEq g)
  return true

/-- Prove `g` from reduction sequences `cs`, `ct` of its sides and an equation of their ends. -/
partial def proveViaChains (g : MVarId) (eg : EqGoal) (cs ct : Array (Expr × Name)) :
    EngineM Unit := do
  let s' := chainEnd eg.s cs
  let t' := chainEnd eg.t ct
  let m ← mkFreshExprSyntheticOpaqueMVar ({ eg with s := s', t := t' }.toExpr)
  proveEq m.mvarId!
  let mut p := m
  if !cs.isEmpty then
    p ← mkAppM ``Equality.EqJ.trans #[← proveChain { eg with t := s' } eg.s cs, p]
  if !ct.isEmpty then
    let q ← proveChain { eg with s := eg.t, t := t' } eg.t ct
    p ← mkAppM ``Equality.EqJ.trans #[p, ← mkAppM ``Equality.EqJ.sym #[q]]
  g.assign p

/-- Prove `Γ ⊢[Δ] s ≗ t ⦂ A` by a hint, or through a result position (the body of a
`delay`, `ownCongrs`, `ownCongrsFixed`, either argument of `select`).
`notes?`: the hints already failed at the top for these reasons. -/
partial def proveOwn (g : MVarId) (notes? : Option (Array MessageData) := none) :
    EngineM Unit := g.withContext do
  let (g, eg) ← evalGoal g true
  let (s, t) := (eg.s, eg.t)
  if s == t then return ← reflBy g ``Equality.EqJ.own_refl
  let notes ← match notes? with
    | some notes => pure notes
    | none =>
        let (ok, notes) ← tryHints g true
        if ok then return
        pure notes
  if let (some (c, xs), some (c', ys)) := (termCtor? s, termCtor? t) then
    if c == c' then
      if c == ``Term.delay then
        let gs ← g.apply (mkConst ``Equality.EqJ.own_delay) { newGoals := .nonDependentOnly }
        for g' in gs do proveOwn g'
        return
      if let some rule := ownCongrs.lookup c then return ← congrOwn g rule
      if let some (k, rule) := ownCongrsFixed.lookup c then
        if ← isDefEq xs[k]! ys[k]! then return ← congrOwn g rule
      if c == ``Term.select then
        if ← isDefEq xs[1]! ys[1]! then return ← congrOwn g ``Equality.EqJ.own_selectL
        if ← isDefEq xs[0]! ys[0]! then return ← congrOwn g ``Equality.EqJ.own_selectR
  recordFailure s t true notes
  throwError "eq_step: a difference under ownership is not justified"

/-- Prove a signal's stored tail: by a hint, as an equation (`own_eq`), else by `proveOwn`. -/
partial def proveTail (g : MVarId) : EngineM Unit := g.withContext do
  let (g, eg) ← evalGoal g true
  if eg.s == eg.t then return ← reflBy g ``Equality.EqJ.own_refl
  let (ok, notes) ← tryHints g true
  if ok then return
  let st ← Tactic.saveState
  let before := (← get).size
  try proveEq (← ownEq g)
  catch _ =>
    st.restore
    proveOwn g notes
    modify fun fs => fs.extract 0 before

/-- Reduce the owned-equality goal `g` to an equation (`own_eq`). -/
partial def ownEq (g : MVarId) : EngineM MVarId := do
  let gs ← g.apply (mkConst ``Equality.EqJ.own_eq) { newGoals := .nonDependentOnly }
  let [g'] := gs | throwError "eq_step: own_eq left {gs.length} goals"
  return g'

/-- Apply the congruence rule of the former `c`; `prove`, if given, proves its premises. -/
partial def congr (g : MVarId) (c : Name)
    (prove : Option (MVarId → Bool → EngineM Unit) := none) : EngineM Unit := do
  if c == ``Term.delay then
    let gs ← g.apply (mkConst ``Equality.EqJ.delay) { newGoals := .nonDependentOnly }
    for g' in gs do
      match prove with
      | some f => f g' false
      | none => proveEq g'
    return
  congrEq g (Name.str ``Equality.EqJ c.getString!) prove

/-- Apply a congruence rule of the equations, and prove its premises. -/
partial def congrEq (g : MVarId) (rule : Name)
    (prove : Option (MVarId → Bool → EngineM Unit) := none) : EngineM Unit := do
  let some eg := parseRel? false (← instantiateMVars (← g.getType)) | return
  let gs ← g.apply (mkConst rule) { newGoals := .nonDependentOnly }
  subgoals eg.Γ gs prove

/-- Apply a congruence rule of owned equality; side goals are solved before the premises. -/
partial def congrOwn (g : MVarId) (rule : Name) : EngineM Unit := do
  let some eg := parseRel? true (← instantiateMVars (← g.getType)) | return
  let gs ← g.apply (mkConst rule) { newGoals := .nonDependentOnly }
  subgoals eg.Γ gs (some fun g' _ => proveOwn g') (sideFirst := true)

/-- Prove a congruence rule's premises: equations (by `prove` if given), then side conditions
(before the equations, if `sideFirst`). -/
partial def subgoals (Γ : Expr) (gs : List MVarId)
    (prove : Option (MVarId → Bool → EngineM Unit) := none) (sideFirst := false) :
    EngineM Unit := do
  let mut eqs := #[]
  let mut side := #[]
  for g' in gs do
    match parseJdg? (← instantiateMVars (← g'.getType)) with
    | some eg' => eqs := eqs.push (g', eg'.stored)
    | none => side := side.push g'
  -- last premise first (the argument's type is easiest); open contexts only in a second
  -- pass, since inference in an open context is not cached
  for (g', stored) in eqs.reverse do fixType g' stored
  for (g', stored) in eqs do fixType g' stored (ctx := true)
  if sideFirst then solveSide side.toList (← read).names
  for (g', stored) in eqs do
    let ty ← instantiateMVars (← g'.getType)
    let some eg' := parseRel? stored ty | continue
    let names ← namesFor Γ eg'.Γ
    withReader (fun c => { c with names }) do
      match prove with
      | some f => f g' stored
      | none => if stored then proveTail g' else proveEq g'
  unless sideFirst do solveSide side.toList (← read).names

end

/-- Prove `s = t` along a reduction sequence from `s`, outside a step. -/
def proveChainT (eg : EqGoal) (s : Expr) (steps : Array (Expr × Name)) : TacticM Expr :=
  withCheckCache (runEngine [] (proveChain eg s steps))

/-- Prove goal `g` with the hints, or fail with the report. An owned-equality goal is tried
as an equation first, unless `storedOnly`. Errors in a hint are logged at the hint, and
the step aborted (`checkTermHints`). -/
def runStep (g : MVarId) (hints : Array Hint) (names : List String)
    (consts? : Option HintConsts := none) (storedOnly := false) : TacticM Unit :=
    withCheckCache do
  let stored := (parseJdg? (← whnfR (← instantiateMVars (← g.getType)))).any (·.stored)
  let act : EngineM (Option Exception) := do
    try
      if !stored then proveEq g
      else if storedOnly then proveOwn g
      else proveTail g
      return none
    catch ex => return some ex
  let consts ← match consts? with
    | some consts => pure consts
    | none => IO.mkRef {}
  checkTermHints g hints consts
  let hintErrors : HintErrors ← IO.mkRef #[]
  let saved ← Tactic.saveState
  let (res, fs) ←
    (act.run { hints, names, hintConsts := consts, hintErrors := some hintErrors }).run #[]
  let errs := (← hintErrors.get).flatMap (·.2)
  unless errs.isEmpty do
    saved.restore
    errs.forM logMessage
    throwAbortTactic
  if let some ex := res then failWith ex fs

/-- `eq_step [h₁, …, hₙ]`: prove `s = t` or `s ≗ t` from the hints, handling congruence,
direction and side conditions. -/
syntax (name := eqStep) "eq_step" (" [" eqHint,* "]")? : tactic

elab_rules : tactic
  | `(tactic| eq_step $[[$hs,*]]?) => do
    let mut hints := #[]
    for h in hs.map (·.getElems) |>.getD #[] do
      hints := hints ++ (← expandHint h)
    let (g, names) ← takeNames (← getMainGoal)
    runStep g hints names
    replaceMainGoal []

end EqCalc
