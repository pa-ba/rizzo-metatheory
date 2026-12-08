import Rizzo.Equality.Calc.Side

/-!
The goals and hints of the step engine. A term hint is elaborated once and
applied to fresh metavariables at each use. A lemma stated for the variables of
a context is matched against a term (`matchAux`).
-/

open Lean Meta Elab Tactic

namespace EqCalc

-------------------------
-- Matching            --
-------------------------

/-- Match the pattern `p` (context of `n` variables, binder depth `d`) against `t`,
extending the assignment. A context variable `var (d + k)` matches any subterm
free of the `d` innermost variables, lowered by `d`. -/
partial def matchAux (n : Nat) (p t : Expr) (d : Nat) :
    StateT (Array (Option Expr)) MetaM Bool := do
  match termCtor? p with
  | some (``Term.var, #[x]) =>
      let some k ← natVal? x | return false
      if k < d then
        -- a variable bound in the pattern is the same variable in the term
        return (← varIdx? t) == some k
      let j := k - d
      if j ≥ n then return false
      let some u ← unshiftE d t | return false
      match (← get)[j]! with
      | none =>
          modify (·.set! j (some u))
          return true
      | some u' => isDefEq u u'
  | some (c, args) =>
      match termCtor? t with
      | some (c', args') =>
          if c != c' then return false
          let ks := (ctorArgs c).get!
          for i in [:args.size] do
            match ks[i]! with
            | .term b => unless ← matchAux n args[i]! args'[i]! (d + b) do return false
            | .other => unless ← isDefEq args[i]! args'[i]! do return false
          return true
      | none => return false
  | none => isDefEq p t

/-- The terms `σ` with `l.substs σ = s`; variables `l` lacks are found by matching `r`
against `t`. -/
def matchInst (n : Nat) (l s : Expr) (r t : Expr) : MetaM (Option (Array Expr)) := do
  let (ok, σ) ← (matchAux n l s 0).run (Array.replicate n none)
  unless ok do return none
  let mut σ := σ
  if σ.any Option.isNone then
    let (ok, σ') ← (matchAux n r t 0).run σ
    unless ok do return none
    σ := σ'
  if σ.all Option.isSome then return some (σ.map Option.get!) else return none

-------------------------
-- Goals               --
-------------------------

/-- A judgement `EqJ Δ m Γ s t A` taken apart; `stored` for owned equality. -/
structure EqGoal where
  Δ : Expr
  stored : Bool := false
  Γ : Expr
  s : Expr
  t : Expr
  A : Expr

/-- A judgement `EqJ` at a mode, taken apart. -/
def parseJdg? (e : Expr) : Option EqGoal :=
  if e.isAppOfArity ``Equality.EqJ 6 then
    let a := e.getAppArgs
    let mk (stored : Bool) : EqGoal := ⟨a[0]!, stored, a[2]!, a[3]!, a[4]!, a[5]!⟩
    if a[1]!.isConstOf ``Equality.Mode.eq then some (mk false)
    else if a[1]!.isConstOf ``Equality.Mode.own then some (mk true)
    else none
  else none

/-- A judgement of the mode `stored`, taken apart. -/
def parseRel? (stored : Bool) (e : Expr) : Option EqGoal :=
  (parseJdg? e).filter (·.stored == stored)

def EqGoal.toExpr (g : EqGoal) : Expr :=
  mkAppN (mkConst ``Equality.EqJ) #[g.Δ, modeE g.stored, g.Γ, g.s, g.t, g.A]

-------------------------
-- Hints               --
-------------------------

/-- A hint: a term (rule, lemma, hypothesis), an unfolding lemma, a tactic, or `sorry`. -/
inductive Hint where
  | term (stx : Lean.Term)
  /-- a rule whose instance is also compared after normalisation (`normalizedHints`) -/
  | normalized (stx : Lean.Term)
  /-- the unfolding lemma `name` of the combinator `atom` -/
  | unfold (atom : Name) (name : Name)
  | tactic (stx : TSyntax ``Lean.Parser.Tactic.tacticSeq)
  /-- justify a difference by normalising both sides (added by `beta`, `case_beta`) -/
  | norm
  | sorry_

/-- A hint as written: a term (incl. `by tac`, `sorry`) or `unfold c₁ … cₙ`. -/
syntax eqHint := ("unfold" (ppSpace ident)+) <|> term

/-- Names that stand for several rules, or for a rule's derived forms. -/
def aliases : List (Name × List Name) :=
  [(`beta, [``Equality.EqJ.beta]),
   (`case_beta, [``Equality.EqJ.case_beta1, ``Equality.EqJ.case_beta2]),
   (`pr_beta, [``Equality.EqJ.pr1_beta, ``Equality.EqJ.pr2_beta]),
   (`sum_eta, [``Equality.EqJ.sum_eta_stable, ``Equality.EqJ.sum_eta]),
   (`sum_eta3, [``Equality.EqJ.sum_eta3]),
   (`sig_eta, [``Equality.EqJ.sig_eta, ``Equality.EqJ.sig_eta_repeatable]),
   (`prod_eta, [``Equality.EqJ.prod_eta, ``Equality.EqJ.prod_eta_repeatable]),
   (`fix_unfold, [``Equality.EqJ.fix_unfold_of])]

/-- Aliases whose steps may also be justified by normalisation. -/
def normAliases : List Name := [`beta, `case_beta]

/-- Rules whose instance holds redexes (it substitutes an injection or a pair), so
it is also compared after normalisation. -/
def normalizedHints : List Name := [`sum_eta, `sum_eta3, `prod_eta]

/-- The hints a term stands for: the rules of an alias, or itself. -/
def expandTermHint (stx : Lean.Term) : Array Hint :=
  match stx with
  | `(by $tac) => #[.tactic tac]
  | `(sorry) => #[.sorry_]
  | `($x:ident) =>
      let mk := if normalizedHints.contains x.getId then Hint.normalized else Hint.term
      match aliases.lookup x.getId with
      | some ns =>
          (ns.map fun n => mk (mkIdent n)).toArray ++
            (if normAliases.contains x.getId then #[.norm] else #[])
      | none => #[mk stx]
  | _ => #[.term stx]

/-- The hints a hint as written stands for. -/
def expandHint (stx : TSyntax ``eqHint) : CoreM (Array Hint) := do
  match stx with
  | `(eqHint| unfold $cs*) =>
      let mut out := #[]
      for c in cs do
        let n ← realizeGlobalConstNoOverloadWithInfo c
        let ls := unfoldLemmas (← getEnv) n
        if ls.isEmpty then
          throwErrorAt c "{n} has no unfolding lemmas: it is not a fixed point registered by `eq_atom`"
        out := out ++ ls.map (.unfold n)
      return out
  | `(eqHint| $t:term) => return expandTermHint t
  | _ => throwUnsupportedSyntax

/-- Elaborate a term hint with `Equality.EqJ` open. Only the name-resolution part
of `open` is done: much cheaper, and the namespace has no scoped declarations. -/
def elabHint (stx : Lean.Term) : TacticM Expr := do
  let opens := [OpenDecl.simple ``Equality.EqJ []]
  withTheReader Core.Context (fun ctx => { ctx with openDecls := opens ++ ctx.openDecls }) do
  Term.withoutErrToSorry do
    let e ← Term.elabTerm stx none
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e

/-- The number of messages logged so far. -/
def messageCount : CoreM Nat := do
  let log ← Core.getMessageLog
  return log.reported.size + log.unreported.size

/-- Cache: an identifier hint and its position ↦ the constant and its number of
implicit arguments. -/
abbrev HintConsts := IO.Ref (Std.HashMap (Name × Option Nat) (Name × Nat))

/-- `elabHint`, elaborating an identifier for a global constant only once; later
uses apply the constant to fresh metavariables. Local names, and identifiers
whose elaboration logs a message, are elaborated each time. -/
def elabHintCached (consts : HintConsts) (stx : Lean.Term) : TacticM Expr := do
  unless stx.raw.isIdent do return ← elabHint stx
  let n := stx.raw.getId
  if (← resolveLocalName n).isSome then return ← elabHint stx
  let key := (n, stx.raw.getPos?.map (·.byteIdx))
  if let some (c, k) := (← consts.get)[key]? then
    -- a constant realised on demand may have gone with a state restored
    unless (← getEnv).contains c do return ← elabHint stx
    let f ← mkConstFresh c
    -- anonymous mvars, as the elaborator makes them
    let mut ty ← inferType f
    let mut args := #[]
    for _ in [:k] do
      let .forallE _ d b _ := ty | return ← elabHint stx
      let a ← mkFreshExprMVar d
      args := args.push a
      ty := b.instantiate1 a
    return mkAppN f args
  let before ← messageCount
  let e ← elabHint stx
  if (← messageCount) != before then return e
  let .const c us := e.getAppFn | return e
  let args := e.getAppArgs
  -- the implicit arguments, left open
  let open_ ← args.allM fun a => do
    let .mvar m := a | return false
    return !(← m.isAssigned) && (← m.getKind).isNatural
  unless open_ do return e
  let implicit ← forallBoundedTelescope (← inferType (mkConst c us)) args.size fun xs _ => do
    unless xs.size == args.size do return false
    xs.allM fun x => return (← x.fvarId!.getBinderInfo) == .implicit
  if implicit then
    consts.modify (·.insert key (c, args.size))
  return e

/-- The errors logged since there were `n` messages. -/
def errorsSince (n : Nat) : CoreM (Array Message) := do
  if (← messageCount) == n then return #[]
  let msgs := (← Core.getMessageLog).reportedPlusUnreported.toArray
  return (msgs.extract n msgs.size).filter (·.severity == .error)

/-- Elaborate the term hints once. An error in one is logged at the hint and the
step aborted, instead of the hint failing at every position: the step's report
would hold the hint's `sorry`, and an error holding `sorry` is not shown. -/
def checkTermHints (g : MVarId) (hints : Array Hint) (consts : HintConsts) :
    TacticM Unit := g.withContext do
  for h in hints do
    let stx ← match h with
      | .term stx | .normalized stx => pure stx
      | _ => continue
    let s ← Tactic.saveState
    let n ← messageCount
    let ex? ← Tactic.tryCatch (do discard (elabHintCached consts stx); pure none)
      (pure ∘ some)
    let errs ← errorsSince n
    s.restore
    if ex?.isNone && errs.isEmpty then continue
    -- logged again: the state restored dropped them
    errs.forM logMessage
    if let some ex := ex? then withRef stx (logException ex)
    throwAbortTactic

/-- The tactic hints that logged errors, by position, with the errors: kept across
restored states. -/
abbrev HintErrors := IO.Ref (Array (Option Nat × Array Message))

/-- Functions the rules build from their terms; applied to an unknown term they hold
a substitution of it. -/
def weakeningDefs : Array Name := #[``Term.selMap, ``Term.selFst]

/-- Does a term hold a substitution of an unknown term? Such a side is not a pattern. -/
def stuck (e : Expr) : Bool :=
  (e.find? fun x => x.hasMVar &&
    x.getAppFn.constName?.any fun c => substOps.contains c || weakeningDefs.contains c).isSome

/-- Why a hint did not close a goal. -/
inductive Outcome where
  | ok
  | noMatch
  | gives (e : Expr)
  | side (msg : MessageData)

/-- A difference that could not be justified, for the report. -/
structure Failure where
  names : List String
  s : Expr
  t : Expr
  stored : Bool
  notes : Array MessageData

structure EngineCtx where
  hints : Array Hint
  /-- the names of the context's variables, variable 0 first -/
  names : List String
  /-- the combinators unfolded lazily on the path here, on the left (`true`) or right -/
  unfolded : List (Bool × Name) := []
  /-- the constants that identifier hints stand for -/
  hintConsts : HintConsts
  /-- the tactic hints that logged errors -/
  hintErrors : Option HintErrors := none
  /-- justify a difference by normalising both sides (`applyNormalized`) -/
  normalise : Bool := false
  /-- when normalising, reduce both sides to whnf first -/
  whnfFirst : Bool := true

abbrev EngineM := ReaderT EngineCtx (StateRefT (Array Failure) TacticM)

/-- The binder names of a type `∀ x₁ … xₙ, B`. -/
partial def binderNames (e : Expr) (acc : Array Name := #[]) : Array Name :=
  match e with
  | .forallE n _ b _ => binderNames b (acc.push n)
  | _ => acc

/-- The rule `c` applied to its arguments `named` (by name) and to `proof` for its
judgement premise; the other premises are returned as side goals. -/
def ruleInstance (c : Name) (named : List (Name × Expr)) (proof : Expr) :
    MetaM (Expr × Array MVarId) := do
  let e ← mkConstFresh c
  let ty ← inferType e
  let (args, _, _) ← forallMetaTelescopeReducing ty
  let names := binderNames ty
  for (n, v) in named do
    let some k := names.findIdx? (· == n) | throwError "{c} has no argument {n}"
    args[k]!.mvarId!.assign v
  let mut side := #[]
  for a in args do
    let m := a.mvarId!
    if ← m.isAssigned then continue
    if (parseJdg? (← instantiateMVars (← m.getType))).isSome then m.assign proof
    else side := side.push m
  return (mkAppN e args, side)

/-- `ruleInstance`, its side goals solved. -/
def ruleInstanceSolved (c : Name) (named : List (Name × Expr)) (proof : Expr)
    (names : List String) : TacticM Expr := do
  let (p, side) ← ruleInstance c named proof
  solveSide side.toList names
  return p

/-- A proof `p` of a judgement whose sides evaluate to those of `eg`, as a proof of `eg`:
cast (`Cast.lean`), else `p` itself if its type is `eg`. -/
def castOrCheck (eg : EqGoal) (p : Expr) : MetaM (Option Expr) := do
  if let some hy := parseRel? eg.stored (← whnfR (← instantiateMVars (← inferType p))) then
    if let some p' ← castSides? eg.stored eg.Δ eg.Γ eg.A hy.s hy.t eg.s eg.t p then
      return some p'
  return if ← isDefEq (← inferType p) eg.toExpr then some p else none

/-- Apply a term hint to the goal `g`, forwards (`fwd`) or backwards. -/
def applyTermHint (g : MVarId) (stx : Lean.Term) (fwd stored : Bool)
    (consts : HintConsts) (names : List String) : TacticM Outcome := g.withContext do
  let some eg := parseRel? stored (← instantiateMVars (← g.getType)) | return .noMatch
  let e ← elabHintCached consts stx
  let (mvars, _, concl) ← forallMetaTelescopeReducing (← inferType e)
  let concl ← whnfR (← instantiateMVars concl)
  -- a hint stated for either mode is used in the goal's
  if concl.isAppOfArity ``Equality.EqJ 6 && concl.getAppArgs[1]!.isMVar then
    discard <| isDefEq concl.getAppArgs[1]! (modeE stored)
  let some hg := parseRel? stored (← instantiateMVars concl) | return .noMatch
  let mut proof := mkAppN e mvars
  unless ← isDefEq hg.Δ eg.Δ do return .noMatch
  unless ← isDefEq hg.A eg.A do return .noMatch
  let mut sideGoals : Array MVarId := mvars.map (·.mvarId!)
  let (x₁, x₂) := if fwd then (eg.s, eg.t) else (eg.t, eg.s)
  let Γ' ← instantiateMVars hg.Γ
  match ← (if Γ'.isMVar then pure none else listLit? Γ') with
  | some Γ₀ =>
      let l ← evalT hg.s
      let r ← evalT hg.t
      let some σ ← matchInst Γ₀.length l x₁ r x₂ | return .noMatch
      let σ ← σ.mapM fun u => do evalT (← instantiateMVars u)
      -- a term that may not replace its variable is bound by a `let` instead
      let letted ← if ← substAllowed Γ₀ σ.toList l r then pure none
        else letInstance? Γ₀ σ.toList l r
      let rσ ← match letted with
        | some (j, σ₁) => pure (appT (lamT (← substsE σ₁ r)) σ[j]!)
        | none => substsE σ.toList r
      unless ← isDefEq rσ x₂ do return .gives rσ
      let named := [(`Δ, eg.Δ), (`m, modeE stored), (`Γ, eg.Γ), (`Γ₀, Γ'),
        (`A, eg.A), (`s, hg.s), (`t, hg.t)]
      let (p, side) ← match letted with
        | none => do
            let σE ← mkListLit (mkConst ``_root_.Term) σ.toList
            ruleInstance ``Equality.EqJ.instantiate ((`σ, σE) :: named) proof
        | some (j, σ₁) => do
            let σE ← mkListLit (mkConst ``_root_.Term) σ₁
            ruleInstance ``Equality.EqJ.instantiate_let
              ([(`σ, σE), (`T, Γ₀[j]!), (`u, σ[j]!)] ++ named) proof
      proof := p
      sideGoals := sideGoals ++ side
  | none =>
      unless ← isDefEq Γ' eg.Γ do return .noMatch
      -- the side that is a pattern first, the other after evaluation
      let (p₁, y₁, p₂, y₂) :=
        if stuck hg.s && !stuck hg.t then (hg.t, x₂, hg.s, x₁) else (hg.s, x₁, hg.t, x₂)
      unless ← isDefEq p₁ y₁ do return .noMatch
      let p₂' ← evalT (← instantiateMVars p₂)
      unless ← isDefEq p₂' y₂ do return .gives p₂'
  let side ← sideGoals.filterM fun m => do
    if ← m.isAssigned then return false
    return (← isProp (← m.getType))
  try solveSide side.toList names
  catch ex => return .side ex.toMessageData
  proof ← instantiateMVars proof
  if proof.hasExprMVar then return .side "a parameter of the hint is not determined"
  -- sides holding substitutions that evaluate to the goal's are cast (`Cast.lean`)
  let some p ← castOrCheck { eg with s := x₁, t := x₂ } proof | return .gives x₂
  g.assign <| if fwd then p else
    mkAppN (mkConst ``Equality.EqJ.sym) #[eg.Δ, modeE stored, eg.Γ, x₁, x₂, eg.A, p]
  return .ok

/-- Chain the proofs of consecutive steps by `trans`. -/
def transChain (ps : Array Expr) : MetaM Expr := do
  let mut p := ps.back!
  for q in ps.pop.reverse do
    p ← mkAppM ``Equality.EqJ.trans #[q, p]
  return p

/-- The report of the differences that could not be justified. -/
def report (fs : Array Failure) : MetaM MessageData := do
  let mut msg : MessageData := m!""
  for f in fs do
    let s ← ppTerm f.names f.s
    let t ← ppTerm f.names f.t
    let rel := if f.stored then "≗ (owned)" else "="
    let mut m := m!"cannot justify{indentD s}\n{rel}{indentD t}"
    if f.notes.isEmpty then m := m ++ m!"\nno hint applies there"
    for n in f.notes do m := m ++ m!"\n• {n}"
    msg := msg ++ m ++ m!"\n"
  return msg

/-- Fail with the report of `fs`, or with `ex` if there is nothing to report. -/
def failWith {α} (ex : Exception) (fs : Array Failure) : MetaM α := do
  if fs.isEmpty then throw ex
  throwError (← report fs)

end EqCalc
