import Rizzo.Equality.Calc.Seam

/-!
Calculations in the equational theory.

    eq_calc f g xs ⊢ with S := map {B} g xs
        map {C} f S
      = { unfold map }
        f (head S) ::{C} (delay (map {C} f) ⧁ tail S)
      = …

proves `Γ ⊢[Δ] s = t ⦂ A` or `s ≗ t ⦂ A`, mixing `= { … }` with `≗ { … }` steps (`≗` in an
equation only at an `Ⓔ`-free `A`). A failing step is reported at its braces and admitted, so
the rest is still checked. Under `fix_unique ih`, one step `{ ih }` is the seam of uniqueness
of fixed points. Statements use named contexts `[x : T, …] ⊢[Δ] …`, the names kept as
metadata (`withNames`); the notations are scoped to `RizzoNotation`.
-/

open Lean Meta Elab Tactic

namespace RizzoNotation

/-- A variable of a named context and its type. -/
syntax rzBinder := ident " : " term:61

/-- `[x : T, …] ⊢[Δ] s = t ⦂ A`: `Γ ⊢[Δ] s = t ⦂ A` with `Γ = [T, …]`, variables named. -/
scoped syntax:50 (name := rzEqual)
  "[" rzBinder,+ "]" " ⊢[" term "] " rzt " = " rzt " ⦂ " term:60 : term

/-- `[x : T, …] ⊢[Δ] s ≗ t ⦂ A`, with a named context. -/
scoped syntax:50 (name := rzOwned)
  "[" rzBinder,+ "]" " ⊢[" term "] " rzt " ≗ " rzt " ⦂ " term:60 : term

/-- `[x : T, …] ⊢[Δ] t ⦂ A`, with a named context. -/
scoped syntax:50 (name := rzHasType) "[" rzBinder,+ "]" " ⊢[" term "] " rzt " ⦂ " term:60 : term

end RizzoNotation

namespace EqCalc

open RizzoNotation

/-- The hints of a step. -/
syntax eqCalcHints := "{" eqHint,* "}"
/-- A step: `= { hints }` and the next term. -/
syntax eqCalcStep := ppDedent(ppLine) "= " eqCalcHints ppIndent(ppLine withPosition(rzt))
/-- An owned-equality step: `≗ { hints }` and the next term. -/
syntax ownCalcStep := ppDedent(ppLine) "≗ " eqCalcHints ppIndent(ppLine withPosition(rzt))
/-- An abbreviation `S := e`. -/
syntax eqCalcAbbrev := ident " := " withPosition(rzt)

/-- `eq_calc x₀ x₁ … ⊢ [with S := e, …]  t₀  = { h, … }  t₁  …`: a chain of steps,
each proved by the step engine; `x₀` names variable `0`. -/
syntax (name := eqCalc) "eq_calc" (ppSpace ident)* " ⊢" (" with " eqCalcAbbrev,+)?
  ppIndent(ppLine withPosition(rzt)) (eqCalcStep <|> ownCalcStep)* : tactic

/-! ### Type arguments left out

Holes `{_}` are inserted for a registered combinator's type arguments, and
solved by the checker. -/

/-- The names bound in a term of the notation (its `binderIdent`s): never combinators. -/
partial def boundNames (s : Syntax) (acc : NameSet := {}) : NameSet :=
  match s with
  | .node _ ``Lean.binderIdent #[.ident _ _ n _] => acc.insert n
  | .node _ _ args => args.foldl (fun acc a => boundNames a acc) acc
  | _ => acc

/-- The number of parameters of the registered combinator an unbound identifier names. -/
def atomParams? (skip : NameSet) (x : Syntax) : TermElabM (Option Nat) := do
  unless x.isIdent do return none
  if skip.contains x.getId then return none
  let cs ← try resolveGlobalName x.getId catch _ => pure []
  for (c, fields) in cs do
    if fields.isEmpty && isAtom (← getEnv) c then
      let info ← getConstVal c
      return some (← forallTelescopeReducing info.type fun xs _ => pure xs.size)
  return none

def isIdentRzt (s : Syntax) : Bool :=
  match s with
  | `(rzt| $_:ident) => true
  | _ => false

/-- Insert holes: a combinator `c` with `k` parameters becomes `(c {_} … {_})`,
unless written `c {A} …`. -/
partial def insertHoles (skip : NameSet) (s : Syntax) : TermElabM Syntax := do
  match s with
  | `(rzt| $_ $_) =>
      let kind := s.getKind
      let (hd, args) := flatten ⟨s⟩ #[]
      let hd' ← if args.any isBraceArg && isIdentRzt hd then pure hd.raw else insertHoles skip hd
      let args' ← args.mapM (insertHoles skip ·)
      return args'.foldl (fun f a => Syntax.node SourceInfo.none kind #[f, a]) hd'
  | `(rzt| $x:ident) =>
      match ← atomParams? skip x with
      | some k =>
          let mut h : TSyntax `rzt ← `(rzt| $x:ident)
          for _ in [:k] do h ← `(rzt| $h {_})
          return (← `(rzt| ($h)))
      | none => return s
  | _ =>
      match s with
      | .node info k args => return .node info k (← args.mapM (insertHoles skip))
      | _ => return s

/-- Elaborate a term of the notation in a named context, with holes for omitted type arguments. -/
def elabRzt (ctx : List Name) (stx : TSyntax `rzt) : TermElabM Expr := do
  let skip := ctx.foldl (fun acc n => acc.insert n) (boundNames stx)
  let stx : TSyntax `rzt := ⟨← insertHoles skip stx⟩
  let t ← liftMacroM (expandRzt ctx stx)
  let e ← Term.elabTermEnsuringType t (mkConst ``_root_.Term)
  Term.synthesizeSyntheticMVarsNoPostponing
  instantiateMVars e

/-- Solve the holes of a term by `quickTy`, falling back to the checker. -/
def solveHoles (Δ Γ e : Expr) (T? : Option Expr) (names : List String := []) :
    TermElabM Expr := do
  let e ← instantiateMVars e
  unless e.hasExprMVar do return e
  let H ← emptyHeap
  let T ← match T? with
    | some T => pure T
    | none => mkFreshExprMVar (mkConst ``Typ)
  let s ← saveState
  try
    unifyTy (← quickTy Δ Γ e) T
    let e ← instantiateMVars e
    unless e.hasExprMVar do return e
    s.restore
  catch _ => s.restore
  let p ← mkFreshExprMVar ({ H, Δ, Γ, t := e, T : TyGoal }.toExpr)
  let _ ← Tactic.run p.mvarId! do
    let _ ← runCheck p.mvarId! (closed := false) names
  let e ← instantiateMVars e
  if e.hasExprMVar then
    throwError "the type arguments left out in{indentD (← ppTerm names e)}\ncannot be determined"
  return e

/-! ### Statements with a named context -/

/-- The names and the context of a named context. -/
def elabBinders (bs : Array Syntax) : TermElabM (List Name × Expr) := do
  let names := bs.toList.map (·[0].getId)
  let tys ← bs.mapM fun b => Term.elabTermEnsuringType b[2] (mkConst ``Typ)
  return (names, ← mkListLit (mkConst ``Typ) tys.toList)

/-- A statement `[x : T, …] ⊢[Δ] …` taken apart by position: names, `Δ`, `Γ`, the
terms at positions `ts` (holes solved), and the type at position `A`. -/
def elabStatement (stx : Syntax) (ts : Array Nat) (A : Nat) :
    TermElabM (List Name × Expr × Expr × Array Expr × Expr) := do
  let (names, Γ) ← elabBinders stx[1].getSepArgs
  let Δ ← Term.elabTermEnsuringType stx[4] (mkConst ``ChanCtx)
  let A ← Term.elabTermEnsuringType stx[A] (mkConst ``Typ)
  let ns := names.map toString
  let ts ← ts.mapM fun k => do solveHoles Δ Γ (← elabRzt names ⟨stx[k]⟩) A ns
  return (names, Δ, Γ, ts, A)

-- `[` binders `]` `⊢[` Δ `]` s `=` t `⦂` A
@[term_elab RizzoNotation.rzEqual] def elabRzEqual : Term.TermElab := fun stx _ => do
  let (names, Δ, Γ, ts, A) ← elabStatement stx #[6, 8] 10
  return withNames names { Δ, Γ, s := ts[0]!, t := ts[1]!, A : EqGoal }.toExpr

-- `[` binders `]` `⊢[` Δ `]` s `≗` t `⦂` A
@[term_elab RizzoNotation.rzOwned] def elabRzOwned : Term.TermElab := fun stx _ => do
  let (names, Δ, Γ, ts, A) ← elabStatement stx #[6, 8] 10
  return withNames names { Δ, stored := true, Γ, s := ts[0]!, t := ts[1]!, A : EqGoal }.toExpr

-- `[` binders `]` `⊢[` Δ `]` t `⦂` A
@[term_elab RizzoNotation.rzHasType] def elabRzHasType : Term.TermElab := fun stx _ => do
  let (names, Δ, Γ, ts, A) ← elabStatement stx #[6] 8
  return withNames names { H := ← emptyHeap, Δ, Γ, t := ts[0]!, T := A : TyGoal }.toExpr

/-- Replace the variables `n, n + 1, …` (the abbreviations) by their definitions. -/
partial def substAbbrevs (n : Nat) (defs : Array Expr) (e : Expr) (depth : Nat := 0) :
    MetaM Expr := do
  match termCtor? e with
  | some (``Term.var, #[x]) =>
      match ← natVal? x with
      | some k =>
          if k ≥ depth + n && k - depth - n < defs.size then shiftNE depth defs[k - depth - n]!
          else return e
      | none => return e
  | some (c, args) => mapCtorArgsM (fun b a => substAbbrevs n defs a (depth + b)) c args
  | none => return e

/-- The number of variables a context lists, and whether it lists all of them (else
it ends in an unknown context, as `[A, B] ++ Γ`). -/
partial def ctxPrefix (Γ : Expr) : MetaM (Nat × Bool) := do
  let Γ ← whnfR (← instantiateMVars Γ)
  if let some Γs ← listLit? Γ then return (Γs.length, true)
  if Γ.isAppOfArity ``List.cons 3 then
    let (n, whole) ← ctxPrefix Γ.appArg!
    return (n + 1, whole)
  if Γ.isAppOfArity ``HAppend.hAppend 6 || Γ.isAppOfArity ``List.append 3 then
    let args := Γ.getAppArgs
    let (n₁, whole₁) ← ctxPrefix args[args.size - 2]!
    if !whole₁ then return (n₁, false)
    let (n₂, whole₂) ← ctxPrefix args[args.size - 1]!
    return (n₁ + n₂, whole₂)
  return (0, false)

/-- `fix_unique ih` on `Γ ⊢[Δ] L = R ⦂ A`: uniqueness of guarded fixed points, `{ ih }` the
seam of the `eq_calc` that follows. `with Φ := λ m . t` names the functional, `m` the `delay`
of a side, so that the terms at the seam are `t[delay L/m]` and `t[delay R/m]`. On an owned
law at `Ⓔ (Sig A)`, `(head := v)` names the head `v ⦂ A` of the signals storing its sides. -/
syntax (name := fixUnique) "fix_unique " ident
  ((" with " ident " := " withPosition(rzt)) <|> (" (" &"head" " := " withPosition(rzt) ")"))? :
  tactic

@[tactic fixUnique] def elabFixUnique : Tactic := fun stx => do
  let ih := stx[1].getId
  -- `with Φ := t` (four parts) or `(head := v)` (five), if given
  let opt := stx[2][0]
  let g ← getMainGoal
  g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let some eg := parseJdg? (← whnfR ty.consumeMData)
    | throwError "fix_unique: the goal is not an equation{indentExpr ty}"
  let names := (namesOf ty).map Name.mkSimple
  let elabIn (s : Syntax) (T : Expr) : TacticM Expr := do
    let e ← evalT (← elabRzt names ⟨s⟩)
    withRef s <| solveHoles eg.Δ eg.Γ e (some T) (names.map toString)
  let kind ← match opt.getNumArgs with
    | 4 => do
        if eg.stored then throwError "fix_unique: uniqueness of fixed points is a rule of `=` only"
        let fnTy := mkApp2 (mkConst ``Typ.arr) (mkApp (mkConst ``Typ.delayA) eg.A) eg.A
        let some #[body] := ctorArgs? ``Term.lam (← elabIn opt[3] fnTy)
          | throwErrorAt opt[3] "fix_unique: the functional is not a `λ`, whose variable would be the hole"
        pure (mkApp2 (mkConst ``SeamKind.functional) body (mkStrLit opt[1].getId.toString))
    | 5 => do
        let some A ← if eg.stored then sigOfEvent? eg.A else pure none
          | throwError "fix_unique: `head :=` is for an owned law at `Ⓔ (Sig A)`"
        pure (mkApp (mkConst ``SeamKind.owned) (← elabIn opt[3] A))
    | _ =>
        if !eg.stored then pure (mkConst ``SeamKind.plain) else do
          let some A ← sigOfEvent? eg.A
            | throwError "fix_unique: uniqueness of fixed points is a rule of `=` only, and of `≗` at `Ⓔ (Sig A)`"
          pure (mkApp (mkConst ``SeamKind.owned) (← defaultHead ih eg.Γ A))
  introSeam g ih eg kind

/-- The calculation. The syntax is taken apart by position: a quotation would read
the steps as arguments of the first term. -/
@[tactic eqCalc] def elabEqCalc : Tactic := fun stx => withCheckCache do
  let xs : Array Name := stx[1].getArgs.map (·.getId)
  let abbrevs : Array Syntax := if stx[3].getNumArgs > 0 then stx[3][1].getSepArgs else #[]
  let first : TSyntax `rzt := ⟨stx[4]⟩
  let steps : Array Syntax := stx[5].getArgs
  let g ← getMainGoal
  g.withContext do
  let some eg := parseJdg? (← whnfR (← instantiateMVars (← g.getType)).consumeMData)
    | throwError "eq_calc: the goal is not an equation{indentExpr (← g.getType)}"
  let (n, whole) ← ctxPrefix eg.Γ
  let names := xs.toList
  unless if whole then names.length == n else names.length ≤ n do
    throwError "eq_calc: {names.length} names for a context of {n} variables"
  -- abbreviations are variables beyond the context, substituted after elaboration
  let mut abbrevNames : List Name := []
  let mut defs : Array Expr := #[]
  for a in abbrevs do
    let d ← elabRzt (names ++ abbrevNames) ⟨a[2]⟩
    let d ← substAbbrevs names.length defs (← evalT d)
    let d ← withRef a[2] <| solveHoles eg.Δ eg.Γ d none
    defs := defs.push d
    abbrevNames := abbrevNames ++ [a[0].getId]
  let ctx := names ++ abbrevNames
  let elabLine (s : TSyntax `rzt) : TacticM Expr := do
    let e ← substAbbrevs names.length defs (← evalT (← elabRzt ctx s))
    withRef s <| solveHoles eg.Δ eg.Γ e eg.A
  let mut lines := #[← elabLine first]
  let mut hintss : Array (Syntax × Array Hint × Bool) := #[]
  -- `eg.A.DelayEFree`, once a `≗` step occurs in a calculation of an equation
  let mut wfree : Option Expr := none
  for st in steps do
    let hs := st[1]
    let stored := st.getKind == ``ownCalcStep
    if stored && !eg.stored && wfree.isNone then
      let some h ← decideProof? (mkApp (mkConst ``Typ.DelayEFree) eg.A)
        | throwErrorAt st[0] m!"eq_calc: a `≗` step in a calculation of an equation at a type in which `Ⓔ` occurs{indentExpr eg.A}"
      wfree := some h
    let mut hints := #[]
    for h in hs[1].getSepArgs do
      hints := hints ++ (← expandHint ⟨h⟩)
    hintss := hintss.push (hs, hints, stored)
    lines := lines.push (← elabLine ⟨st[2]⟩)
  let ns := names.map toString
  let lhs ← evalT eg.s
  let rhs ← evalT eg.t
  unless ← isDefEq lines[0]! lhs do
    throwErrorAt first m!"eq_calc: the first term{indentD (← ppTerm ns lines[0]!)}\nis not the left-hand side of the goal{indentD (← ppTerm ns lhs)}"
  unless ← isDefEq lines.back! rhs do
    let last : Syntax := match steps.back? with
      | some st => st[2]
      | none => first
    throwErrorAt last m!"eq_calc: the last term{indentD (← ppTerm ns lines.back!)}\nis not the right-hand side of the goal{indentD (← ppTerm ns rhs)}"
  -- the seam: the one step whose hint is the hypothesis of `fix_unique`
  let mut seam : Option (Nat × Syntax × Expr) := none
  let mut seamOk := true
  let mut seamSteps : Array Nat := #[]
  for k in [:hintss.size] do
    let (hs, hints, stored) := hintss[k]!
    let some ty ← hints.findSomeM? seamHyp? | continue
    seamSteps := seamSteps.push k
    if seam.isSome then
      logErrorAt hs "eq_calc: two seams: the hypothesis of `fix_unique` is used in one step"
      seamOk := false
      continue
    seam := some (k, hs, ty)
    let a := ty.getAppArgs
    let owned := a[5]!.isAppOfArity ``SeamKind.owned 1
    let msg? : Option MessageData ←
      if hints.size != 1 then pure (some "the hypothesis of `fix_unique` is the step's only hint")
      else if stored || (eg.stored && !owned) then pure (some "the hypothesis of `fix_unique` is used in an `=` step of an equation")
      else if eg.stored != owned || !(← isDefEq a[0]! eg.Δ <&&> isDefEq a[1]! eg.Γ <&&>
          isDefEq a[2]! eg.s <&&> isDefEq a[3]! eg.t <&&> isDefEq a[4]! eg.A) then
        pure (some "the hypothesis of `fix_unique` is about another equation")
      else pure none
    if let some msg := msg? then
      logErrorAt hs m!"eq_calc: {msg}"
      seamOk := false
  if seam.isNone then
    if let some d ← seamHypFor? eg then
      logError m!"eq_calc: no seam under a `fix_unique` hypothesis: no step uses {d.userName}"
  let mut proofs := #[]
  let consts ← IO.mkRef {}
  let reflAt (x : Expr) : TacticM Expr := do
    let p ← mkFreshExprSyntheticOpaqueMVar { eg with s := x, t := x }.toExpr
    runStep p.mvarId! #[] ns (some consts)
    return p
  if hintss.isEmpty then proofs := proofs.push (← reflAt lines[0]!)
  for k in [:hintss.size] do
    let (hs, hints, stored) := hintss[k]!
    if seamSteps.contains k then continue
    let (s, t) := (lines[k]!, lines[k + 1]!)
    -- a step of the other mode is lifted: `=` in `≗` by `own_eq`, `≗` in `=` by `eq_of_own`
    let p ← mkFreshExprSyntheticOpaqueMVar { eg with stored, s, t }.toExpr
    -- an abort: the errors in the step's hints are logged at the hints, and `try`
    -- would restore the state without them
    let st ← saveState
    Tactic.tryCatch (runStep p.mvarId! hints ns (some consts) (storedOnly := true)) fun ex => do
      unless isAbortTacticException ex do
        st.restore
        logErrorAt hs ex.toMessageData
      admitGoal p.mvarId!
    proofs := proofs.push <| ← match eg.stored, stored, wfree with
      | true, false, _ => mkAppM ``Equality.EqJ.own_eq #[p]
      | false, true, some h => mkAppM ``Equality.EqJ.eq_of_own #[h, p]
      | _, _, _ => pure p
  let proof ← match seam with
    | none => transChain proofs
    | some (k, hs, ty) => do
        let chain (ps : Array Expr) (x : Expr) := do
          if ps.isEmpty then reflAt x else transChain ps
        let proved ← if seamOk then
            try
              let P₁ ← chain (proofs.extract 0 k) lines[0]!
              let P₂ ← chain (proofs.extract k proofs.size) lines[k + 1]!
              withRef hs <| some <$> match ty.appArg!.getAppFnArgs with
                | (``SeamKind.functional, #[Φ, fn]) =>
                    let fn := match fn with
                      | .lit (.strVal fn) => fn
                      | _ => "the functional"
                    proveSeamWith eg.Δ eg.Γ lhs rhs eg.A lines[k]! lines[k + 1]! P₁ P₂ Φ fn ns
                | (``SeamKind.owned, #[v]) =>
                    proveSeamOwn eg.Δ eg.Γ lhs rhs eg.A lines[k]! lines[k + 1]! P₁ P₂ v ns
                | _ => proveSeam eg.Δ eg.Γ lhs rhs eg.A lines[k]! lines[k + 1]! P₁ P₂ ns
            catch ex =>
              logErrorAt hs ex.toMessageData
              pure none
          else pure none
        match proved with
        | some p => pure p
        | none => do
            let p ← mkFreshExprSyntheticOpaqueMVar eg.toExpr
            admitGoal p.mvarId!
            pure p
  unless ← isDefEq (← inferType proof) (← g.getType) do
    throwError "eq_calc: the chain does not prove the goal"
  g.assign proof
  replaceMainGoal []

end EqCalc
