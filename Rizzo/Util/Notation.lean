import Rizzo.Util.Data
import Rizzo.Util.Check

/-!
A surface syntax for `Term`s with named variables (`[rz| …]`, `termdef`,
`termabbrev`) and for machine values (`[rzv| …]`, `valdef`), following the
paper's notation. All of it is macros: it builds the very `Term`s the
constructors written out do.
-/

open Lean

namespace RizzoNotation

-- `behavior := both`: leading keywords (`fix`, `case`, …) stay usable as identifiers
declare_syntax_cat rzt (behavior := both)

-- atoms
scoped syntax:max ident : rzt
scoped syntax:max num : rzt          -- a numeric literal (e.g. a `loc`/`chan` index)
scoped syntax:max "(" rzt ")" : rzt
scoped syntax:max "~" term:max : rzt

-- `{e}` marks a meta (Lean) argument in a spine: `scan {B} f b` is `(scan B) ⬝ f ⬝ b`
scoped syntax:max "{" term "}" : rzt

-- tuple `(e₁, e₂, …, eₙ)` ↦ right-nested `Term.pair`
scoped syntax:max "(" rzt ", " rzt,+ ")" : rzt

-- application by juxtaposition; `colGt` keeps the next line of a tactic block
-- (parsed under `withPosition`) from being taken as an argument
scoped syntax:100 rzt:100 colGt rzt:101 : rzt

-- composition `f ∘ g` ↦ `λ y . f (g y)`, with a fresh `y`
scoped syntax:90 rzt:91 " ∘ " rzt:90 : rzt

-- the three explicit object-level applications
scoped syntax:65 rzt:65 " ⬝ " rzt:66 : rzt
scoped syntax:60 rzt:60 " ⊛ " rzt:61 : rzt
scoped syntax:60 rzt:60 " ⧁ " rzt:61 : rzt

-- `a ▹ b` ↦ `fmapE ⬝ a ⬝ b`
scoped syntax:50 rzt:50 " ▹ " rzt:51 : rzt

-- `v @ d` ↦ `atOp ⬝ v ⬝ d`; both arguments at 51, so mixing with `▹` needs parentheses
scoped syntax:50 rzt:51 " @ " rzt:51 : rzt

-- `s >>= f` ↦ `case s of just y . f y | nothing . nothing` (bind of `Maybe`)
scoped syntax:55 rzt:55 " >>= " rzt:56 : rzt

-- `a && b` ↦ `if a then b else false`
scoped syntax:35 rzt:36 " && " rzt:35 : rzt

-- signal cons `hd ::{A} tl` ↦ `Term.sig A hd tl`
scoped syntax:55 rzt:56 " :: " "{" term "} " rzt:55 : rzt
-- `hd :: tl` ↦ `Term.sig _ hd tl`, the type left to unification
scoped syntax:55 rzt:56 " :: " notFollowedBy("{") rzt:55 : rzt

-- binder patterns: a name, `(p :: q)` (by `head`/`tail`) or `(p₁, …, pₙ)` (by `pr1`/`pr2`)
declare_syntax_cat rzpat
scoped syntax Lean.binderIdent : rzpat
scoped syntax "(" rzpat " :: " rzpat ")" : rzpat
scoped syntax "(" rzpat ", " rzpat,+ ")" : rzpat

scoped syntax:10 "λ" rzpat+ " . " rzt:10 : rzt
scoped syntax:10 "fix" Lean.binderIdent " . " rzt:10 : rzt
scoped syntax:10 "let " rzpat " = " rzt " in " rzt:10 : rzt

-- `case … of in1 x . … | in2 y . …`; the labels are identifiers, not keywords, so
-- `in1`/`in2` stay usable elsewhere (the macro validates them)
scoped syntax:10 "case " rzt " of " ident rzpat " . " rzt
  " | " ident rzpat " . " rzt:10 : rzt

-- `case s of left x . … | right y . … | both u v . …` on a `select` result
-- `(A₁ + A₂) + (A₁ × A₂)`. Pattern leaves stand for the projections themselves
-- (`head (pr1 w)`, …), not `let`s, so the `Term` is the rules' `case` with `in1`/`in2`.
scoped syntax:10 "case " rzt " of " &"left " rzpat " . " rzt
  " | " &"right " rzpat " . " rzt
  " | " &"both " rzpat ppSpace rzpat " . " rzt:10 : rzt

-- `case s of just a . … | nothing . …` on a `Maybe A = A + 1`;
-- leaves stand for projections, as for `select` results
scoped syntax:10 "case " rzt " of " &"just " rzpat " . " rzt " | " &"nothing" " . " rzt:10 : rzt

-- `if c then t else e` ↦ `case c of in1 _ . t | in2 _ . e`
scoped syntax:10 "if " rzt " then " rzt " else " rzt:10 : rzt

-- `recur {F} {T} (p . s) arg`: the step binds the unfolded value `p` (no `λ`);
-- `F` is the functor of `μ F`, `T` the result type
scoped syntax:10 "recur " "{" term "} " "{" term "} " "(" rzpat " . " rzt ")" rzt:max
  : rzt

-- a closed term, or one in a named context `x₀ x₁ … ⊢ e` (`x₀` is variable `0`)
scoped syntax:max "[rz|" rzt "]" : term
scoped syntax:max "[rz|" ident* " ⊢ " rzt "]" : term

/-- The name of a binder (`_` ↦ the anonymous name). -/
private def bname (b : TSyntax ``Lean.binderIdent) : Name :=
  match b with
  | `(binderIdent| $x:ident) => x.getId
  | _ => .anonymous

/-- Right-nested `Term.pair` of a tuple's elements. -/
private partial def mkTuple : List (TSyntax `term) → MacroM (TSyntax `term)
  | [x] => return x
  | x :: rest => do `(Term.pair $x $(← mkTuple rest))
  | [] => Macro.throwUnsupported

mutual
/-- The leaves of a pattern, each with its projection path from the root. -/
private partial def patLeaves : TSyntax `rzpat → List (Name × List Name)
  | `(rzpat| $x:binderIdent) => [(bname x, [])]
  | `(rzpat| ($p :: $q)) =>
      (patLeaves p).map (fun (n, ts) => (n, `head :: ts)) ++
      (patLeaves q).map (fun (n, ts) => (n, `tail :: ts))
  | `(rzpat| ($p, $qs,*)) => pairLeaves (p :: qs.getElems.toList)
  | _ => []
private partial def pairLeaves : List (TSyntax `rzpat) → List (Name × List Name)
  | [p] => patLeaves p
  | p :: rest =>
      (patLeaves p).map (fun (n, ts) => (n, `pr1 :: ts)) ++
      (pairLeaves rest).map (fun (n, ts) => (n, `pr2 :: ts))
  | [] => []
end

private def applyProj (tag : Name) (t : TSyntax `term) : MacroM (TSyntax `term) :=
  match tag with
  | `head => `(Term.head $t)
  | `tail => `(Term.tail $t)
  | `pr1  => `(Term.pr1 $t)
  | `pr2  => `(Term.pr2 $t)
  | _     => pure t

/-- The `let`s binding a pattern's `leaves` off the value at index `baseIdx`,
then `kont` in the extended context. -/
private partial def emitLeafLets (leaves : List (Name × List Name)) (baseIdx : Nat)
    (ctx : List Name) (kont : List Name → MacroM (TSyntax `term)) : MacroM (TSyntax `term) := do
  match leaves with
  | [] => kont ctx
  | (name, tags) :: rest =>
      let proj ← tags.foldlM (fun t tag => applyProj tag t) (← `(Term.var $(Lean.quote baseIdx)))
      `(Term.letIn $proj $(← emitLeafLets rest (baseIdx + 1) (name :: ctx) kont))

/-- A context entry standing for projections `tags` of the variable after it;
it binds nothing, so it is not a de Bruijn index. -/
private def substEntry (x : Name) (tags : List Name) : Name :=
  x.str ("⟦" ++ ",".intercalate (tags.map toString) ++ "⟧")

private def substOf? : Name → Option (Name × List Name)
  | .str p s =>
      if s.startsWith "⟦" && s.endsWith "⟧" then
        let tags := ((s.replace "⟦" "").replace "⟧" "").splitOn ","
        some (p, (tags.filter (· ≠ "")).map Name.mkSimple)
      else none
  | _ => none

/-- What a name stands for: the variable `i`, or projections of it. -/
private inductive Bound where
  | var (i : Nat)
  | subst (i : Nat) (tags : List Name)

private def lookupName (ctx : List Name) (x : Name) : Option Bound := go ctx 0
where
  go : List Name → Nat → Option Bound
    | [], _ => none
    | n :: rest, i =>
        match substOf? n with
        | some (y, tags) => if y == x then some (.subst i tags) else go rest i
        | none => if n == x then some (.var i) else go rest (i + 1)

/-- `ctx` with an anonymous matched value and its pattern leaves as `substEntry`s. -/
private def substPattern (leaves : List (Name × List Name)) (ctx : List Name) : List Name :=
  (leaves.reverse.filterMap fun (n, ts) =>
    if n.isAnonymous then none else some (substEntry n ts)) ++ (.anonymous :: ctx)

/-- `Term` constructors whose names clash with `Typ`/`List`; emitted `Term`-qualified. -/
private def ctorNames : List Name :=
  [`unit, `pair, `in1, `in2, `lam, `app, `pr1, `pr2, `var, `delay, `never,
   `wait, `newchan, `chan, `select, `appE, `appA, `head, `tail, `sig, `cons,
   `loc, `watch]

private def qualifyHead (head : Ident) : Ident :=
  match head.getId.components.getLast? with
  | some c => if ctorNames.contains c then mkIdent (`Term ++ c) else head
  | none => head

def isBraceArg : TSyntax `rzt → Bool
  | `(rzt| {$_:term}) => true
  | _ => false

/-- Constructors taking all their arguments at the meta level (`cons {A} t` is
`Term.cons A t`), unlike combinators, whose plain arguments are object-applied. -/
private def metaCtorNames : List Name := [`cons, `newchan]

private def isMetaCtor (head : Ident) : Bool :=
  match head.getId.components.getLast? with
  | some c => metaCtorNames.contains c
  | none   => false

mutual

/-- Translate a surface term in context `ctx` (innermost first) to a de Bruijn `Term`. -/
partial def expandRzt (ctx : List Name) : TSyntax `rzt → MacroM (TSyntax `term)
  | `(rzt| ($e)) => expandRzt ctx e
  | `(rzt| ($e, $es,*)) => do mkTuple (← ((#[e] ++ es.getElems).toList).mapM (expandRzt ctx))
  | `(rzt| ~$e:term) => return e
  | `(rzt| {$m:term}) => return m
  | `(rzt| $n:num) => `($n)
  | `(rzt| λ $xs:rzpat* . $b) => expandLam ctx xs.toList b
  | `(rzt| fix $r:binderIdent . $b) => do `(Term.fix $(← expandRzt (bname r :: ctx) b))
  | `(rzt| let $pat:rzpat = $e in $b) => do
      match pat with
      | `(rzpat| $x:binderIdent) =>
          `(Term.letIn $(← expandRzt ctx e) $(← expandRzt (bname x :: ctx) b))
      | _ =>  -- off a bound variable directly, else `let`-bind the RHS first
          if let `(rzt| $v:ident) := e then
            if let some (.var i) := lookupName ctx v.getId then
              return ← emitLeafLets (patLeaves pat) i ctx (fun ctx' => expandRzt ctx' b)
          `(Term.letIn $(← expandRzt ctx e)
              $(← emitLeafLets (patLeaves pat) 0 (.anonymous :: ctx) (fun ctx' => expandRzt ctx' b)))
  | `(rzt| case $sc of $l1:ident $x:rzpat . $e1 | $l2:ident $y:rzpat . $e2) => do
      unless [l1.getId, l2.getId] == [`in1, `in2] || [l1.getId, l2.getId] == [`in2, `in1] do
        Macro.throwErrorAt l1 "`case … of` branches must be labelled `in1` and `in2`"
      let sc' ← expandRzt ctx sc
      let e1' ← expandBranch ctx x e1
      let e2' ← expandBranch ctx y e2
      if l1.getId == `in1 then `(Term.case $sc' $e1' $e2') else `(Term.case $sc' $e2' $e1')
  | `(rzt| case $sc of left $x:rzpat . $eL | right $y:rzpat . $eR | both $u:rzpat $v:rzpat . $eB) => do
      let sc' ← expandRzt ctx sc
      let eL' ← expandSubstBranch (.anonymous :: ctx) x eL
      let eR' ← expandSubstBranch (.anonymous :: ctx) y eR
      let bothLeaves := (patLeaves u).map (fun (n, ts) => (n, `pr1 :: ts)) ++
                        (patLeaves v).map (fun (n, ts) => (n, `pr2 :: ts))
      let eB' ← expandRzt (substPattern bothLeaves ctx) eB
      `(Term.case $sc' (Term.case (Term.var 0) $eL' $eR') $eB')
  | `(rzt| case $sc of just $x:rzpat . $eJ | nothing . $eN) => do
      `(Term.case $(← expandRzt ctx sc) $(← expandSubstBranch ctx x eJ)
          $(← expandRzt (.anonymous :: ctx) eN))
  | `(rzt| if $c then $t else $e) => do
      `(Term.case $(← expandRzt ctx c)
          $(← expandRzt (.anonymous :: ctx) t) $(← expandRzt (.anonymous :: ctx) e))
  | `(rzt| recur {$F:term} {$T:term} ($p:rzpat . $s) $arg) => do
      `(Term.recur $F $T $(← expandBranch ctx p s) $(← expandRzt ctx arg))
  | `(rzt| $hd :: {$T:term} $tl) => do `(Term.sig $T $(← expandRzt ctx hd) $(← expandRzt ctx tl))
  | `(rzt| $hd :: $tl) => do `(Term.sig _ $(← expandRzt ctx hd) $(← expandRzt ctx tl))
  | `(rzt| $a ⬝ $b) => do `(Term.app $(← expandRzt ctx a) $(← expandRzt ctx b))
  | `(rzt| $a ⊛ $b) => do `(Term.appA $(← expandRzt ctx a) $(← expandRzt ctx b))
  | `(rzt| $a ⧁ $b) => do `(Term.appE $(← expandRzt ctx a) $(← expandRzt ctx b))
  | `(rzt| $a ∘ $b) => do
      -- `y` has a macro scope, so no user name captures it
      let y ← Macro.addMacroScope `y
      `(Term.lam (Term.app $(← expandRzt (y :: ctx) a)
          (Term.app $(← expandRzt (y :: ctx) b) (Term.var 0))))
  | `(rzt| $a @ $b) => do
      -- `mkIdent`: `Term.atOp` is defined later, in `Combinators.lean`
      `(Term.app (Term.app $(mkIdent `Term.atOp) $(← expandRzt ctx a)) $(← expandRzt ctx b))
  | `(rzt| $a >>= $f) => do
      let y ← Macro.addMacroScope `y
      `(Term.case $(← expandRzt ctx a)
          (Term.app $(← expandRzt (y :: ctx) f) (Term.var 0)) Term.nothing)
  | `(rzt| $a && $b) => do
      `(Term.case $(← expandRzt ctx a) $(← expandRzt (.anonymous :: ctx) b) Term.false)
  | `(rzt| $a ▹ $b) => do
      -- `mkIdent`: `Term.fmapE` is defined later, in `Combinators.lean`
      `(Term.app (Term.app $(mkIdent `Term.fmapE) $(← expandRzt ctx a)) $(← expandRzt ctx b))
  | `(rzt| $x:ident) => do
      match lookupName ctx x.getId with
      | some (.var i) => `(Term.var $(quote i))
      | some (.subst i tags) =>
          tags.foldlM (fun t tag => applyProj tag t) (← `(Term.var $(quote i)))
      | none   =>
          -- `Term.true`/`Term.false` are `protected`
          match x.getId with
          | `true  => `(Term.true)
          | `false => `(Term.false)
          | _      => `($x)
  | s@`(rzt| $_ $_) => expandApp ctx s
  | _ => Macro.throwUnsupported

/-- A `λ` binder list; a pattern binder is a `lam` followed by destructuring `let`s. -/
partial def expandLam (ctx : List Name) (pats : List (TSyntax `rzpat))
    (b : TSyntax `rzt) : MacroM (TSyntax `term) := do
  match pats with
  | []        => expandRzt ctx b
  | pat :: rest =>
    match pat with
    | `(rzpat| $x:binderIdent) => `(Term.lam $(← expandLam (bname x :: ctx) rest b))
    | _ => `(Term.lam $(← emitLeafLets (patLeaves pat) 0 (.anonymous :: ctx)
              (fun ctx' => expandLam ctx' rest b)))

/-- A `case` branch binder; a pattern destructures the payload by `let`s. -/
partial def expandBranch (ctx : List Name) (pat : TSyntax `rzpat)
    (b : TSyntax `rzt) : MacroM (TSyntax `term) := do
  match pat with
  | `(rzpat| $x:binderIdent) => expandRzt (bname x :: ctx) b
  | _ => emitLeafLets (patLeaves pat) 0 (.anonymous :: ctx) (fun ctx' => expandRzt ctx' b)

/-- As `expandBranch`, but pattern leaves stand for projections, not `let`s. -/
partial def expandSubstBranch (ctx : List Name) (pat : TSyntax `rzpat)
    (b : TSyntax `rzt) : MacroM (TSyntax `term) := do
  match pat with
  | `(rzpat| $x:binderIdent) => expandRzt (bname x :: ctx) b
  | _ => expandRzt (substPattern (patLeaves pat) ctx) b

/-- An application spine: object application for a bound head, meta application
for a free one; with `{e}` markers, `{e}` is meta and plain arguments object. -/
partial def expandApp (ctx : List Name) (s : TSyntax `rzt) : MacroM (TSyntax `term) := do
  let (head, args) := flatten s #[]
  match head with
  | `(rzt| $x:ident) =>
      if (lookupName ctx x.getId).isSome then objApp (← expandRzt ctx head) args.toList ctx
      else if let some t ← expandSelectResult x args ctx then return t
      else if args.any isBraceArg then
        let ctorHead := isMetaCtor x
        let mut t : TSyntax `term ← `($(qualifyHead x))
        for a in args do
          match a with
          | `(rzt| {$m:term}) => t ← `($t $m)
          | _ =>
              if ctorHead then t ← `($t $(← expandRzt ctx a))
              else             t ← `(Term.app $t $(← expandRzt ctx a))
        return t
      else metaApp x args ctx
  | _ => objApp (← expandRzt ctx head) args.toList ctx

/-- `left t ↦ in1 (in1 t)`, `right t ↦ in1 (in2 t)`, `both s t ↦ in2 (s, t)`. -/
partial def expandSelectResult (head : Ident) (args : Array (TSyntax `rzt))
    (ctx : List Name) : MacroM (Option (TSyntax `term)) := do
  match head.getId, args with
  | `left, #[t] => return some (← `(Term.in1 (Term.in1 $(← expandRzt ctx t))))
  | `right, #[t] => return some (← `(Term.in1 (Term.in2 $(← expandRzt ctx t))))
  | `both, #[s, t] => return some (← `(Term.in2 (Term.pair $(← expandRzt ctx s) $(← expandRzt ctx t))))
  | _, _ => return none

partial def flatten (s : TSyntax `rzt) (acc : Array (TSyntax `rzt)) :
    TSyntax `rzt × Array (TSyntax `rzt) :=
  match s with
  | `(rzt| $f $a) => flatten f (#[a] ++ acc)
  | _ => (s, acc)

partial def objApp (head : TSyntax `term) (args : List (TSyntax `rzt))
    (ctx : List Name) : MacroM (TSyntax `term) := do
  match args with
  | [] => return head
  | a :: rest => objApp (← `(Term.app $head $(← expandRzt ctx a))) rest ctx

partial def metaApp (head : Ident) (args : Array (TSyntax `rzt))
    (ctx : List Name) : MacroM (TSyntax `term) := do
  let mut e : TSyntax `term ← `($(qualifyHead head))
  for a in args do
    e ← `($e $(← expandRzt ctx a))
  return e

end

macro_rules
  | `([rz| $e]) => expandRzt [] e
  | `([rz| $xs:ident* ⊢ $e]) => expandRzt (xs.toList.map (·.getId)) e

/-- `termdef Term.foo … := e` ≡ `def Term.foo … := [rz| e]`. -/
scoped syntax (docComment)? "termdef " ident (ppSpace bracketedBinder)* (" : " term)? " := " rzt :
  command
macro_rules
  | `($[$doc?:docComment]? termdef $id $bs* $[: $t]? := $body) =>
      `($[$doc?:docComment]? def $id $bs* $[: $t]? := [rz| $body])

/-- `termabbrev` is to `abbrev` what `termdef` is to `def`. -/
scoped syntax (docComment)? "termabbrev " ident (ppSpace bracketedBinder)* (" : " term)? " := "
  rzt : command
macro_rules
  | `($[$doc?:docComment]? termabbrev $id $bs* $[: $t]? := $body) =>
      `($[$doc?:docComment]? abbrev $id $bs* $[: $t]? := [rz| $body])

/-- A `Term` applied to a `Term` is `Term.app`, so a free head needs no `⬝`
(`[rz| stack vertical ws]`); unfolded at elaboration. -/
scoped instance : CoeFun _root_.Term (fun _ => _root_.Term → _root_.Term) := ⟨_root_.Term.app⟩

----------------------------------------------------------------------
-- Values: the same syntax, producing a `MVal`
----------------------------------------------------------------------

/-- Prove an `IsMValue` goal by the value constructors, using a coerced `MVal`'s
own proof (`Subtype.property`). -/
macro "is_value" : tactic =>
  `(tactic|
    ((repeat' first
        | assumption
        | exact IsMValue.unit
        | exact IsMValue.loc
        | exact IsMValue.chan
        | exact IsMValue.lam
        | exact IsMValue.delay
        | exact IsMValue.never
        | exact IsMValue.smap
        | exact IsMValue.fmap₁
        | exact IsMValue.fmap
        | exact Subtype.property _
        | apply IsMValue.in1
        | apply IsMValue.in2
        | apply IsMValue.pair
        | apply IsMValue.wait
        | apply IsMValue.appE
        | apply IsMValue.tail
        | apply IsMValue.select
        | apply IsMValue.cons
        | apply IsMValue.watch);
      done))

-- `[rzv| e]`: `[rz| e]` with its `IsMValue` proof
scoped syntax:max "[rzv|" rzt "]" : term
macro_rules
  | `([rzv| $e]) => do `((⟨$(← expandRzt [] e), by is_value⟩ : MVal))

/-- `valdef Term.foo … := e` ≡ `def Term.foo … := [rzv| e]`. -/
scoped syntax (docComment)? "valdef " ident (ppSpace bracketedBinder)* (" : " term)? " := " rzt :
  command
macro_rules
  | `($[$doc?:docComment]? valdef $id $bs* $[: $t]? := $body) =>
      `($[$doc?:docComment]? def $id $bs* $[: $t]? := [rzv| $body])
