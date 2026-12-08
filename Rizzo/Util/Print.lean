import Rizzo.Util.Atoms

/-!
Printing the terms of a calculation in the surface syntax of
`Rizzo/Util/Notation.lean`, for the diagnostics of the type checker and the
step engine. A statement's variable names are kept as metadata (`withNames`).
-/

open Lean Meta

namespace EqCalc

private def candidates : List String := ["x", "y", "z", "u", "v", "w", "a", "b", "c", "d"]

/-- A name for a new binder, distinct from those in scope. -/
def freshName (names : List String) : String :=
  match candidates.find? (fun n => !names.contains n) with
  | some n => n
  | none => Id.run do
      let mut k := 1
      while names.contains s!"x{k}" do k := k + 1
      return s!"x{k}"

private def paren (b : Bool) (f : Format) : Format := if b then Format.paren f else f

/-- `head`, `tail`, `pr1` or `pr2`: what the `let`s of a pattern bind. -/
def isProjection (e : Expr) : Bool :=
  e.isAppOfArity ``Term.head 1 || e.isAppOfArity ``Term.tail 1 ||
    e.isAppOfArity ``Term.pr1 1 || e.isAppOfArity ``Term.pr2 1

/-- Does the variable `k` occur in `e`? `none` if unknown (not a constructor
application or atom). -/
partial def occursVar (k : Nat) (e : Expr) : MetaM (Option Bool) := do
  match termCtor? e with
  | some (``Term.var, #[x]) => return (← natVal? x).map (· == k)
  | some (c, args) =>
      let ks := (ctorArgs c).get!
      for (a, kind) in args.zip ks do
        if let .term b := kind then
          match ← occursVar (k + b) a with
          | some false => pure ()
          | r => return r
      return some false
  | none => return if isAtomApp (← getEnv) e then some false else none

/-- Rewrite a body that uses the pair variable `d` only through `pr1`/`pr2` as
the body of `both u v . c'` (`u` = `d + 1`, `v` = `d`). -/
partial def splitPair? (d : Nat) (e : Expr) : MetaM (Option Expr) := do
  match termCtor? e with
  | some (``Term.var, #[x]) =>
      let some n ← natVal? x | return none
      return if n < d then some e else if n == d then none else some (mkVar (n + 1))
  | some (c, #[a]) =>
      if c == ``Term.pr1 || c == ``Term.pr2 then
        if let some (``Term.var, #[x]) := termCtor? a then
          if (← natVal? x) == some d then
            return some (mkVar (if c == ``Term.pr1 then d + 1 else d))
      splitArgs c #[a]
  | some (c, args) => splitArgs c args
  | none => return if isAtomApp (← getEnv) e then some e else none
where
  splitArgs (c : Name) (args : Array Expr) : MetaM (Option Expr) := do
    let ks := (ctorArgs c).get!
    let mut out := #[]
    for (a, kind) in args.zip ks do
      match kind with
      | .term b =>
          let some a' ← splitPair? (d + b) a | return none
          out := out.push a'
      | .other => out := out.push a
    return some (mkAppN e.getAppFn out)

mutual

/-- Print a term, at precedence `prec`, the variable `k` named `names[k]`. -/
partial def ppTerm (names : List String) (e : Expr) (prec : Nat := 0) : MetaM Format := do
  let e ← instantiateMVars e
  match termCtor? e with
  | some (``Term.var, #[x]) =>
      match ← natVal? x with
      | some n => return (names[n]?.getD s!"#{n}")
      | none => return f!"~({← ppExpr e})"
  | some (``Term.lam, _) => do
      -- a chain of `λ`s
      let mut body := e
      let mut ns := names
      let mut bs : Array String := #[]
      while body.isAppOfArity ``Term.lam 1 do
        let n := freshName ns
        bs := bs.push n
        ns := n :: ns
        body := body.appArg!
      let b ← ppTerm ns body 10
      return paren (prec > 10) f!"λ {" ".intercalate bs.toList} . {b}"
  | some (``Term.app, #[f, a]) =>
      if f.isAppOfArity ``Term.app 2 && f.appFn!.appArg!.isConstOf `Term.atOp then
        -- `v @ d`
        return paren (prec > 50)
          f!"{← ppTerm names f.appArg! 51} @ {← ppTerm names a 51}"
      if f.isAppOfArity ``Term.lam 1 && isProjection a then
        -- `let x = a in b`: the `let`s a pattern `(x :: xs)` or `(x, y)` makes
        let n := freshName names
        let a' ← ppTerm names a 10
        let b' ← ppTerm (n :: names) f.appArg! 10
        return paren (prec > 10) f!"let {n} = {a'} in {b'}"
      -- an application spine
      let mut hd := e
      let mut args : Array Expr := #[]
      while hd.isAppOfArity ``Term.app 2 &&
          !(hd.appFn!.appArg!.isAppOfArity ``Term.lam 1 && isProjection hd.appArg!) do
        args := args.push hd.appArg!
        hd := hd.appFn!.appArg!
      let hd' ← ppHead names hd
      let args' ← args.reverse.mapM fun a => ppTerm names a 101
      return paren (prec > 100) (hd' ++ Format.join (args'.toList.map (" " ++ ·)))
  | some (``Term.appE, #[d, x]) =>
      return paren (prec > 60) f!"{← ppTerm names d 60} ⧁ {← ppTerm names x 61}"
  | some (``Term.appA, #[d, x]) =>
      return paren (prec > 60) f!"{← ppTerm names d 60} ⊛ {← ppTerm names x 61}"
  | some (``Term.sig, #[A, h, t]) =>
      return paren (prec > 55) f!"{← ppTerm names h 56} ::\{{← ppExpr A}} {← ppTerm names t 55}"
  | some (``Term.pair, _) =>
      let mut xs : Array Expr := #[]
      let mut r := e
      while r.isAppOfArity ``Term.pair 2 do
        xs := xs.push r.appFn!.appArg!
        r := r.appArg!
      xs := xs.push r
      let xs' ← xs.mapM fun x => ppTerm names x 0
      return Format.paren (Format.joinSep xs'.toList ", ")
  | some (``Term.case, #[s, b₁, b₂]) =>
      -- `left`/`right`/`both` only if the payloads are used as the patterns bind them
      if let some (``Term.case, #[q, a, b]) := termCtor? b₁ then
        if q.isAppOfArity ``Term.var 1 && (← natVal? q.appArg!) == some 0 &&
            (← occursVar 1 a) == some false && (← occursVar 1 b) == some false then
          if let some c ← splitPair? 0 b₂ then
            let ns := "_" :: names
            let x := freshName ns
            let y := freshName ns
            let u := freshName names
            let v := freshName (u :: names)
            return paren (prec > 10)
              f!"case {← ppTerm names s 0} of left {x} . {← ppTerm (x :: ns) a 11} | right {y} . {← ppTerm (y :: ns) b 11} | both {u} {v} . {← ppTerm (v :: u :: names) c 10}"
      let n₁ := freshName names
      let n₂ := freshName names
      return paren (prec > 10)
        f!"case {← ppTerm names s 0} of in1 {n₁} . {← ppTerm (n₁ :: names) b₁ 11} | in2 {n₂} . {← ppTerm (n₂ :: names) b₂ 10}"
  | some (``Term.fix, #[b]) =>
      let n := freshName ("r" :: names)
      let n := if names.contains "r" then n else "r"
      return paren (prec > 10) f!"fix {n} . {← ppTerm (n :: names) b 10}"
  | some (``Term.cons, #[A, t]) =>
      -- the injections of a `μ` type's cell are not `select` results
      let t' ← match termCtor? t with
        | some (``Term.in1, #[a]) => pure (Format.paren f!"in1 {← ppTerm names a 101}")
        | some (``Term.in2, #[a]) => pure (Format.paren f!"in2 {← ppTerm names a 101}")
        | _ => ppTerm names t 101
      return paren (prec > 100) f!"cons \{{← ppExpr A}} {t'}"
  | some (``Term.recur, #[F, B, s, t]) =>
      let n := freshName names
      return paren (prec > 10)
        f!"recur \{{← ppExpr F}} \{{← ppExpr B}} ({n} . {← ppTerm (n :: names) s 10}) {← ppTerm names t 101}"
  | some (``Term.in1, #[a]) =>
      -- `left t`, `right t`: the results of a `select` with one side
      match termCtor? a with
      | some (``Term.in1, #[t]) => return paren (prec > 100) f!"left {← ppTerm names t 101}"
      | some (``Term.in2, #[t]) => return paren (prec > 100) f!"right {← ppTerm names t 101}"
      | _ => return paren (prec > 100) f!"in1 {← ppTerm names a 101}"
  | some (``Term.in2, #[a]) =>
      -- `both s t`: the result of a `select` with both sides
      match termCtor? a with
      | some (``Term.pair, #[s, t]) =>
          return paren (prec > 100) f!"both {← ppTerm names s 101} {← ppTerm names t 101}"
      | _ => return paren (prec > 100) f!"in2 {← ppTerm names a 101}"
  | some (c, args) =>
      -- the other constructors, as functions of their arguments
      let ks := (ctorArgs c).get!
      let mut out : Format := c.getString!
      for (a, k) in args.zip ks do
        match k with
        | .term _ => out := out ++ " " ++ (← ppTerm names a 101)
        | .other => out := out ++ " " ++ (← ppExpr a)
      return paren (prec > 100 && !args.isEmpty) out
  | none =>
      if isAtomApp (← getEnv) e then
        return paren (prec > 100 && e.getAppNumArgs > 0) (← ppAtom e)
      return f!"~({← ppExpr e})"

/-- The head of an application spine: parenthesised unless it is a
variable, an atom or already parenthesised. -/
partial def ppHead (names : List String) (e : Expr) : MetaM Format := do
  match termCtor? e with
  | some (``Term.var, _) => ppTerm names e 101
  | some _ => return Format.paren (← ppTerm names e 0)
  | none =>
      if isAtomApp (← getEnv) e then ppAtom e
      else return f!"~({← ppExpr e})"

/-- A combinator: its name, with the `Term.` namespace dropped, and its
type arguments in braces. -/
partial def ppAtom (e : Expr) : MetaM Format := do
  let some c := headConst? e | return f!"~({← ppExpr e})"
  let name := match c with
    | .str (.str .anonymous "Term") s => s
    | _ => c.toString
  let mut out : Format := name
  for a in e.getAppArgs do
    out := out ++ " {" ++ (← ppExpr a) ++ "}"
  return out

end

/-- Names for a context of `len` variables: `names` (variable `0` first), then `#k`. -/
def ctxNames (names : List String) (len : Nat) : List String :=
  (List.range (len - names.length)).map (s!"#{·}") ++ names

/-- The metadata key for a statement's variable names. -/
def namesKey : Name := `EqCalc.names

/-- `e` with its variable names (variable `0` first) as metadata. -/
def withNames (names : List Name) (e : Expr) : Expr :=
  mkMData (KVMap.empty.insert namesKey (.ofSyntax (mkNullNode (names.map mkIdent).toArray))) e

/-- The variable names kept by `withNames`, if any. -/
partial def namesOf (e : Expr) : List String :=
  match e with
  | .mdata d b =>
      match d.find namesKey with
      | some (.ofSyntax stx) => stx.getArgs.toList.map (·.getId.eraseMacroScopes.toString)
      | _ => namesOf b
  | _ => []

/-- The goal without metadata around its type, and the names it kept. -/
def takeNames (g : MVarId) : MetaM (MVarId × List String) := do
  let ty ← instantiateMVars (← g.getType)
  let e := ty.consumeMData
  if e == ty then return (g, [])
  return (← g.replaceTargetDefEq e, namesOf ty)

end EqCalc
