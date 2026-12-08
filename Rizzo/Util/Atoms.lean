import Rizzo.Equality.Shift
import Rizzo.Equality.Usage

/-!
Terms of calculational proofs: atoms (closed combinators kept folded), the cache of
the calculation tactics, and `evalT`, which evaluates substitution operations away
and unfolds sugar. `evalT`'s result is definitionally equal to its argument and is
trusted by the step engine, so an atom must be closed by computation, not only
provably: `evalT` leaves it alone under a substitution.
-/

open Lean Meta Elab Command

namespace EqCalc

-----------------------------------
-- What a tactic found           --
-----------------------------------

/-- What a calculation tactic found that holds in any state. -/
structure CheckStore where
  /-- the complete proofs of typing goals with no metavariables -/
  proofs : Std.HashMap Expr (Expr × Array FVarId) := {}
  /-- the proofs of closedness goals and syntactic side conditions with no metavariables -/
  props : Std.HashMap Expr (Expr × Array FVarId) := {}
  /-- the proofs of `A ∈ Γ[n]?` (`ctxMemProof`), by `Γ`, `n` and `A` -/
  ctxMem : Std.HashMap (Expr × Nat × Expr) Expr := {}
  /-- usage bounds and proofs (`usageBound`), by variable, applied-on-the-spot flag, term -/
  usage : Std.HashMap (Nat × Bool × Expr) (Usage × Expr) := {}
  /-- dup bounds and proofs (`dupBound`), by argument count and term -/
  dup : Std.HashMap (Nat × Expr) (Usage × Expr) := {}
  /-- the types `inferTy?` found, for terms with no metavariables -/
  types : Std.HashMap Expr Expr := {}
  /-- the principal types `quickTy` found (or none), for terms with no metavariables -/
  quick : Std.HashMap Expr (Option Expr) := {}
  /-- the results of `evalT`, for terms with no metavariables -/
  evaluated : Std.HashMap Expr Expr := {}
  /-- the terms in which the normaliser found no redex (`Normalize.lean`) -/
  normal : Std.HashSet Expr := {}

/-- What a calculation tactic found, and the typing lemmas it was given. -/
structure CheckCache where
  /-- the proofs of typing goals leaving the closedness premises open (`closed := false`) -/
  proofs : PersistentHashMap Expr (Expr × Array FVarId) := {}
  /-- the empty heap typing -/
  heap : Option Expr := none
  /-- what holds in any state -/
  store : IO.Ref CheckStore
  /-- the typing lemmas given by `type_check … using`, by the head of the term they type -/
  lemmas : NameMap (Array Expr) := {}

/-- The cache, `none` outside `withCheckCache`. Kept in the environment so that a
restored state forgets `proofs`; `store` is shared across restores. -/
initialize checkCacheExt : EnvExtension (Option CheckCache) ←
  registerEnvExtension (pure none) (asyncMode := .local)

/-- Run a tactic with a cache, unless one exists and no `lemmas` are given. With
`lemmas` the cache is fresh: what is found with them may not hold without them. -/
def withCheckCache {m : Type → Type} {α : Type} [Monad m] [MonadEnv m] [MonadFinally m]
    [MonadLiftT BaseIO m] (x : m α) (lemmas : NameMap (Array Expr) := {}) : m α := do
  let saved := checkCacheExt.getState (← getEnv)
  if saved.isSome && lemmas.isEmpty then return ← x
  let store ← (IO.mkRef {} : BaseIO _)
  modifyEnv (checkCacheExt.setState · (some { store, lemmas }))
  try x finally modifyEnv (checkCacheExt.setState · saved)

/-- The part of the cache that holds in any state, if there is a cache. -/
def checkStore? : MetaM (Option (IO.Ref CheckStore)) :=
  return (checkCacheExt.getState (← getEnv)).map (·.store)

/-- `mkConstWithFreshMVarLevels` from the signature alone: does not wait for the
proof of a theorem still being elaborated. -/
def mkConstFresh (c : Name) : MetaM Expr := do
  let info ← getConstVal c
  return mkConst c (← info.levelParams.mapM fun _ => mkFreshLevelMVar)

-----------------
-- Atoms       --
-----------------

/-- A registered atom and one of the lemmas typing it. -/
structure AtomEntry where
  atom : Name
  typing : Name

private def addAtom (m : NameMap (Array Name)) (e : AtomEntry) : NameMap (Array Name) :=
  m.insert e.atom ((m.getD e.atom #[]).push e.typing)

initialize atomExt : SimplePersistentEnvExtension AtomEntry (NameMap (Array Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := addAtom
    addImportedFn := fun ess => ess.foldl (fun m es => es.foldl addAtom m) {}
  }

/-- The registered atoms, with their typing lemmas. -/
def atoms (env : Environment) : NameMap (Array Name) := atomExt.getState env

def isAtom (env : Environment) (c : Name) : Bool := (atoms env).contains c

/-- The typing lemmas of an atom. -/
def atomTyping (env : Environment) (c : Name) : Array Name := (atoms env).getD c #[]

/-- The typing lemmas given to the tactic at hand (`CheckCache.lemmas`). -/
def givenLemmas (env : Environment) : NameMap (Array Expr) :=
  match checkCacheExt.getState env with
  | some c => c.lemmas
  | none => {}

/-- The lemmas typing a term with head `c`: registered and given ones. -/
def typingLemmas (c : Name) : MetaM (Array Expr) := do
  let env ← getEnv
  return (← (atomTyping env c).mapM mkConstFresh) ++ (givenLemmas env).getD c #[]

/-- All registered and given typing lemmas. -/
def allTypingLemmas : MetaM (Array Expr) := do
  let env ← getEnv
  let registered ← ((atoms env).foldl (fun acc _ ls => acc ++ ls) #[]).mapM mkConstFresh
  return (givenLemmas env).foldl (fun acc _ ls => acc ++ ls) registered

/-- Does `evalT` keep a term with head `c` folded (an atom, or a head of a given lemma)? -/
def keptFolded (env : Environment) (c : Name) : Bool :=
  isAtom env c || (givenLemmas env).contains c

/-- The number of lemmas that type a term with the head `c`. -/
def typingLemmaCount (env : Environment) (c : Name) : Nat :=
  (atomTyping env c).size + ((givenLemmas env).getD c #[]).size

/-- The unfolding lemma of the atom `c` for `k` arguments: `Equality.c_unfoldₖ`. -/
def unfoldLemmaName (c : Name) (k : Nat) : Name :=
  let sub := String.map (fun d => Char.ofNat (d.toNat - '0'.toNat + '₀'.toNat)) (toString k)
  (`Equality ++ c.replacePrefix `Term .anonymous).appendAfter s!"_unfold{sub}"

/-- The unfolding lemmas of the atom `c`, the most arguments first. -/
def unfoldLemmas (env : Environment) (c : Name) : Array Name := Id.run do
  let mut out := #[]
  let mut k := 1
  while env.contains (unfoldLemmaName c k) do
    out := out.push (unfoldLemmaName c k)
    k := k + 1
  return out.reverse

----------------------------------
-- The shape of a term          --
----------------------------------

/-- An argument of a `Term` constructor: a term under some binders, or something else. -/
inductive ArgKind where
  | term (binders : Nat)
  | other
  deriving Inhabited

/-- The arguments of the `Term` constructors (a table: faster than matching on names). -/
def ctorArgsTable : NameMap (Array ArgKind) :=
  [(``Term.unit, #[]),
   (``Term.pair, #[.term 0, .term 0]),
   (``Term.in1, #[.term 0]),
   (``Term.in2, #[.term 0]),
   (``Term.lam, #[.term 1]),
   (``Term.app, #[.term 0, .term 0]),
   (``Term.case, #[.term 0, .term 1, .term 1]),
   (``Term.pr1, #[.term 0]),
   (``Term.pr2, #[.term 0]),
   (``Term.var, #[.other]),
   (``Term.delay, #[.term 0]),
   (``Term.never, #[]),
   (``Term.wait, #[.term 0]),
   (``Term.newchan, #[.other]),
   (``Term.chan, #[.other]),
   (``Term.select, #[.term 0, .term 0]),
   (``Term.appE, #[.term 0, .term 0]),
   (``Term.appA, #[.term 0, .term 0]),
   (``Term.head, #[.term 0]),
   (``Term.tail, #[.term 0]),
   (``Term.sig, #[.other, .term 0, .term 0]),
   (``Term.cons, #[.other, .term 0]),
   (``Term.recur, #[.other, .other, .term 1, .term 0]),
   (``Term.loc, #[.other]),
   (``Term.watch, #[.term 0]),
   (``Term.fix, #[.term 1])].foldl (fun m (c, ks) => m.insert c ks) {}

def ctorArgs (c : Name) : Option (Array ArgKind) := ctorArgsTable.find? c

/-- A constructor application: the constructor and its arguments. -/
def termCtor? (e : Expr) : Option (Name × Array Expr) :=
  match e.getAppFn with
  | .const c _ =>
      match ctorArgs c with
      | some ks => if e.getAppNumArgs == ks.size then some (c, e.getAppArgs) else none
      | none => none
  | _ => none

/-- Apply `c` to `args`, each term argument `a` under `b` binders replaced by `f b a`. -/
def mapCtorArgsM {m : Type → Type} [Monad m] (f : Nat → Expr → m Expr) (c : Name)
    (args : Array Expr) : m Expr := do
  let args' ← (args.zip (ctorArgs c).get!).mapM fun (a, kind) =>
    match kind with
    | .term b => f b a
    | .other => pure a
  return mkAppN (mkConst c) args'

/-- The value of a closed natural-number expression that computes to a numeral. -/
partial def natVal? (e : Expr) : MetaM (Option Nat) := do
  let lit? (e : Expr) : MetaM (Option Nat) := do
    if let some n := e.nat? then return some n
    if let some n := e.rawNatLit? then return some n
    (evalNat e).run
  let e ← instantiateMVars e
  if let some n ← lit? e then return some n
  let e' ← whnfD e
  if e' == e then return none
  if let some n ← lit? e' then return some n
  if e'.isAppOfArity ``Nat.succ 1 then
    return (← natVal? e'.appArg!).map (· + 1)
  if e'.isAppOfArity ``HAdd.hAdd 6 then
    if let (some a, some b) := (← natVal? e'.appFn!.appArg!, ← natVal? e'.appArg!) then
      return some (a + b)
  return none

def mkVar (n : Nat) : Expr := mkApp (mkConst ``Term.var) (mkNatLit n)
def appT (f a : Expr) : Expr := mkApp2 (mkConst ``Term.app) f a
def lamT (b : Expr) : Expr := mkApp (mkConst ``Term.lam) b

/-- `Eq.refl b` for a Boolean `b`. -/
def boolRefl (b : Bool) : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (toExpr b)

def varIdx? (e : Expr) : MetaM (Option Nat) := do
  if e.isAppOfArity ``Term.var 1 then natVal? e.appArg! else return none

/-- The head constant of an application, if it is one. -/
def headConst? (e : Expr) : Option Name :=
  match e.getAppFn with
  | .const c _ => some c
  | _ => none

/-- An atom applied to its parameters. -/
def isAtomApp (env : Environment) (e : Expr) : Bool :=
  match headConst? e with
  | some c => isAtom env c
  | none => false

----------------------------------
-- Evaluation                   --
----------------------------------

/-- Unfold the head of a term that is neither a constructor application nor an atom. -/
def unfoldHead? (e : Expr) : MetaM (Option Expr) := do
  match headConst? e with
  | some c =>
      if (ctorArgs c).isSome || isAtom (← getEnv) c then return none
      unfoldDefinition? e
  | none => return none

/-- The substitution operations, in the order of `WithOps`'s parameters. -/
def substOps : Array Name := #[``Term.inst, ``Term.shift, ``Term.shiftN, ``Term.substs]

/-- Does `evalT` leave `e` as it is (no substitution operation, `letIn` or unfoldable
reducible head)? Checking this is faster than evaluating again. -/
partial def isEvaluated (env : Environment) (e : Expr) : Bool :=
  match e.getAppFn with
  | .const c ls =>
      match ctorArgs c with
      | some ks => ls.isEmpty && e.getAppNumArgs == ks.size && go ks e ks.size
      | none =>
          !(substOps.contains c || c == ``Term.letIn) &&
            (keptFolded env c || getReducibilityStatusCore env c != .reducible)
  | _ => true
where
  /-- Are the first `n` arguments of the constructor application `e` evaluated? -/
  go (ks : Array ArgKind) (e : Expr) : Nat → Bool
    | 0 => true
    | n + 1 =>
        match e with
        | .app f a => (ks[n]! matches .other || isEvaluated env a) && go ks f n
        | _ => false

mutual

/-- `t.shift c`, for an evaluated `t`. -/
partial def shiftE (c : Nat) (t : Expr) : MetaM Expr := do
  match termCtor? t with
  | some (``Term.var, #[x]) =>
      match ← natVal? x with
      | some n => return if n < c then t else mkVar (n + 1)
      | none => return mkApp2 (mkConst ``Term.shift) (mkNatLit c) t
  | some (k, args) => mapCtorArgsM (fun b a => shiftE (c + b) a) k args
  | none =>
      if isAtomApp (← getEnv) t then return t
      match ← unfoldHead? t with
      | some t' => shiftE c (← evalTCore t')
      | none => return mkApp2 (mkConst ``Term.shift) (mkNatLit c) t

/-- `t.inst k u`, for evaluated `t` and `u`. -/
partial def instE (t : Expr) (k : Nat) (u : Expr) : MetaM Expr := do
  match termCtor? t with
  | some (``Term.var, #[x]) =>
      match ← natVal? x with
      | some n => return if n < k then t else if n == k then u else mkVar (n - 1)
      | none => return mkApp3 (mkConst ``Term.inst) t (mkNatLit k) u
  | some (c, args) => mapCtorArgsM (fun b a => do instE a (k + b) (← shiftNE b u)) c args
  | none =>
      if isAtomApp (← getEnv) t then return t
      match ← unfoldHead? t with
      | some t' => instE (← evalTCore t') k u
      | none => return mkApp3 (mkConst ``Term.inst) t (mkNatLit k) u

/-- `t.shiftN n`, for an evaluated `t`. -/
partial def shiftNE : Nat → Expr → MetaM Expr
  | 0, t => pure t
  | n + 1, t => do shiftE 0 (← shiftNE n t)

/-- `t.substs σ`, for evaluated `t` and `σ`. -/
partial def substsE : List Expr → Expr → MetaM Expr
  | [], t => pure t
  | u :: σ, t => do substsE σ (← instE t 0 (← shiftNE σ.length u))

/-- `evalT`, with no results remembered. -/
partial def evalTCore (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  if isEvaluated (← getEnv) e then return e
  match e.getAppFn with
  | .const ``Term.shift _ =>
      if e.getAppNumArgs == 2 then
        let t ← evalTCore e.appArg!
        match ← natVal? e.appFn!.appArg! with
        | some c => shiftE c t
        | none => return mkApp2 (mkConst ``Term.shift) e.appFn!.appArg! t
      else return e
  | .const ``Term.inst _ =>
      if e.getAppNumArgs == 3 then
        let args := e.getAppArgs
        let t ← evalTCore args[0]!
        let u ← evalTCore args[2]!
        match ← natVal? args[1]! with
        | some k => instE t k u
        | none => return mkApp3 (mkConst ``Term.inst) t args[1]! u
      else return e
  | .const ``Term.shiftN _ =>
      if e.getAppNumArgs == 2 then
        let t ← evalTCore e.appArg!
        match ← natVal? e.appFn!.appArg! with
        | some n => shiftNE n t
        | none => return mkApp2 (mkConst ``Term.shiftN) e.appFn!.appArg! t
      else return e
  | .const ``Term.substs _ =>
      if e.getAppNumArgs == 2 then
        let t ← evalTCore e.appArg!
        match ← listLit? e.appFn!.appArg! with
        | some σ => substsE (← σ.mapM evalTCore) t
        | none => return mkApp2 (mkConst ``Term.substs) e.appFn!.appArg! t
      else return e
  | .const ``Term.letIn _ =>
      if e.getAppNumArgs == 2 then
        let a ← evalTCore e.appFn!.appArg!
        let b ← evalTCore e.appArg!
        return appT (lamT b) a
      else return e
  | .const c _ =>
      match termCtor? e with
      | some (k, args) => mapCtorArgsM (fun _ a => evalTCore a) k args
      | none =>
          if keptFolded (← getEnv) c then return e
          if (← getReducibilityStatus c) == .reducible then
            let e' ← whnfR e
            if e' != e then return ← evalTCore e'
          return e
  | _ => return e

/-- The elements of a list literal. -/
partial def listLit? (e : Expr) : MetaM (Option (List Expr)) := do
  let e ← whnfR (← instantiateMVars e)
  if e.isAppOfArity ``List.nil 1 then return some []
  if e.isAppOfArity ``List.cons 3 then
    match ← listLit? e.appArg! with
    | some es => return some (e.appFn!.appArg! :: es)
    | none => return none
  return none

end

/-- Evaluate the substitution operations and unfold sugar, keeping `keptFolded` heads
folded; the result is definitionally equal to `e`. Cached for terms without
metavariables. -/
def evalT (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  if e.hasExprMVar then return ← evalTCore e
  let some store ← checkStore? | evalTCore e
  if let some r := (← store.get).evaluated.get? e then return r
  let r ← evalTCore e
  store.modify fun st => { st with evaluated := st.evaluated.insert e r }
  return r

/-- The term `u` with `u.shiftN d = t`, if any. -/
partial def unshiftE (d : Nat) (t : Expr) (depth : Nat := 0) : MetaM (Option Expr) := do
  if d == 0 then return some t
  match termCtor? t with
  | some (``Term.var, #[x]) =>
      match ← natVal? x with
      | some n =>
          if n < depth then return some t
          else if n - depth < d then return none
          else return some (mkVar (n - d))
      | none => return none
  | some (c, args) =>
      (mapCtorArgsM (m := OptionT MetaM) (fun b a => .mk (unshiftE d a (depth + b))) c args).run
  | none =>
      if isAtomApp (← getEnv) t then return some t
      return none

end EqCalc
