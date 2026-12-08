import Examples.Equations.Filter
import Examples.Equations.Interleave
import Examples.Equations.Alternate

/-!
Tests of the calculational proofs (`eq_tc`, `eq_step`, `eq_calc`): the checker, the
normaliser, duplicabilities, one step per rule, unfolding, and failure reports.
-/

open Term Typ RizzoNotation EqCalc

namespace Equality

variable {Δ : ChanCtx} {A B C : Typ}

section
variable (hA : A.Closed) (hB : B.Closed) (hC : C.Closed)
include hA hB hC

/-! ### The checker -/

-- `map`'s other type parameter is found from its argument
example : [f : B ⟶ C, g : A ⟶ B, xs : A.sig] ⊢[Δ] map {C} (f ∘ g) xs ⦂ C.sig := by
  eq_tc

-- binder types found from the argument, under a `let` and a `delay`
example : [A ⟶ B, A.sig] ⊢[Δ]
    [rz| f s ⊢ (λ (x :: xs) . f x ::{B} (delay (λ r' . r' f) ⊛ delay (map {B}) ⧁ xs)) s] ⦂ B.sig := by
  eq_tc

-- a `let` of a function: the binder's type found from its variable's uses
example : [d : Ⓔ A.sig] ⊢[Δ] (let g = (λ s . s) in delay g ⧁ d) ⦂ Ⓔ A.sig := by
  eq_tc
-- the same beside a `newchan`
example : [d : Ⓔ A.sig] ⊢[Δ]
    (let g = (λ s . s) in (newchan {A}, delay g ⧁ d)) ⦂ Typ.chan A ⨂ Ⓔ A.sig := by
  eq_tc
-- … and beside a `cons`: the worklist checks the `λ` with its binder's type open
example : [d : Ⓔ A.sig] ⊢[Δ]
    (let g = (λ s . s) in (cons {𝟭 ⨁ α₀} (in1 unit), delay g ⧁ d)) ⦂ μ (𝟭 ⨁ α₀) ⨂ Ⓔ A.sig := by
  eq_tc

-- every former of `typingRule`, by the direct typing alone: catches changes to the
-- argument positions of the `HasType`/`Typ.Wf` constructors
open Lean Elab Tactic in
/-- `eq_tc` by the direct typing alone (`fastCheck?`), failing where it does not apply. -/
elab "eq_tc_direct" : tactic => withCheckCache do
  let (g, _) ← takeNames (← getMainGoal)
  let some rest ← fastCheck? g true | throwError "the direct typing does not apply"
  for w in rest do solveWf w
  replaceMainGoal []

example : [xs : A.sig, d : Ⓔ A.sig, c : Typ.chan A, g : (A ⨁ 𝟭) ⟶ A] ⊢[Δ]
    ((g (in1 (head xs)), let s = in2 unit in case s of in1 x . g s | in2 y . head xs),
      (pr1 (head xs, unit), pr2 (unit, head xs))) ⦂ (A ⨂ A) ⨂ (A ⨂ A) := by
  eq_tc_direct
example : [xs : A.sig, d : Ⓔ A.sig, c : Typ.chan A, g : (A ⨁ 𝟭) ⟶ A] ⊢[Δ]
    ((delay g ⊛ delay (in1 (head xs)), delay (λ v . v) ⧁ wait c),
      (select d (wait c), newchan {μ (𝟭 ⨁ α₀)}))
    ⦂ (Ⓐ A ⨂ Ⓔ A) ⨂ (Ⓔ ((A.sig ⨁ A) ⨁ (A.sig ⨂ A)) ⨂ Typ.chan (μ (𝟭 ⨁ α₀))) := by
  eq_tc_direct
example : [xs : A.sig, d : Ⓔ A.sig, c : Typ.chan A, g : (A ⨁ 𝟭) ⟶ A] ⊢[Δ]
    ((head xs :: never, tail xs), (watch (map (λ x . in1 x) xs), (fix r . λ x . x) (head xs)))
    ⦂ (A.sig ⨂ Ⓔ A.sig) ⨂ (Ⓔ A ⨂ A) := by
  eq_tc_direct

/-! ### The normaliser -/

-- the reduction sequence of `map`'s unfolding
/--
info: map {𝟭} f s
= fix_unfold
  (λ x y . let z = head y in let u = tail y in x z ::{𝟭} delay (λ v . v x) ⊛ delay (map {𝟭}) ⧁ u) f s
= beta
  (λ x . let y = head x in let z = tail x in f y ::{𝟭} delay (λ u . u f) ⊛ delay (map {𝟭}) ⧁ z) s
= beta
  let x = head s in let y = tail s in f x ::{𝟭} delay (λ z . z f) ⊛ delay (map {𝟭}) ⧁ y
= beta
  let x = tail s in f (head s) ::{𝟭} delay (λ y . y f) ⊛ delay (map {𝟭}) ⧁ x
= beta
  f (head s) ::{𝟭} delay (λ x . x f) ⊛ delay (map {𝟭}) ⧁ tail s
= appA_delay
  f (head s) ::{𝟭} delay ((λ x . x f) (map {𝟭})) ⧁ tail s
= beta
  f (head s) ::{𝟭} delay (map {𝟭} f) ⧁ tail s
-/
#guard_msgs in
run_elab do
  let e ← Lean.Elab.Term.elabTerm (← `([rz| f s ⊢ map {𝟭} f s])) none
  Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let e ← evalT (← Lean.instantiateMVars e)
  let some (u, _) ← combinatorBody? e | throwError "not a combinator"
  let ns := ["f", "s"]
  let mut m := m!"{← ppTerm ns e}\n= fix_unfold\n  {← ppTerm ns u}"
  for (e', r) in ← normChain u do
    m := m ++ m!"\n= {r.getString!}\n  {← ppTerm ns e'}"
  Lean.logInfo m

-- β at `x :: never` (dup `Ω`), used under a `delay` and a `λ`
/--
info: (λ y . delay (λ z . head y ::{𝟭} tail y)) (x ::{𝟭} never)
= beta
  delay (λ y . head (x ::{𝟭} never) ::{𝟭} tail (x ::{𝟭} never))
= head_sig
  delay (λ y . x ::{𝟭} tail (x ::{𝟭} never))
-/
#guard_msgs in
run_elab do
  let e ← Lean.Elab.Term.elabTerm
    (← `([rz| x ⊢ (λ s . delay (λ y . head s ::{𝟭} tail s)) (x ::{𝟭} never)])) none
  Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let e ← evalT (← Lean.instantiateMVars e)
  let ns := ["x"]
  let mut m := m!"{← ppTerm ns e}"
  for (e', r) in ← normChain e do
    m := m ++ m!"\n= {r.getString!}\n  {← ppTerm ns e'}"
  Lean.logInfo m

-- a `case` on a `select` result prints with `left`/`right`/`both` only where that fits
/--
info: λ x . case x of left y . y | right y . head y | both y z . head y ::{𝟭} tail z
---
info: λ x . case x of in1 y . (case y of in1 z . z | in2 z . z) | in2 y . y
-/
#guard_msgs in
run_elab do
  for stx in [← `([rz| λ s . case s of left x . x | right y . head y
                         | both (a :: _) (_ :: bs) . a ::{𝟭} bs]),
              ← `(Term.lam (Term.case (Term.var 0)
                    (Term.case (Term.var 0) (Term.var 0) (Term.var 0)) (Term.var 0)))] do
    let e ← Lean.Elab.Term.elabTerm stx none
    Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
    Lean.logInfo m!"{← ppTerm [] (← Lean.instantiateMVars e)}"

-- β at a `let` whose body holds `y :: never`: dup `ω`, duplicated now
/--
info: (λ x . (x, x)) (let x = head xs in (x ::{𝟭} never, λ y . x))
= beta
  (let x = head xs in (x ::{𝟭} never, λ y . x), let x = head xs in (x ::{𝟭} never, λ y . x))
-/
#guard_msgs in
run_elab do
  let e ← Lean.Elab.Term.elabTerm
    (← `([rz| xs ⊢ (λ x . (x, x)) (let y = head xs in (y ::{𝟭} never, λ z . y))])) none
  Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let e ← evalT (← Lean.instantiateMVars e)
  let ns := ["xs"]
  let mut m := m!"{← ppTerm ns e}"
  for (e', r) in ← normChain e do
    m := m ++ m!"\n= {r.getString!}\n  {← ppTerm ns e'}"
  Lean.logInfo m

-- β at a spelled-out function applied to a stable argument (dup `Ω`), under a `delay`
/--
info: (λ y . delay y) ((λ y . (y, y)) x)
= beta
  delay ((λ y . (y, y)) x)
= beta
  delay (x, x)
-/
#guard_msgs in
run_elab do
  let e ← Lean.Elab.Term.elabTerm
    (← `([rz| x ⊢ (λ z . delay z) ((λ a . (a, a)) x)])) none
  Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let e ← evalT (← Lean.instantiateMVars e)
  let ns := ["x"]
  let mut m := m!"{← ppTerm ns e}"
  for (e', r) in ← normChain e do
    m := m ++ m!"\n= {r.getString!}\n  {← ppTerm ns e'}"
  Lean.logInfo m

/-! ### Duplicabilities -/

-- `head` has dup `ω`; combinators and their partial applications are stable
#guard (head (var 0)).dup 0 = .many
#guard (Term.map 𝟭).dup 0 = .thunk
#guard (app (Term.map 𝟭) (var 0)).dup 0 = .thunk
#guard (Term.fix (head (var 1))).dup 0 = .many
-- projections and `⊛` read no signal, so `mkSig d` is stable
#guard (pr1 (var 0)).dup 0 = .thunk
#guard (pr2 (var 0)).dup 0 = .thunk
#guard (appA (var 0) (var 1)).dup 0 = .thunk
#guard (app (Term.mkSig 𝟭) (var 0)).dup 0 = .thunk
#guard (pr1 (head (var 0))).dup 0 = .many
-- `case`: the least duplicability of its parts, also as a function
#guard (Term.case (var 0) (var 0) (var 0)).dup 0 = .thunk
#guard (app (Term.case (var 0) (lam (var 0)) (lam (var 1))) (var 1)).dup 0 = .thunk
#guard (app (Term.case (var 0) (var 0) (var 0)) (var 1)).dup 0 = .one
#guard (Term.case (head (var 0)) (var 0) (var 0)).dup 0 = .many
-- folds over a polynomial functor: the lesser duplicability of step and scrutinee …
#guard (Term.recur (𝟭 ⨁ (NatTy ⨂ α₀)) 𝟭 (var 0) (var 0)).dup 0 = .thunk
#guard (Term.recur (𝟭 ⨁ (Typ.sig NatTy ⨂ α₀)) NatTy (head (pr1 (var 0))) (var 0)).dup 0 =
  .many
#guard (Term.recur (𝟭 ⨁ (NatTy ⟶ α₀)) 𝟭 (var 0) (var 0)).dup 0 = .thunk
#guard (Term.recur (𝟭 ⨁ (NatTy ⨂ α₀)) 𝟭 (app (var 1) (var 0)) (var 0)).dup 0 = .one
-- … but `fmap` at an open `Sig` copies signals, so allocates
#guard (Term.recur (𝟭 ⨁ Typ.sig α₀) 𝟭 (var 0) (var 0)).dup 0 = .one

/-! ### Usages -/

-- fold steps run now, any number of times, at a strongly polynomial functor …
#guard (Term.recur (𝟭 ⨁ (NatTy ⨂ α₀)) NatTy (var 1) (var 1)).usage 0 false = .many
#guard (Term.recur (𝟭 ⨁ (Typ.sig NatTy ⨂ α₀)) NatTy (var 1) (var 1)).usage 0 false = .many
-- … and possibly later where `fmap` builds a closure or maps over a signal
#guard (Term.recur (𝟭 ⨁ (NatTy ⟶ α₀)) NatTy (var 1) (var 1)).usage 0 false = .thunk
#guard (Term.recur (𝟭 ⨁ Typ.sig α₀) NatTy (var 1) (var 1)).usage 0 false = .thunk

/-! ### One step for each rule -/

-- `beta`, forwards and backwards
example : [x : A] ⊢[Δ] (λ y . y) x = x ⦂ A := by eq_step [beta]
example : [x : A] ⊢[Δ] x = (λ y . y) x ⦂ A := by eq_step [beta]

-- `beta` at a stable argument, a variable, used under a `delay`
example : [f : A ⟶ B] ⊢[Δ] (λ g . delay g) f = delay f ⦂ Ⓐ (A ⟶ B) := by eq_step [beta]

-- combinators are stable: used under a `λ` …
example : [f : A ⟶ B] ⊢[Δ] (λ r . λ s . r f s) map = λ s . map f s ⦂ A.sig ⟶ B.sig := by
  eq_step [beta]
-- … a fixed point of a `λ` with a free variable, used under a `delay` …
example : [x : A] ⊢[Δ] (λ z . delay z) (fix r . λ y . x) = delay (fix r . λ y . x) ⦂
    Ⓐ (B ⟶ A) := by
  eq_step [beta]
-- … and a partial application of a combinator, used under a `λ`
example : [f : A ⟶ B] ⊢[Δ] (λ z . λ y . z) (map f) = λ y . map f ⦂ C ⟶ (A.sig ⟶ B.sig) := by
  eq_step [beta]
-- … and so is `mkSig d`
example : [d : Ⓔ A] ⊢[Δ] (λ z . λ y . z) (mkSig d) = λ y . mkSig d ⦂ C ⟶ Ⓔ A.sig := by
  eq_step [beta]

-- projections and `⊛` read no signal
example : [x : A ⨂ B] ⊢[Δ] (λ z . delay z) (pr1 x) = delay (pr1 x) ⦂ Ⓐ A := by
  eq_step [beta]
example : [x : A ⨂ B] ⊢[Δ] (λ z . delay z) (pr2 x) = delay (pr2 x) ⦂ Ⓐ B := by
  eq_step [beta]
example : [f : Ⓐ (A ⟶ B), y : Ⓐ A] ⊢[Δ] (λ z . λ w . z) (f ⊛ y) = λ w . f ⊛ y ⦂
    C ⟶ Ⓐ B := by
  eq_step [beta]
-- a projection of a pair with `x :: never`, used later
example : [x : A] ⊢[Δ] (λ z . delay z) (pr1 (x, x :: never)) = delay (pr1 (x, x :: never)) ⦂
    Ⓐ A := by
  eq_step [beta]
-- a `case`, used later …
example : [x : A ⨁ B] ⊢[Δ] (λ z . delay z) (case x of in1 a . in2 a | in2 b . in1 b) =
    delay (case x of in1 a . in2 a | in2 b . in1 b) ⦂ Ⓐ (B ⨁ A) := by
  eq_step [beta]
-- … and a `case` of functions applied to an argument, used later
example : [x : A ⨁ B, y : C] ⊢[Δ]
    (λ z . delay z) ((case x of in1 a . λ w . in1 (a, w) | in2 b . λ w . in2 (b, w)) y) =
    delay ((case x of in1 a . λ w . in1 (a, w) | in2 b . λ w . in2 (b, w)) y) ⦂
    Ⓐ ((A ⨂ C) ⨁ (B ⨂ C)) := by
  eq_step [beta]

-- folds with a stable step and scrutinee, used later: length of a list of signals …
example : [xs : ListTy NatTy.sig] ⊢[Δ]
    (λ n . delay n) (recur {𝟭 ⨁ (NatTy.sig ⨂ α₀)} {NatTy} (p .
      case p of in1 u . zero | in2 q . succ (pr2 (pr2 q))) xs) =
    delay (recur {𝟭 ⨁ (NatTy.sig ⨂ α₀)} {NatTy} (p .
      case p of in1 u . zero | in2 q . succ (pr2 (pr2 q))) xs) ⦂ Ⓐ NatTy := by
  eq_step [beta]
-- … the concatenation of two lists, the second a variable of the step …
example : [xs : ListTy NatTy, ys : ListTy NatTy] ⊢[Δ]
    (λ zs . delay zs) (recur {𝟭 ⨁ (NatTy ⨂ α₀)} {ListTy NatTy} (p .
      case p of in1 u . ys | in2 q . cons {𝟭 ⨁ (NatTy ⨂ α₀)} (in2 (pr1 q, pr2 (pr2 q)))) xs) =
    delay (recur {𝟭 ⨁ (NatTy ⨂ α₀)} {ListTy NatTy} (p .
      case p of in1 u . ys | in2 q . cons {𝟭 ⨁ (NatTy ⨂ α₀)} (in2 (pr1 q, pr2 (pr2 q)))) xs) ⦂
    Ⓐ (ListTy NatTy) := by
  eq_step [beta]
-- `recur_cons`
example : [y : NatTy] ⊢[Δ] recur {𝟭 ⨁ (NatTy ⨂ α₀)} {NatTy} (p . y) (cons {𝟭 ⨁ (NatTy ⨂ α₀)} (in1 unit)) =
    (λ _ . y) (~(Term.fmap₁ (𝟭 ⨁ (NatTy ⨂ α₀)) (μ (𝟭 ⨁ (NatTy ⨂ α₀))) (μ (𝟭 ⨁ (NatTy ⨂ α₀)) ⨂ NatTy))
      ~(Term.recurStep (𝟭 ⨁ (NatTy ⨂ α₀)) NatTy (Term.var 1)) (in1 unit)) ⦂ NatTy := by
  eq_step [recur_cons]
-- … and a fold to a signal that is never updated, used under a `λ`
example : [xs : ListTy NatTy] ⊢[Δ]
    (λ s . λ w . s) (recur {𝟭 ⨁ (NatTy ⨂ α₀)} {NatTy.sig} (p .
      case p of in1 u . zero ::{NatTy} never | in2 q . pr1 q ::{NatTy} never) xs) =
    λ w . recur {𝟭 ⨁ (NatTy ⨂ α₀)} {NatTy.sig} (p .
      case p of in1 u . zero ::{NatTy} never | in2 q . pr1 q ::{NatTy} never) xs ⦂
    C ⟶ NatTy.sig := by
  eq_step [beta]

-- `beta` by normalisation at a non-stable signal used three times (`head_let`)
example : [g : A ⟶ A ⟶ A, x : A, d : Ⓔ A.sig] ⊢[Δ]
    (λ s . let y = g (head s) (head s) in y :: tail s) (x :: d) =
      let y = g (head (x :: d)) (head (x :: d)) in y :: tail (x :: d) ⦂ A.sig := by
  eq_step [beta]

-- `beta` at `x :: never`, stable, used under a `delay`
example : [x : A] ⊢[Δ] (λ s . delay (tail s)) (x :: never) = delay (tail (x :: never)) ⦂
    Ⓐ (Ⓔ A.sig) := by
  eq_step [beta]

-- `eta`, backwards
example : [f : A ⟶ B] ⊢[Δ] λ y . f y = f ⦂ A ⟶ B := by eq_step [eta]

-- `appE_id`, `appE_comp`, `appA_delay`
example : [d : Ⓔ A] ⊢[Δ] delay (λ y . y) ⧁ d = d ⦂ Ⓔ A := by eq_step [appE_id]
example : [f : B ⟶ C, g : A ⟶ B, d : Ⓔ A] ⊢[Δ]
    delay f ⧁ (delay g ⧁ d) = delay (f ∘ g) ⧁ d ⦂ Ⓔ C := by eq_step [appE_comp]
example : [f : A ⟶ B, x : A] ⊢[Δ] delay f ⊛ delay x = delay (f x) ⦂ Ⓐ B := by
  eq_step [appA_delay]

-- `appE_never`: an event that never happens, mapped over
example : [f : A ⟶ B] ⊢[Δ] delay f ⧁ never = never ⦂ Ⓔ B := by eq_step [appE_never]

-- `select_diag_tail`, `select_comm`, `select_assoc`
example : [xs : A.sig] ⊢[Δ] select (tail xs) (tail xs) = delay (λ x . both x x) ⧁ tail xs ⦂
    Ⓔ ((A.sig ⨁ A.sig) ⨁ (A.sig ⨂ A.sig)) := by
  eq_step [select_diag_tail]
-- for another event the lemma does not apply
/--
error: cannot justify
  select d d
=
  delay (λ x . both x x) ⧁ d
no hint applies there
-/
#guard_msgs (error) in
example : [d : Ⓔ A] ⊢[Δ] select d d = delay (λ x . both x x) ⧁ d ⦂ Ⓔ ((A ⨁ A) ⨁ (A ⨂ A)) := by
  eq_step [select_diag_tail]
-- `select_diag_fst`: the hint names `f`, which occurs only weakened past the
-- continuation's binders, where the matcher does not find it
example : [f : (A ⨁ A) ⟶ C, g : A ⟶ C, d : Ⓔ A] ⊢[Δ]
    delay (λ y . case y of in1 e . f e | in2 p . g (pr1 p)) ⧁ select d d = delay g ⧁ d ⦂ Ⓔ C := by
  eq_step [select_diag_fst (f := x₀)]
example : [a : Ⓔ A, b : Ⓔ B] ⊢[Δ]
    select a b = delay swap ⧁ select b a ⦂ Ⓔ ((A ⨁ B) ⨁ (A ⨂ B)) := by
  eq_step [select_comm]
example : [a : Ⓔ A, b : Ⓔ B, c : Ⓔ C] ⊢[Δ]
    select (select a b) c = delay reassoc ⧁ select a (select b c) ⦂
    Ⓔ ((((A ⨁ B) ⨁ (A ⨂ B)) ⨁ C) ⨁ (((A ⨁ B) ⨁ (A ⨂ B)) ⨂ C)) := by
  eq_step [select_assoc]

-- `tail_never`
example : [x : A] ⊢[Δ] tail (x :: never) = never ⦂ Ⓔ A.sig := by eq_step [tail_never]

-- `tail_self`
example : [xs : A.sig] ⊢[Δ] tail xs = delay (λ _ . xs) ⧁ tail xs ⦂ Ⓔ A.sig := by eq_step [tail_self]

-- `watch_map_mkSig` (a rule of owned equality) and `watch_join`
example : [f : A ⟶ B, xs : (MaybeT A).sig, q : B] ⊢[Δ]
    q :: mkSig (f ▹ watch xs) =
      q :: mkSig (watch (map (fmapMaybe f) xs)) ⦂
    B.sig := by
  eq_step [watch_map_mkSig]
example : [xs : (MaybeT (MaybeT A)).sig] ⊢[Δ]
    watch (nothing :: mkSig (watch xs)) =
      watch (map (λ m . case m of just n . n | nothing . nothing) xs) ⦂ Ⓔ A := by
  eq_step [watch_join]
-- … and `watch_map_value`, for a function to a value type
example : [f : A ⟶ NatTy, xs : (MaybeT A).sig] ⊢[Δ]
    f ▹ watch xs = watch (map (fmapMaybe f) xs) ⦂
    Ⓔ NatTy := by
  eq_step [watch_map_value]

-- `arg_letIn`
example : [f : A ⟶ B, g : A ⟶ A, u : A] ⊢[Δ] f (let y = g u in y) = let y = g u in f y ⦂ B := by
  eq_step [arg_letIn]

-- `head_sig`; `tail_sig` in the stored tail of a signal; `sig_eta`, backwards
example : [x : A, d : Ⓔ A.sig] ⊢[Δ] head (x ::{A} d) = x ⦂ A := by eq_step [head_sig]
example : [x : A, y : A, d : Ⓔ A.sig] ⊢[Δ] x ::{A} tail (y ::{A} d) = x ::{A} d ⦂ A.sig := by
  eq_step [tail_sig]
-- … under `⧁` and `select`, at either argument (`own_selectL`, derived `own_selectR`)
example : [x : A, y : A, d : Ⓔ A.sig, e : Ⓔ B, f : ((A.sig ⨁ B) ⨁ (A.sig ⨂ B)) ⟶ A.sig] ⊢[Δ]
    x ::{A} (delay f ⧁ select (tail (y ::{A} d)) e) = x ::{A} (delay f ⧁ select d e) ⦂ A.sig := by
  eq_step [tail_sig]
example : [x : A, y : A, d : Ⓔ A.sig, e : Ⓔ B, f : ((B ⨁ A.sig) ⨁ (B ⨂ A.sig)) ⟶ A.sig] ⊢[Δ]
    x ::{A} (delay f ⧁ select e (tail (y ::{A} d))) = x ::{A} (delay f ⧁ select e d) ⦂ A.sig := by
  eq_step [tail_sig]
example : [xs : A.sig] ⊢[Δ] head xs ::{A} tail xs = xs ⦂ A.sig := by eq_step [sig_eta]

-- `prod_eta`, at a variable and backwards under a function
example : [p : A ⨂ B] ⊢[Δ] p = (pr1 p, pr2 p) ⦂ A ⨂ B := by eq_step [prod_eta]
example : [p : A ⨂ B, f : (A ⨂ B) ⟶ C] ⊢[Δ] f (pr1 p, pr2 p) = f p ⦂ C := by eq_step [prod_eta]
-- … at `head ps`, read twice: dup `ω` from `head`
example : [ps : (A ⨂ B).sig] ⊢[Δ] head ps = (pr1 (head ps), pr2 (head ps)) ⦂ A ⨂ B := by
  eq_step [prod_eta]
-- … compared with the other side after normalisation (`normalizedHints`)
example : [p : A ⨂ B, u : C] ⊢[Δ] p = (pr1 (pr1 (p, u)), pr2 p) ⦂ A ⨂ B := by
  eq_step [prod_eta]

-- `unit_eta`: the payload of `nothing`, at a variable and at any term
example : [u : 𝟭] ⊢[Δ] in2 u = nothing ⦂ MaybeT A := by eq_step [unit_eta]
example : [f : A ⟶ 𝟭, x : A] ⊢[Δ] f x = unit ⦂ 𝟭 := by eq_step [unit_eta]

-- `watch_head`, at variables and at the shape of the filter unit law, under `mkSig`
example : [m : MaybeT A, m' : MaybeT A, t : Ⓔ (MaybeT A).sig] ⊢[Δ]
    watch (m :: t) = watch (m' :: t) ⦂ Ⓔ A := by eq_step [watch_head]
example : [q : A, d : Ⓔ A.sig] ⊢[Δ]
    q :: mkSig (watch (nothing :: (map (λ x . just x) ▹ d))) =
      q :: mkSig (watch (just q :: (map (λ x . just x) ▹ d))) ⦂ A.sig := by
  eq_step [watch_head]

-- `watch_just`, at a variable and at the term `q :: d` under `mkSig` (the filter unit law)
example : [xs : A.sig] ⊢[Δ] watch (map (λ a . just a) xs) = (λ s . head s) ▹ tail xs ⦂ Ⓔ A := by
  eq_step [watch_just]
example : [q : A, d : Ⓔ A.sig] ⊢[Δ]
    q :: mkSig (watch (map (λ a . just a) (q :: d))) =
      q :: mkSig ((λ s . head s) ▹ tail (q :: d)) ⦂ A.sig := by
  eq_step [watch_just]

-- `watch_nothing`, at variables and at the step of the filter zero laws, under `mkSig`
example : [m : MaybeT A, d : Ⓔ B.sig] ⊢[Δ]
    watch (m :: (map (λ _ . nothing) ▹ d)) = never ⦂ Ⓔ A := by
  eq_step [watch_nothing]
example : [d : Ⓔ A.sig] ⊢[Δ]
    mkSig (watch (nothing :: (map (λ x . nothing) ▹ d))) = never ⦂ Ⓔ A.sig := by
  eq_calc d ⊢
      mkSig (watch (nothing :: (map (λ x . nothing) ▹ d)))
    = { watch_nothing }
      mkSig never
    = { mkSig_never }
      never

-- `case_beta`, `pr_beta`
example : [x : A] ⊢[Δ] (case in1 x of in1 u . u | in2 v . v) = x ⦂ A := by eq_step [case_beta]
example : [x : A, y : B] ⊢[Δ] pr1 (x, y) = x ⦂ A := by eq_step [pr_beta]

-- `sum_eta`
example : [y : A ⨁ B, f : A ⟶ C, g : B ⟶ C, h : C ⟶ C] ⊢[Δ]
    h (case y of in1 a . f a | in2 b . g b) = case y of in1 a . h (f a) | in2 b . h (g b) ⦂ C := by
  eq_step [sum_eta]

-- `sum_eta` with a nested `case`: typing the outer branches fixes `in2 b`'s other summand
example : [e : A ⨁ B, f : A ⟶ C, g : (B ⨂ B) ⟶ C] ⊢[Δ]
    (case e of in1 a . f a | in2 b . g (b, b)) =
      case (case e of in1 a . in1 a | in2 b . in2 (b, b)) of in1 a . f a | in2 b . g b ⦂ C := by
  eq_step [sum_eta]

-- a branch variable only the right side uses: typing both sides fixes `in1 y`'s other summand
example : [y : A, c : C, f : B ⟶ C] ⊢[Δ]
    (case (case in1 y of in1 a . in1 a | in2 b . in2 b) of in1 a . c | in2 p . c) =
      case (case in1 y of in1 a . in1 a | in2 b . in2 b) of in1 a . c | in2 p . pr1 (c, f p) ⦂
    C := by
  eq_step [pr_beta]

-- an undetermined type is taken to be `𝟭`
example : [a : A] ⊢[Δ] (λ z . case z of in1 x . x | in2 p . pr2 p) (in1 a) =
    case in1 a of in1 x . x | in2 p . pr2 p ⦂ A := by
  eq_step [beta]

-- under a binder, and at two positions at once
example : [f : A ⟶ A] ⊢[Δ] λ y . ((λ z . z) f) ((λ z . z) y) = λ y . f y ⦂ A ⟶ A := by
  eq_step [beta]

-- nested redexes are one step: both sides are normalised
example : [f : A ⟶ A, y : A] ⊢[Δ] (λ z . z) (f ((λ z . z) y)) = f y ⦂ A := by
  eq_calc f y ⊢
      (λ z . z) (f ((λ z . z) y))
    = { beta }
      f y

-- β at an argument that may allocate, used twice: fails
/--
error: cannot justify
  (λ x . (x, x)) (f y)
=
  (f y, f y)
• Equality.EqJ.beta matches, but
  the term
    f y
  of dup 1 may not replace a variable of usage ω
-/
#guard_msgs (error) in
example : [f : A ⟶ A, y : A] ⊢[Δ] (λ z . (z, z)) (f y) = (f y, f y) ⦂ A ⨂ A := by
  eq_calc f y ⊢
      (λ z . (z, z)) (f y)
    = { beta }
      (f y, f y)
-- at a value type it may be duplicated (`beta_value`)
example : [f : A ⟶ NatTy, y : A] ⊢[Δ] (λ z . (z, z)) (f y) = (f y, f y) ⦂ NatTy ⨂ NatTy := by
  eq_calc f y ⊢
      (λ z . (z, z)) (f y)
    = { beta }
      (f y, f y)
-- the rule itself as a hint (`NowOnly` proved from the usage)
example : [f : A ⟶ NatTy, y : A] ⊢[Δ] (λ z . (z, z)) (f y) = (f y, f y) ⦂ NatTy ⨂ NatTy := by
  eq_step [beta_value]
example : [f : A ⟶ BoolT, y : A] ⊢[Δ]
    case in1 (f y) of in1 b . (b, b) | in2 c . (f y, c) = (f y, f y) ⦂ BoolT ⨂ BoolT := by
  eq_step [case_beta]
-- … and a lemma's data-type variable instantiated by a term used now (`Term.dupAt`)
example (h : [x : NatTy] ⊢[Δ] (λ z . (z, z)) x = (x, x) ⦂ NatTy ⨂ NatTy) :
    [f : A ⟶ NatTy, y : A] ⊢[Δ] (λ z . (z, z)) (f y) = (f y, f y) ⦂ NatTy ⨂ NatTy := by
  eq_step [h]
-- a repeatable term may be duplicated
example : [xs : A.sig] ⊢[Δ] (λ z . (z, z)) (head xs) = (head xs, head xs) ⦂ A ⨂ A := by
  eq_step [beta]
-- repeatable but not stable: `tail`, `⧁`, `select`, …
example : [xss : A.sig.sig] ⊢[Δ] (λ z . (z, z)) (tail (head xss)) =
    (tail (head xss), tail (head xss)) ⦂ Ⓔ A.sig ⨂ Ⓔ A.sig := by
  eq_step [beta]
example : [f : A.sig ⟶ B, xss : A.sig.sig, p : Ⓔ C ⨂ 𝟭] ⊢[Δ]
    (λ z . (z, z)) (select (delay f ⧁ tail (head xss)) (pr1 p)) =
    (select (delay f ⧁ tail (head xss)) (pr1 p), select (delay f ⧁ tail (head xss)) (pr1 p)) ⦂
    Ⓔ ((B ⨁ C) ⨁ (B ⨂ C)) ⨂ Ⓔ ((B ⨁ C) ⨁ (B ⨂ C)) := by
  eq_step [beta]
-- … `⊛` at delayed computations that are no `delay`s …
example : [f : Ⓐ (A ⟶ B), y : Ⓐ A] ⊢[Δ] (λ z . (z, z)) (f ⊛ y) = (f ⊛ y, f ⊛ y) ⦂
    Ⓐ B ⨂ Ⓐ B := by
  eq_step [beta]
-- … a `case` whose scrutinee and branches are repeatable …
example : [c : A, xs : (A ⨁ B).sig] ⊢[Δ]
    (λ z . (z, z)) (case head xs of in1 a . a | in2 b . c) =
    (case head xs of in1 a . a | in2 b . c, case head xs of in1 a . a | in2 b . c) ⦂ A ⨂ A := by
  eq_step [beta]
-- … and a `fix` with a repeatable body
example : [xs : A.sig] ⊢[Δ] (λ z . (z, z)) (fix r . head xs) =
    (fix r . head xs, fix r . head xs) ⦂ A ⨂ A := by
  eq_step [beta]
-- … a fold with a repeatable step, at a result type that is no value type …
example : [xs : ListTy NatTy.sig] ⊢[Δ]
    (λ z . (z, z)) (recur {𝟭 ⨁ (NatTy.sig ⨂ α₀)} {NatTy.sig} (p .
      case p of in1 u . zero ::{NatTy} never | in2 q . head (pr1 q) ::{NatTy} never) xs) =
    (recur {𝟭 ⨁ (NatTy.sig ⨂ α₀)} {NatTy.sig} (p .
      case p of in1 u . zero ::{NatTy} never | in2 q . head (pr1 q) ::{NatTy} never) xs,
     recur {𝟭 ⨁ (NatTy.sig ⨂ α₀)} {NatTy.sig} (p .
      case p of in1 u . zero ::{NatTy} never | in2 q . head (pr1 q) ::{NatTy} never) xs) ⦂
    NatTy.sig ⨂ NatTy.sig := by
  eq_step [beta]
-- … and to a function
example : [xs : ListTy NatTy] ⊢[Δ]
    (λ z . (z, z)) (recur {𝟭 ⨁ (NatTy ⨂ α₀)} {NatTy ⟶ NatTy} (p . λ n . n) xs) =
    (recur {𝟭 ⨁ (NatTy ⨂ α₀)} {NatTy ⟶ NatTy} (p . λ n . n) xs,
     recur {𝟭 ⨁ (NatTy ⨂ α₀)} {NatTy ⟶ NatTy} (p . λ n . n) xs) ⦂
    (NatTy ⟶ NatTy) ⨂ (NatTy ⟶ NatTy) := by
  eq_step [beta]
-- a repeatable argument in a fold step over a strongly polynomial functor
example : [xs : ListTy NatTy, fs : (NatTy ⟶ NatTy).sig] ⊢[Δ]
    (λ f . recur {𝟭 ⨁ (NatTy ⨂ α₀)} {NatTy} (p .
      case p of in1 u . zero | in2 q . f (pr2 (pr2 q))) xs) (head fs) =
    recur {𝟭 ⨁ (NatTy ⨂ α₀)} {NatTy} (p .
      case p of in1 u . zero | in2 q . (head fs) (pr2 (pr2 q))) xs ⦂ NatTy := by
  eq_step [beta]
-- … but not where `fmap` builds a closure that may apply it later
/--
error: cannot justify
  let x = head fs in recur {𝟭 ⨁ 𝟭 ⟶ α₀} {𝟭} (y . case y of in1 z . x z | in2 z . pr2 (z unit)) xs
=
  recur {𝟭 ⨁ 𝟭 ⟶ α₀} {𝟭} (x . case x of in1 y . (head fs) y | in2 y . pr2 (y unit)) xs
• Equality.EqJ.beta matches, but
  the term
    head fs
  of dup ω may not replace a variable of usage Ω
-/
#guard_msgs (error) in
example : [xs : μ (𝟭 ⨁ (𝟭 ⟶ α₀)), fs : (𝟭 ⟶ 𝟭).sig] ⊢[Δ]
    (λ f . recur {𝟭 ⨁ (𝟭 ⟶ α₀)} {𝟭} (p . case p of in1 u . f u | in2 g . pr2 (g unit)) xs)
      (head fs) =
    recur {𝟭 ⨁ (𝟭 ⟶ α₀)} {𝟭} (p . case p of in1 u . (head fs) u | in2 g . pr2 (g unit)) xs ⦂
    𝟭 := by
  eq_step [beta]
-- a fold over a functor with an open `Sig` copies signals: not duplicated …
/--
error: cannot justify
  (λ x . (x, x)) (recur {𝟭 ⨁ α₀.sig} {𝟭 ⟶ 𝟭} (x . λ y . y) xs)
=
  (recur {𝟭 ⨁ α₀.sig} {𝟭 ⟶ 𝟭} (x . λ y . y) xs, recur {𝟭 ⨁ α₀.sig} {𝟭 ⟶ 𝟭} (x . λ y . y) xs)
• Equality.EqJ.beta matches, but
  the term
    recur {𝟭 ⨁ α₀.sig} {𝟭 ⟶ 𝟭} (x . λ y . y) xs
  of dup 1 may not replace a variable of usage ω
-/
#guard_msgs (error) in
example : [xs : μ (𝟭 ⨁ Typ.sig α₀)] ⊢[Δ]
    (λ z . (z, z)) (recur {𝟭 ⨁ Typ.sig α₀} {𝟭 ⟶ 𝟭} (p . λ u . u) xs) =
    (recur {𝟭 ⨁ Typ.sig α₀} {𝟭 ⟶ 𝟭} (p . λ u . u) xs,
     recur {𝟭 ⨁ Typ.sig α₀} {𝟭 ⟶ 𝟭} (p . λ u . u) xs) ⦂ (𝟭 ⟶ 𝟭) ⨂ (𝟭 ⟶ 𝟭) := by
  eq_step [beta]
-- … except at a value type
example : [xs : μ (𝟭 ⨁ Typ.sig α₀)] ⊢[Δ]
    (λ z . (z, z)) (recur {𝟭 ⨁ Typ.sig α₀} {NatTy} (p . zero) xs) =
    (recur {𝟭 ⨁ Typ.sig α₀} {NatTy} (p . zero) xs,
     recur {𝟭 ⨁ Typ.sig α₀} {NatTy} (p . zero) xs) ⦂ NatTy ⨂ NatTy := by
  eq_step [beta]
-- … and applications of spelled-out functions: a `λ`, `▹`, `mkSig`
example : [x : A, xs : B.sig] ⊢[Δ] (λ z . (z, z)) ((λ a b . (a, b)) x (head xs)) =
    ((λ a b . (a, b)) x (head xs), (λ a b . (a, b)) x (head xs)) ⦂ (A ⨂ B) ⨂ (A ⨂ B) := by
  eq_step [beta]
example : [h : A ⟶ B, d : Ⓔ A] ⊢[Δ] (λ z . (z, z)) (h ▹ d) = (h ▹ d, h ▹ d) ⦂ Ⓔ B ⨂ Ⓔ B := by
  eq_step [beta]
example : [d : Ⓔ A] ⊢[Δ] (λ z . (z, z)) (mkSig d) = (mkSig d, mkSig d) ⦂
    Ⓔ A.sig ⨂ Ⓔ A.sig := by
  eq_step [beta]
-- a partially applied combinator allocates nothing: `map f`
example : [f : A ⟶ B] ⊢[Δ] (λ z . (z, z)) (map f) = (map f, map f) ⦂
    (A.sig ⟶ B.sig) ⨂ (A.sig ⟶ B.sig) := by
  eq_step [beta]
-- fully applied it allocates a signal
/--
error: cannot justify
  (λ x . (x, x)) (map {B} f xs)
=
  (map {B} f xs, map {B} f xs)
• Equality.EqJ.beta matches, but
  the term
    map {B} f xs
  of dup 1 may not replace a variable of usage ω
-/
#guard_msgs (error) in
example : [f : A ⟶ B, xs : A.sig] ⊢[Δ] (λ z . (z, z)) (map f xs) = (map f xs, map f xs) ⦂
    B.sig ⨂ B.sig := by
  eq_step [beta]
-- an allocated signal is not repeatable: each copy would advance its stored tail
/--
error: cannot justify
  (λ y . (y, y)) (x ::{A} d)
=
  (x ::{A} d, x ::{A} d)
• Equality.EqJ.beta matches, but
  the term
    x ::{A} d
  of dup 1 may not replace a variable of usage ω
-/
#guard_msgs (error) in
example : [x : A, d : Ⓔ A.sig] ⊢[Δ] (λ z . (z, z)) (x ::{A} d) = (x ::{A} d, x ::{A} d) ⦂
    A.sig ⨂ A.sig := by
  eq_step [beta]
-- `x :: never` has its head's duplicability: with a repeatable head it is duplicated now …
example : [xs : A.sig] ⊢[Δ] (λ z . (z, z)) (head xs :: never) =
    (head xs :: never, head xs :: never) ⦂ A.sig ⨂ A.sig := by
  eq_step [beta]
-- … but not moved under a `delay` …
/--
error: cannot justify
  (λ x . delay x) (head xs ::{A} never)
=
  delay (head xs ::{A} never)
• Equality.EqJ.beta matches, but
  the term
    head xs ::{A} never
  of dup ω may not replace a variable of usage Ω
-/
#guard_msgs (error) in
example : [xs : A.sig] ⊢[Δ] (λ z . delay z) (head xs :: never) = delay (head xs :: never) ⦂
    Ⓐ A.sig := by
  eq_step [beta]
-- … and with an allocating head not duplicated at all
/--
error: cannot justify
  (λ y . (y, y)) (f x ::{A} never)
=
  (f x ::{A} never, f x ::{A} never)
• Equality.EqJ.beta matches, but
  the term
    f x ::{A} never
  of dup 1 may not replace a variable of usage ω
-/
#guard_msgs (error) in
example : [f : A ⟶ A, x : A] ⊢[Δ] (λ z . (z, z)) (f x :: never) =
    (f x :: never, f x :: never) ⦂ A.sig ⨂ A.sig := by
  eq_step [beta]
-- the same for such signals below the root: in a pair, used twice now …
example : [x : A, y : B] ⊢[Δ] (λ z . (z, z)) (x :: never, y) =
    ((x :: never, y), (x :: never, y)) ⦂ (A.sig ⨂ B) ⨂ (A.sig ⨂ B) := by
  eq_step [beta]
-- … and later
example : [x : A, y : B] ⊢[Δ] (λ z . delay z) (x :: never, y) =
    delay (x :: never, y) ⦂ Ⓐ (A.sig ⨂ B) := by
  eq_step [beta]
-- in an injection, used under a `λ`
example : [x : A] ⊢[Δ] (λ z . λ y . z) (in1 (x :: never)) =
    λ y . in1 (x :: never) ⦂ B ⟶ (A.sig ⨁ C) := by
  eq_step [beta]
-- in the head of a signal that is never updated
example : [x : A] ⊢[Δ] (λ z . delay z) ((x :: never) :: never) =
    delay ((x :: never) :: never) ⦂ Ⓐ A.sig.sig := by
  eq_step [beta]
-- under the formers of events
example : [x : A, e : Ⓔ B] ⊢[Δ] (λ z . delay z) (select (tail (x :: never)) e) =
    delay (select (tail (x :: never)) e) ⦂ Ⓐ (Ⓔ ((A.sig ⨁ B) ⨁ (A.sig ⨂ B))) := by
  eq_step [beta]
-- in the result of a function of two arguments that the term spells out
example : [xs : A.sig, y : B] ⊢[Δ]
    (λ z . (z, z)) ((λ a c . (a :: never, c)) (head xs) y) =
    ((λ a c . (a :: never, c)) (head xs) y, (λ a c . (a :: never, c)) (head xs) y) ⦂
      (A.sig ⨂ B) ⨂ (A.sig ⨂ B) := by
  eq_step [beta]
-- in the body of a `let`
example : [xs : A.sig] ⊢[Δ]
    (λ x . (x, x)) (let y = head xs in (y :: never, λ z . y)) =
    ((let y = head xs in (y :: never, λ z . y)), (let y = head xs in (y :: never, λ z . y))) ⦂
    (A.sig ⨂ (B ⟶ A)) ⨂ (A.sig ⨂ (B ⟶ A)) := by
  eq_step [beta]
-- in the branches of a `case`
example : [xs : (A ⨁ A).sig] ⊢[Δ]
    (λ z . (z, z)) (case head xs of in1 a . a :: never | in2 b . b :: never) =
    (case head xs of in1 a . a :: never | in2 b . b :: never,
      case head xs of in1 a . a :: never | in2 b . b :: never) ⦂ A.sig ⨂ A.sig := by
  eq_step [beta]
-- … but such a pair with a repeatable head is not moved under a `delay` …
/--
error: cannot justify
  (λ x . delay x) (head xs ::{A} never, y)
=
  delay (head xs ::{A} never, y)
• Equality.EqJ.beta matches, but
  the term
    (head xs ::{A} never, y)
  of dup ω may not replace a variable of usage Ω
-/
#guard_msgs (error) in
example : [xs : A.sig, y : B] ⊢[Δ] (λ z . delay z) (head xs :: never, y) =
    delay (head xs :: never, y) ⦂ Ⓐ (A.sig ⨂ B) := by
  eq_step [beta]
-- … and one with an allocating head is not duplicated
/--
error: cannot justify
  (λ z . (z, z)) (f x ::{A} never, y)
=
  ((f x ::{A} never, y), f x ::{A} never, y)
• Equality.EqJ.beta matches, but
  the term
    (f x ::{A} never, y)
  of dup 1 may not replace a variable of usage ω
-/
#guard_msgs (error) in
example : [f : A ⟶ A, x : A, y : B] ⊢[Δ] (λ z . (z, z)) (f x :: never, y) =
    ((f x :: never, y), (f x :: never, y)) ⦂ (A.sig ⨂ B) ⨂ (A.sig ⨂ B) := by
  eq_step [beta]
-- spelled-out functions applied to stable arguments are stable: under a `delay` …
example : [x : A] ⊢[Δ] (λ z . delay z) ((λ a . (a, a)) x) =
    delay ((λ a . (a, a)) x) ⦂ Ⓐ (A ⨂ A) := by
  eq_step [beta]
-- … and under a `λ`, also partially applied …
example : [x : A] ⊢[Δ] (λ z . λ y . z) ((λ a b . (a, b)) x) =
    λ y . (λ a b . (a, b)) x ⦂ C ⟶ (B ⟶ A ⨂ B) := by
  eq_step [beta]
-- … but not with a repeatable argument
/--
error: cannot justify
  (λ x . delay x) (let x = head xs in (x, x))
=
  delay (let x = head xs in (x, x))
• Equality.EqJ.beta matches, but
  the term
    let x = head xs in (x, x)
  of dup ω may not replace a variable of usage Ω
-/
#guard_msgs (error) in
example : [xs : A.sig] ⊢[Δ] (λ z . delay z) ((λ a . (a, a)) (head xs)) =
    delay ((λ a . (a, a)) (head xs)) ⦂ Ⓐ (A ⨂ A) := by
  eq_step [beta]
-- … nor a fixed point whose body is repeatable
/--
error: cannot justify
  (λ x . delay x) (fix r . head xs)
=
  delay (fix r . head xs)
• Equality.EqJ.beta matches, but
  the term
    fix r . head xs
  of dup ω may not replace a variable of usage Ω
-/
#guard_msgs (error) in
example : [xs : A.sig] ⊢[Δ] (λ z . delay z) (fix r . head xs) = delay (fix r . head xs) ⦂
    Ⓐ A := by
  eq_step [beta]
-- … nor a `case` of the head of a signal
/--
error: cannot justify
  (λ x . delay x) (case head xs of in1 x . in2 x | in2 x . in1 x)
=
  delay (case head xs of in1 x . in2 x | in2 x . in1 x)
• Equality.EqJ.beta matches, but
  the term
    case head xs of in1 x . in2 x | in2 x . in1 x
  of dup ω may not replace a variable of usage Ω
-/
#guard_msgs (error) in
example : [xs : (A ⨁ B).sig] ⊢[Δ]
    (λ z . delay z) (case head xs of in1 a . in2 a | in2 b . in1 b) =
    delay (case head xs of in1 a . in2 a | in2 b . in1 b) ⦂ Ⓐ (B ⨁ A) := by
  eq_step [beta]

-- under a `delay`: a hypothesis
example (h : [x : A] ⊢[Δ] (λ y . y) x = x ⦂ A) :
    [x : A] ⊢[Δ] delay ((λ y . y) x) = delay x ⦂ Ⓐ A := by
  eq_step [h]
-- under one more binder: the hypothesis is instantiated
example (h : [x : A] ⊢[Δ] (λ y . y) x = x ⦂ A) :
    [x : A] ⊢[Δ] λ z . delay ((λ y . y) x) = λ z . delay x ⦂ B ⟶ Ⓐ A := by
  eq_step [h]

-- a hint that is a field of a hypothesis
example (h : [x : A] ⊢[Δ] x = (λ y . y) x ⦂ A) :
    [x : A] ⊢[Δ] (λ y . y) x = x ⦂ A := by
  eq_step [h.sym]

-- a lemma instantiated under a binder by a non-stable term (`EqJ.instantiate`)
example : [g : A ⟶ B, xs : A.sig] ⊢[Δ]
    λ y . head (map {B} g (head xs ::{A} tail xs)) =
    λ y . head (g (head (head xs ::{A} tail xs)) ::{B}
      (delay (map {B} g) ⧁ tail (head xs ::{A} tail xs))) ⦂ 𝟭 ⟶ B := by
  eq_step [unfold map]

-- … and by `x :: never` (dup `Ω`) for a variable used under a `λ`
example : [x : A, ys : B.sig] ⊢[Δ]
    sample (x :: never) ys = map (λ y . (head (x :: never), y)) ys ⦂ (A ⨂ B).sig := by
  eq_step [unfold sample]

/-! ### The rules with `▹` -/

-- at variables…
example : [d : Ⓔ A] ⊢[Δ] (λ y . y) ▹ d = d ⦂ Ⓔ A := by eq_step [fmapE_id]
example : [f : B ⟶ C, g : A ⟶ B, d : Ⓔ A] ⊢[Δ] f ▹ (g ▹ d) = comp f g ▹ d ⦂ Ⓔ C := by
  eq_step [fmapE_comp]
example : [t : Ⓔ B] ⊢[Δ] select never t = (λ x . right x) ▹ t ⦂ Ⓔ ((A ⨁ B) ⨁ (A ⨂ B)) := by
  eq_step [select_neverL_fmapE]
example : [t : Ⓔ A] ⊢[Δ] select t never = (λ x . left x) ▹ t ⦂ Ⓔ ((A ⨁ B) ⨁ (A ⨂ B)) := by
  eq_step [select_neverR_fmapE]
example : [f : (A ⨁ A) ⟶ C, g : A ⟶ C, d : Ⓔ A] ⊢[Δ]
    (λ y . case y of in1 e . f e | in2 p . g (pr1 p)) ▹ select d d = g ▹ d ⦂ Ⓔ C := by
  eq_step [select_diag_fst_fmapE]
example : [a : Ⓔ A, b : Ⓔ B] ⊢[Δ]
    select a b = (λ y . case y of in1 e . in1 (case e of in1 x . in2 x | in2 x . in1 x)
      | in2 p . both (pr2 p) (pr1 p)) ▹ select b a ⦂ Ⓔ ((A ⨁ B) ⨁ (A ⨂ B)) := by
  eq_step [select_comm_fmapE]
example : [a : Ⓔ A, b : Ⓔ B, c : Ⓔ C] ⊢[Δ]
    select (select a b) c = reassoc ▹ select a (select b c) ⦂
    Ⓔ ((((A ⨁ B) ⨁ (A ⨂ B)) ⨁ C) ⨁ (((A ⨁ B) ⨁ (A ⨂ B)) ⨂ C)) := by
  eq_step [select_assoc_fmapE]
example : [xs : A.sig] ⊢[Δ] tail xs = xs @ tail xs ⦂ Ⓔ A.sig := by eq_step [tail_self_atOp]

-- …and at non-variable terms used at most once, now, on both sides
example : [f : B ⟶ C, g : A ⟶ B, xs : A.sig] ⊢[Δ]
    map f ▹ (map g ▹ tail xs) = comp (map f) (map g) ▹ tail xs ⦂ Ⓔ C.sig := by
  eq_step [fmapE_comp]
example : [f : A ⟶ B, xs : A.sig, ys : A.sig] ⊢[Δ]
    select (map f ▹ tail xs) (map f ▹ tail ys) =
      sel (map f) (map f) ▹ select (tail xs) (tail ys) ⦂
    Ⓔ ((B.sig ⨁ B.sig) ⨁ (B.sig ⨂ B.sig)) := by
  eq_step [select_fmapE]
-- a variable used twice only by a repeatable term
example : [xs : A.sig, ys : A.sig.sig] ⊢[Δ]
    select (tail (head ys)) (tail (head ys)) = (λ x . both x x) ▹ tail (head ys) ⦂
    Ⓔ ((A.sig ⨁ A.sig) ⨁ (A.sig ⨂ A.sig)) := by
  eq_step [select_diag_tail_fmapE]
-- … or by an application of a spelled-out function, such as `▹`
example : [f : (B ⨁ B) ⟶ C, g : B ⟶ C, h : A ⟶ B, d : Ⓔ A] ⊢[Δ]
    (λ y . case y of in1 e . f e | in2 p . g (pr1 p)) ▹ select (h ▹ d) (h ▹ d) = g ▹ (h ▹ d) ⦂
    Ⓔ C := by
  eq_step [select_diag_fst_fmapE]
-- … but not by a call of an opaque function
/--
error: cannot justify
  fmapE (λ x . case x of in1 y . f y | in2 y . g (pr1 y)) (select (k unit) (k unit))
=
  fmapE g (k unit)
• select_diag_fst_fmapE matches, but
  the term
    k unit
  of dup 1 may not replace a variable of usage ω
-/
#guard_msgs (error) in
example : [f : (B ⨁ B) ⟶ C, g : B ⟶ C, k : 𝟭 ⟶ Ⓔ B] ⊢[Δ]
    (λ y . case y of in1 e . f e | in2 p . g (pr1 p)) ▹ select (k unit) (k unit) = g ▹ k unit ⦂
    Ⓔ C := by
  eq_step [select_diag_fst_fmapE]
example : [f : A ⟶ B, x : MaybeT A, d : Ⓔ (MaybeT A).sig, q : B] ⊢[Δ]
    q :: mkSig (f ▹ watch (x :: d)) =
      q :: mkSig (watch (map (fmapMaybe f) (x :: d))) ⦂
    B.sig := by
  eq_step [watch_fmap_mkSig_st]
example : [f : A ⟶ B, x : MaybeT A, d : Ⓔ (MaybeT A).sig] ⊢[Δ]
    mkSig (f ▹ watch (x :: d)) ≗
      mkSig (watch (map (fmapMaybe f) (x :: d))) ⦂
    Ⓔ B.sig := by
  eq_calc f x d ⊢
      mkSig (f ▹ watch (x :: d))
    ≗ { watch_fmap_mkSig_st }
      mkSig (watch (map (fmapMaybe f) (x :: d)))
example : [f : A ⟶ BoolT, x : MaybeT A, d : Ⓔ (MaybeT A).sig] ⊢[Δ]
    f ▹ watch (x :: d) =
      watch (map (fmapMaybe f) (x :: d)) ⦂ Ⓔ BoolT := by
  eq_step [watch_fmap]
example : [x : MaybeT (MaybeT A), d : Ⓔ (MaybeT (MaybeT A)).sig] ⊢[Δ]
    watch (nothing :: mkSig (watch (x :: d))) =
      watch (map (λ m . case m of just n . n | nothing . nothing) (x :: d)) ⦂ Ⓔ A := by
  eq_step [watch_watch]
-- a non-duplicable term is `let`-bound around the instance (`EqJ.instantiate_let`)
example : [x : A, d : Ⓔ A.sig] ⊢[Δ]
    tail (x :: d) = (λ s . s @ tail s) (x :: d) ⦂ Ⓔ A.sig := by
  eq_step [tail_self_atOp]

/-! ### Unfolding a combinator -/

-- the generated unfolding lemma of `map`
example : [f : A ⟶ B, s : A.sig] ⊢[Δ] map f s = f (head s) :: (delay (map f) ⧁ tail s) ⦂ B.sig :=
  map_unfold₂ hA hB

-- an unfolding lemma's instance, normalised
example : [xs : A.sig] ⊢[Δ] map (λ x . x) xs = head xs :: (delay (map (λ x . x)) ⧁ tail xs) ⦂ A.sig := by
  eq_step [unfold map]

/-! ### Lazy unfolding -/

-- η for `map h`: both sides unfold to the same `λ`
example : [h : A ⟶ B] ⊢[Δ] λ y . map h y = map h ⦂ A.sig ⟶ B.sig := by
  eq_step [unfold map]

-- `▹` unfolds at a stable function such as `map f`, so no η-expansion is needed
example : [f : A ⟶ B, d : Ⓔ A.sig] ⊢[Δ] map f ▹ d = delay (map f) ⧁ d ⦂ Ⓔ B.sig := by
  eq_step [unfold fmapE]

-- an unfolding under `head`, and `head_sig` after it
example : [f : A ⟶ B, xs : A.sig] ⊢[Δ] head (map f xs) = f (head xs) ⦂ B := by
  eq_step [unfold map]

-- `scan` at a non-stable signal: unfolding for fewer arguments, then `beta` in the `let`
example : [f : A ⟶ A ⟶ A, b : A, x : A, d : Ⓔ A.sig] ⊢[Δ]
    scan f b (x :: d) = let b' = f b x in b' :: (delay (scan f b') ⧁ tail (x :: d)) ⦂ A.sig := by
  eq_step [unfold scan]

-- `const`, no fixed point, unfolded by δ
example : [x : A] ⊢[Δ] const x = x :: never ⦂ A.sig := by
  eq_step [unfold const]

-- each side unfolds `map` once, so this fails
/--
error: cannot justify
  map {B} f
=
  map {B} g
• Equality.map_unfold₁ matches, but gives
  λ x . f (head x) ::{B} delay (map {B} f) ⧁ tail x
• Equality.map_unfold₁ (backwards) matches, but gives
  λ x . g (head x) ::{B} delay (map {B} g) ⧁ tail x
-/
#guard_msgs (error) in
example : [f : A ⟶ B, g : A ⟶ B] ⊢[Δ] map f = map g ⦂ A.sig ⟶ B.sig := by
  eq_calc f g ⊢
      map f
    = { unfold map }
      map g

/-! ### Calculations -/

example : [f : A ⟶ A, x : A] ⊢[Δ] (λ y . f y) ((λ z . z) x) = f x ⦂ A := by
  eq_calc f x ⊢ with I := λ z . z
      (λ y . f y) (I x)
    = { beta }
      f (I x)
    = { beta }
      f x

-- a step proved by a tactic
example : [x : A] ⊢[Δ] (λ y . y) x = x ⦂ A := by
  eq_calc x ⊢
      (λ y . y) x
    = { by eq_step [beta] }
      x

-- a context ending in an unknown one: its variables have no names
example {Γ} : ([A] ++ Γ) ⊢[Δ] [rz| x ⊢ (λ y . y) x] = [rz| x ⊢ x] ⦂ A := by
  eq_calc x ⊢
      (λ y . y) x
    = { beta }
      x

/-! ### Owned-equality calculations -/

-- a rule of owned equality where the two sides differ
example : [x : A, t : Ⓔ A.sig, g : A.sig ⟶ B] ⊢[Δ]
    delay g ⧁ tail (x :: t) ≗ delay g ⧁ t ⦂ Ⓔ B := by
  eq_calc x t g ⊢
      delay g ⧁ tail (x :: t)
    ≗ { tail_sig }
      delay g ⧁ t
example : [x : A, t : Ⓔ A.sig, u : Ⓔ B] ⊢[Δ]
    (λ y . select (tail (x :: y)) u) t ≗ (λ y . select y u) t ⦂
    Ⓔ ((A.sig ⨁ B) ⨁ (A.sig ⨂ B)) := by
  eq_calc x t u ⊢
      (λ y . select (tail (x :: y)) u) t
    ≗ { tail_sig }
      (λ y . select y u) t
-- equations and owned links in one chain, and a lemma backwards
example : [x : A, t : Ⓔ A.sig] ⊢[Δ]
    (λ s . s) ▹ t ≗ tail (x :: t) ⦂ Ⓔ A.sig := by
  eq_calc x t ⊢
      (λ s . s) ▹ t
    = { fmapE_id }
      t
    ≗ { tail_sig }
      tail (x :: t)
-- through every result position: the body of a `λ` …
example : [x : A, t : Ⓔ A.sig] ⊢[Δ] (λ y . tail (x :: t)) ≗ (λ y . t) ⦂ B ⟶ Ⓔ A.sig := by
  eq_calc x t ⊢
      λ y . tail (x :: t)
    ≗ { tail_sig }
      λ y . t
-- … a component of a pair (the other closes by `own_refl`) …
example : [x : A, t : Ⓔ A.sig, u : Ⓔ C] ⊢[Δ] (tail (x :: t), u) ≗ (t, u) ⦂ Ⓔ A.sig ⨂ Ⓔ C := by
  eq_calc x t u ⊢
      (tail (x :: t), u)
    ≗ { tail_sig }
      (t, u)
-- … a projection …
example : [x : A, t : Ⓔ A.sig, u : C] ⊢[Δ] pr1 (tail (x :: t), u) ≗ pr1 (t, u) ⦂ Ⓔ A.sig := by
  eq_calc x t u ⊢
      pr1 (tail (x :: t), u)
    ≗ { tail_sig }
      pr1 (t, u)
-- … an injection …
example : [x : A, t : Ⓔ A.sig] ⊢[Δ] in1 (tail (x :: t)) ≗ in1 t ⦂ Ⓔ A.sig ⨁ C := by
  eq_calc x t ⊢
      in1 (tail (x :: t))
    ≗ { tail_sig }
      in1 t
-- … a branch of `case` …
example : [x : A, t : Ⓔ A.sig, w : B ⨁ C] ⊢[Δ]
    case w of in1 a . tail (x :: t) | in2 b . t ≗ case w of in1 a . t | in2 b . t ⦂ Ⓔ A.sig := by
  eq_calc x t w ⊢
      case w of in1 a . tail (x :: t) | in2 b . t
    ≗ { tail_sig }
      case w of in1 a . t | in2 b . t
-- … the function of an application, from a hypothesis, …
example (h : [f : A ⟶ Ⓔ B, g : A ⟶ Ⓔ B] ⊢[Δ] f ≗ g ⦂ A ⟶ Ⓔ B) :
    [f : A ⟶ Ⓔ B, g : A ⟶ Ⓔ B, u : A] ⊢[Δ] f u ≗ g u ⦂ Ⓔ B := by
  eq_calc f g u ⊢
      f u
    ≗ { h }
      g u
-- … the body of a `delay` (later, `own_delay`) …
example : [x : A, t : Ⓔ A.sig] ⊢[Δ] delay (tail (x :: t)) ≗ delay t ⦂ Ⓐ (Ⓔ A.sig) := by
  eq_calc x t ⊢
      delay (tail (x :: t))
    ≗ { tail_sig }
      delay t
-- … the function of `⊛` …
example : [x : A, t : Ⓔ A.sig, u : Ⓐ C] ⊢[Δ]
    delay (λ y . tail (x :: t)) ⊛ u ≗ delay (λ y . t) ⊛ u ⦂ Ⓐ (Ⓔ A.sig) := by
  eq_calc x t u ⊢
      delay (λ y . tail (x :: t)) ⊛ u
    ≗ { tail_sig }
      delay (λ y . t) ⊛ u
-- … and the payload of `cons`, also of a recursive type
example : [x : 𝟭, t : Ⓔ (Typ.sig 𝟭)] ⊢[Δ]
    cons {Ⓔ (Typ.sig 𝟭)} (tail (x :: t)) ≗ cons {Ⓔ (Typ.sig 𝟭)} t ⦂ μ (Ⓔ (Typ.sig 𝟭)) := by
  eq_calc x t ⊢
      cons {Ⓔ (Typ.sig 𝟭)} (tail (x :: t))
    ≗ { tail_sig }
      cons {Ⓔ (Typ.sig 𝟭)} t
example : [x : 𝟭, t : Ⓔ (Typ.sig 𝟭), l : μ (𝟭 ⨁ (Ⓔ (Typ.sig 𝟭) ⨂ α₀))] ⊢[Δ]
    cons {𝟭 ⨁ (Ⓔ (Typ.sig 𝟭) ⨂ α₀)} (in2 (tail (x :: t), l)) ≗
      cons {𝟭 ⨁ (Ⓔ (Typ.sig 𝟭) ⨂ α₀)} (in2 (t, l)) ⦂ μ (𝟭 ⨁ (Ⓔ (Typ.sig 𝟭) ⨂ α₀)) := by
  eq_calc x t l ⊢
      cons {𝟭 ⨁ (Ⓔ (Typ.sig 𝟭) ⨂ α₀)} (in2 (tail (x :: t), l))
    ≗ { tail_sig }
      cons {𝟭 ⨁ (Ⓔ (Typ.sig 𝟭) ⨂ α₀)} (in2 (t, l))
-- … the head of `::`, also with the tail differing, and nested …
example : [x : A, t : Ⓔ A.sig, u : Ⓔ (Ⓔ A.sig).sig] ⊢[Δ]
    tail (x :: t) :: u ≗ t :: u ⦂ (Ⓔ A.sig).sig := by
  eq_calc x t u ⊢
      tail (x :: t) :: u
    ≗ { tail_sig }
      t :: u
example : [x : A, t : Ⓔ A.sig, y : Ⓔ A.sig, v : Ⓔ (Ⓔ A.sig).sig] ⊢[Δ]
    tail (x :: t) :: tail (y :: v) ≗ t :: v ⦂ (Ⓔ A.sig).sig := by
  eq_calc x t y v ⊢
      tail (x :: t) :: tail (y :: v)
    ≗ { tail_sig }
      t :: v
example : [x : A, t : Ⓔ A.sig, u : Ⓔ (Ⓔ A.sig).sig, w : Ⓔ (Ⓔ A.sig).sig.sig] ⊢[Δ]
    (tail (x :: t) :: u) :: w ≗ (t :: u) :: w ⦂ (Ⓔ A.sig).sig.sig := by
  eq_calc x t u w ⊢
      (tail (x :: t) :: u) :: w
    ≗ { tail_sig }
      (t :: u) :: w
-- … but not as an equation
/--
error: cannot justify
  tail (x ::{A} t)
=
  t
no hint applies there
-/
#guard_msgs (error) in
example : [x : A, t : Ⓔ A.sig, u : Ⓔ (Ⓔ A.sig).sig] ⊢[Δ]
    tail (x :: t) :: u = t :: u ⦂ (Ⓔ A.sig).sig := by
  eq_calc x t u ⊢
      tail (x :: t) :: u
    = { tail_sig }
      t :: u
-- … and the signal of `head`, `tail`, `watch`, the channel of `wait`, at a type with `Ⓔ`
example (h : [s : (Ⓔ A).sig, t : (Ⓔ A).sig] ⊢[Δ] s ≗ t ⦂ (Ⓔ A).sig) :
    [s : (Ⓔ A).sig, t : (Ⓔ A).sig] ⊢[Δ] head s ≗ head t ⦂ Ⓔ A := by
  eq_calc s t ⊢
      head s
    ≗ { h }
      head t
example (h : [s : (Ⓔ A).sig, t : (Ⓔ A).sig] ⊢[Δ] s ≗ t ⦂ (Ⓔ A).sig) :
    [s : (Ⓔ A).sig, t : (Ⓔ A).sig] ⊢[Δ] tail s ≗ tail t ⦂ Ⓔ (Ⓔ A).sig := by
  eq_calc s t ⊢
      tail s
    ≗ { h }
      tail t
example (h : [s : (Ⓔ A ⨁ 𝟭).sig, t : (Ⓔ A ⨁ 𝟭).sig] ⊢[Δ] s ≗ t ⦂ (Ⓔ A ⨁ 𝟭).sig) :
    [s : (Ⓔ A ⨁ 𝟭).sig, t : (Ⓔ A ⨁ 𝟭).sig] ⊢[Δ] watch s ≗ watch t ⦂ Ⓔ (Ⓔ A) := by
  eq_calc s t ⊢
      watch s
    ≗ { h }
      watch t
example (h : [c : Typ.chan (Ⓔ A), d : Typ.chan (Ⓔ A)] ⊢[Δ] c ≗ d ⦂ Typ.chan (Ⓔ A)) :
    [c : Typ.chan (Ⓔ A), d : Typ.chan (Ⓔ A)] ⊢[Δ] wait c ≗ wait d ⦂ Ⓔ (Ⓔ A) := by
  eq_calc c d ⊢
      wait c
    ≗ { h }
      wait d
-- nested: a pair in the body of a `let`
example : [x : A, t : Ⓔ A.sig, u : C] ⊢[Δ]
    (λ y . (tail (x :: t), y)) u ≗ (λ y . (t, y)) u ⦂ Ⓔ A.sig ⨂ C := by
  eq_calc x t u ⊢
      (λ y . (tail (x :: t), y)) u
    ≗ { tail_sig }
      (λ y . (t, y)) u
-- the report names the innermost difference
/--
error: cannot justify
  tail (x ::{A} t)
≗ (owned)
  d
• tail_sig matches, but gives
  t
-/
#guard_msgs (error) in
example : [x : A, t : Ⓔ A.sig, d : Ⓔ A.sig] ⊢[Δ]
    (λ y . (tail (x :: t), y)) x ≗ (λ y . (d, y)) x ⦂ Ⓔ A.sig ⨂ A := by
  eq_calc x t d ⊢
      (λ y . (tail (x :: t), y)) x
    ≗ { tail_sig }
      (λ y . (d, y)) x
-- a `≗` step in an equation at an `Ⓔ`-free type (`eq_of_own`) …
example : [x : 𝟭, d : Ⓔ (Typ.sig 𝟭), t : Ⓔ (Typ.sig 𝟭)] ⊢[Δ]
    pr1 (x :: d, tail (x :: t)) = pr1 (x :: d, t) ⦂ Typ.sig 𝟭 := by
  eq_calc x d t ⊢
      pr1 (x :: d, tail (x :: t))
    ≗ { tail_sig }
      pr1 (x :: d, t)
-- … and not at another: `Ⓔ` in a component, …
/--
error: eq_calc: a `≗` step in a calculation of an equation at a type in which `Ⓔ` occurs
  Ⓔ A.sig ⨂ A
-/
#guard_msgs (error) in
example : [x : A, t : Ⓔ A.sig] ⊢[Δ] (tail (x :: t), x) = (t, x) ⦂ Ⓔ A.sig ⨂ A := by
  eq_calc x t ⊢
      (tail (x :: t), x)
    ≗ { tail_sig }
      (t, x)
-- … under `μ`, …
/--
error: eq_calc: a `≗` step in a calculation of an equation at a type in which `Ⓔ` occurs
  μ (Ⓔ 𝟭.sig)
-/
#guard_msgs (error) in
example : [x : 𝟭, t : Ⓔ (Typ.sig 𝟭)] ⊢[Δ]
    cons {Ⓔ (Typ.sig 𝟭)} (tail (x :: t)) = cons {Ⓔ (Typ.sig 𝟭)} t ⦂ μ (Ⓔ (Typ.sig 𝟭)) := by
  eq_calc x t ⊢
      cons {Ⓔ (Typ.sig 𝟭)} (tail (x :: t))
    ≗ { tail_sig }
      cons {Ⓔ (Typ.sig 𝟭)} t
-- … under `Ⓐ`, …
/--
error: eq_calc: a `≗` step in a calculation of an equation at a type in which `Ⓔ` occurs
  Ⓐ (Ⓔ A.sig)
-/
#guard_msgs (error) in
example : [x : A, t : Ⓔ A.sig] ⊢[Δ] delay (tail (x :: t)) = delay t ⦂ Ⓐ (Ⓔ A.sig) := by
  eq_calc x t ⊢
      delay (tail (x :: t))
    ≗ { tail_sig }
      delay t
-- … in a signal's elements, …
/--
error: eq_calc: a `≗` step in a calculation of an equation at a type in which `Ⓔ` occurs
  (Ⓔ A.sig).sig
-/
#guard_msgs (error) in
example : [x : A, t : Ⓔ A.sig, d : Ⓔ (Ⓔ A.sig).sig] ⊢[Δ]
    tail (x :: t) :: d = t :: d ⦂ (Ⓔ A.sig).sig := by
  eq_calc x t d ⊢
      tail (x :: t) :: d
    ≗ { tail_sig }
      t :: d
-- … and in a function's domain
/--
error: eq_calc: a `≗` step in a calculation of an equation at a type in which `Ⓔ` occurs
  (Ⓔ A.sig ⟶ 𝟭) ⟶ 𝟭
-/
#guard_msgs (error) in
example : [x : A, t : Ⓔ A.sig] ⊢[Δ]
    (λ k . k (tail (x :: t))) = (λ k . k t) ⦂ (Ⓔ A.sig ⟶ 𝟭) ⟶ 𝟭 := by
  eq_calc x t ⊢
      λ k . k (tail (x :: t))
    ≗ { tail_sig }
      λ k . k t

/-! ### Type arguments left out -/

-- a combinator's type argument and a cons's element type, solved by the checker
example : [f : A ⟶ B, xs : A.sig] ⊢[Δ] head (map f xs) = f (head xs) ⦂ B := by
  eq_calc f xs ⊢
      head (map f xs)
    = { unfold map }
      head (f (head xs) :: (delay (map f) ⧁ tail xs))
    = { head_sig }
      f (head xs)

-- the statement is the one with the types written
example : ([f : A ⟶ B, xs : A.sig] ⊢[Δ] map f xs = f (head xs) :: (delay (map f) ⧁ tail xs) ⦂ B.sig) =
    ([f : A ⟶ B, xs : A.sig] ⊢[Δ]
      map {B} f xs = f (head xs) ::{B} (delay (map {B} f) ⧁ tail xs) ⦂ B.sig) := rfl

-- the typing judgement with a named context
example : [f : A ⟶ B, xs : A.sig] ⊢[Δ] map f xs ⦂ B.sig := by eq_tc

end

/-! ### Uniqueness of fixed points

`fix_unique ih` and a calculation with one step `{ ih }`, the seam; with `with Φ := …`, the
functional named. -/

/-- Two instances in one term under one `delay`, beside a `delay` without one. -/
private theorem map_id_pair : A.Closed →
    ⊢[Δ] [rz| map {A} (λ x . x)] = [rz| λ s . s] ⦂ A.sig ⟶ A.sig := by
  intro hA
  fix_unique ih
  eq_calc ⊢
      map (λ x . x)
    = { unfold map }
      λ s . head s :: (delay (map (λ x . x)) ⧁ tail s)
    = { pr_beta }
      λ s . head s :: (delay (pr1 (map {A} (λ x . x), map {A} (λ x . x))) ⧁ tail s)
    = { beta }
      λ s . head s :: (delay ((λ p . pr1 p) (map {A} (λ x . x), map {A} (λ x . x))) ⧁ tail s)
    = { appA_delay }
      λ s . head s :: ((delay (λ p . pr1 p) ⊛ delay (map {A} (λ x . x), map {A} (λ x . x))) ⧁ tail s)
    = { ih }
      λ s . head s :: ((delay (λ p . pr1 p) ⊛ delay (λ x . x, λ x . x)) ⧁ tail s)
    = { appA_delay }
      λ s . head s :: (delay ((λ p . pr1 p) (λ x . x, λ x . x)) ⧁ tail s)
    = { beta, pr_beta }
      λ s . head s :: (delay (λ x . x) ⧁ tail s)
    = { unfold fmapE }
      λ s . head s :: ((λ x . x) ▹ tail s)
    = { fmapE_id }
      λ s . head s :: tail s
    = { sig_eta }
      λ s . s

/--
info: 'Equality.map_map' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms map_map

/--
error: the hypothesis is used outside a delay, at
  map {A} (λ x . x)
-/
#guard_msgs (error) in
example : A.Closed → ⊢[Δ] [rz| map {A} (λ x . x)] = [rz| λ s . s] ⦂ A.sig ⟶ A.sig := by
  intro hA
  fix_unique ih
  eq_calc ⊢
      map (λ x . x)
    = { ih }
      λ s . s

/--
error: the step changes
  map {A} (λ x . x)
into
  λ x . head (x ::{A.sig} never)
which is not an instance of the hypothesis
-/
#guard_msgs (error) in
example : A.Closed → ⊢[Δ] [rz| map {A} (λ x . x)] = [rz| λ s . s] ⦂ A.sig ⟶ A.sig := by
  intro hA
  fix_unique ih
  eq_calc ⊢
      map (λ x . x)
    = { unfold map }
      λ s . head s :: (delay (map (λ x . x)) ⧁ tail s)
    = { ih }
      λ s . head s :: (delay (λ x . head (x :: never)) ⧁ tail s)
    = { sorry }
      λ s . s

/-- error: eq_calc: no seam under a `fix_unique` hypothesis: no step uses ih -/
#guard_msgs (error) in
example : A.Closed → ⊢[Δ] [rz| map {A} (λ x . x)] = [rz| λ s . s] ⦂ A.sig ⟶ A.sig := by
  intro hA
  fix_unique ih
  eq_calc ⊢
      map (λ x . x)
    = { sorry }
      λ s . s

/-- error: eq_calc: two seams: the hypothesis of `fix_unique` is used in one step -/
#guard_msgs (error) in
example : A.Closed → ⊢[Δ] [rz| map {A} (λ x . x)] = [rz| λ s . s] ⦂ A.sig ⟶ A.sig := by
  intro hA
  fix_unique ih
  eq_calc ⊢
      map (λ x . x)
    = { unfold map }
      λ s . head s :: (delay (map (λ x . x)) ⧁ tail s)
    = { ih }
      λ s . head s :: (delay (λ x . x) ⧁ tail s)
    = { ih }
      λ s . s

-- `map f = mapAlt2 f f` with the hypothesis used three times, forwards, backwards and forwards
-- again: the first two cancel, and the rest is `map_mapAlt2`'s one seam
/--
error: eq_calc: two seams: the hypothesis of `fix_unique` is used in one step
---
error: eq_calc: two seams: the hypothesis of `fix_unique` is used in one step
-/
#guard_msgs (error) in
example : A.Closed → B.Closed → [f : A ⟶ B] ⊢[Δ] map f = mapAlt2 f f ⦂ A.sig ⟶ B.sig := by
  intro hA hB
  fix_unique ih
  eq_calc f ⊢
      map f
    = { unfold map }
      λ s . f (head s) :: (delay (map f) ⧁ tail s)
    = { ih }
      λ s . f (head s) :: (delay (mapAlt2 f f) ⧁ tail s)
    = { unfold mapAlt2 fmapE }
      λ s . f (head s) :: (delay (λ y . f (head y) ::
        (delay (λ z . f (head z) :: (delay (mapAlt2 f f) ⧁ tail z)) ⧁ tail y)) ⧁ tail s)
    = { ih }
      λ s . f (head s) :: (delay (λ y . f (head y) ::
        (delay (λ z . f (head z) :: (delay (map f) ⧁ tail z)) ⧁ tail y)) ⧁ tail s)
    = { unfold map }
      λ s . f (head s) :: (delay (λ y . f (head y) :: (delay (map f) ⧁ tail y)) ⧁ tail s)
    = { ih }
      λ s . f (head s) :: (delay (λ y . f (head y) :: (delay (mapAlt2 f f) ⧁ tail y)) ⧁ tail s)
    = { unfold mapAlt2 fmapE }
      mapAlt2 f f

/-- error: eq_calc: the hypothesis of `fix_unique` is the step's only hint -/
#guard_msgs (error) in
example : A.Closed → ⊢[Δ] [rz| map {A} (λ x . x)] = [rz| λ s . s] ⦂ A.sig ⟶ A.sig := by
  intro hA
  fix_unique ih
  eq_calc ⊢
      map (λ x . x)
    = { unfold map }
      λ s . head s :: (delay (map (λ x . x)) ⧁ tail s)
    = { ih, unfold fmapE }
      λ s . head s :: ((λ x . x) ▹ tail s)
    = { sorry }
      λ s . s

/-- error: fix_unique: uniqueness of fixed points is a rule of `=` only, and of `≗` at `Ⓔ (Sig A)` -/
#guard_msgs (error) in
example : [d : Ⓔ A] ⊢[Δ] d ≗ d ⦂ Ⓔ A := by
  fix_unique ih
  sorry

/--
info: 'Equality.interleave_keepR' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms interleave_keepR

/--
error: fix_unique: the context has 2 variables of the type
  A
of the head of the signals that store the sides: give it by `fix_unique ih (head := v)`
-/
#guard_msgs (error) in
example : [f : A ⟶ A ⟶ A, xs : Ⓔ A.sig, s : A, t : Ⓔ A.sig, w : A] ⊢[Δ]
    interleave f xs (tail (s :: t)) ≗ interleave f xs t ⦂ Ⓔ A.sig := by
  fix_unique ih
  sorry

/-- The head named, here one of two variables of its type. -/
example : A.Closed →
    [f : A ⟶ A ⟶ A, xs : Ⓔ A.sig, s : A, t : Ⓔ A.sig, w : A] ⊢[Δ]
      interleave f xs (tail (s :: t)) ≗ interleave f xs t ⦂ Ⓔ A.sig := by
  intro hA
  fix_unique ih (head := w)
  eq_calc f xs s t w ⊢
      interleave f xs (tail (s :: t))
    = { unfold interleave fmapE }
      (λ y . (λ x . case x of
          left z . head z :: interleave f (tail z) y
        | right z . head z :: interleave f xs (tail z)
        | both a b . f (head a) (head b) :: interleave f (tail a) (tail b))
        ▹ select xs y) (tail (s :: t))
    ≗ { keep_cont }
      ((λ x . case x of
          left z . head z :: interleave f (tail z) (tail (s :: t))
        | right z . head z :: interleave f xs (tail z)
        | both a b . f (head a) (head b) :: interleave f (tail a) (tail b))
        ▹ select xs (tail (s :: t)))
    = { unfold fmapE }
      (delay (λ x . case x of
          left z . head z :: interleave f (tail z) (tail (s :: t))
        | right z . head z :: interleave f xs (tail z)
        | both a b . f (head a) (head b) :: interleave f (tail a) (tail b))
        ⧁ select xs (tail (s :: t)))
    = { ih }
      (delay (λ x . case x of
          left z . head z :: interleave f (tail z) t
        | right z . head z :: interleave f xs (tail z)
        | both a b . f (head a) (head b) :: interleave f (tail a) (tail b))
        ⧁ select xs (tail (s :: t)))
    ≗ { tail_sig }
      (delay (λ x . case x of
          left z . head z :: interleave f (tail z) t
        | right z . head z :: interleave f xs (tail z)
        | both a b . f (head a) (head b) :: interleave f (tail a) (tail b))
        ⧁ select xs t)
    = { unfold interleave }
      interleave f xs t

-- the hypothesis of an owned law at the argument of `⧁`, not at the tail of a `::`
/--
error: the hypothesis of an owned law is used outside the tail of a `::`, at
  interleave {A} f (tail _0) (tail (s ::{A} t))
-/
#guard_msgs (error) in
example : A.Closed → [f : A ⟶ A ⟶ A, xs : Ⓔ A.sig, s : A, t : Ⓔ A.sig] ⊢[Δ]
    interleave f xs (tail (s :: t)) ≗ interleave f xs t ⦂ Ⓔ A.sig := by
  intro hA
  fix_unique ih
  eq_calc f xs s t ⊢
      interleave f xs (tail (s :: t))
    = { sorry }
      (delay (λ x . case x of
          left z . head z :: (delay (λ y . y) ⧁ interleave f (tail z) (tail (s :: t)))
        | right z . head z :: interleave f xs (tail z)
        | both a b . f (head a) (head b) :: interleave f (tail a) (tail b))
        ⧁ select xs (tail (s :: t)))
    = { ih }
      (delay (λ x . case x of
          left z . head z :: (delay (λ y . y) ⧁ interleave f (tail z) t)
        | right z . head z :: interleave f xs (tail z)
        | both a b . f (head a) (head b) :: interleave f (tail a) (tail b))
        ⧁ select xs (tail (s :: t)))
    = { sorry }
      interleave f xs t

/-- The functional named: a copy of `map_map` of `Map.lean`. -/
theorem fix_map_map_named : A.Closed → B.Closed → C.Closed →
    [f : B ⟶ C, g : A ⟶ B] ⊢[Δ] map f ∘ map g = map (f ∘ g) ⦂ A.sig ⟶ C.sig := by
  intro hA hB hC
  fix_unique ih with Φ := λ m . λ y . f (g (head y)) :: (m ⧁ tail y)
  eq_calc f g ⊢
      map f ∘ map g
    = { unfold map }
      λ y . (λ s . f (head s) :: (delay (map f) ⧁ tail s)) (map g y)
    = { unfold map }
      λ y . (λ a . f a :: (delay (map f) ⧁ tail (a :: (delay (map g) ⧁ tail y)))) (g (head y))
    = { tail_sig }
      λ y . (λ a . f a :: (delay (map f) ⧁ (delay (map g) ⧁ tail y))) (g (head y))
    = { unfold fmapE }
      λ y . f (g (head y)) :: (map f ▹ (map g ▹ tail y))
    = { fmapE_comp }
      λ y . f (g (head y)) :: (comp (map f) (map g) ▹ tail y)
    = { unfold comp fmapE }
      λ y . f (g (head y)) :: (delay (map f ∘ map g) ⧁ tail y)
    = { ih }
      λ y . f (g (head y)) :: (delay (map (f ∘ g)) ⧁ tail y)
    = { unfold map }
      map (f ∘ g)

/--
info: 'Equality.fix_map_map_named' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms fix_map_map_named

-- a wrong functional: the right-hand side's unfolding, which ignores the hole
/--
error: fix_unique: Φ at `delay` of the left side is
  λ x . f (g (head x)) ::{C} delay (map {C} (λ y . f (g y))) ⧁ tail x
not the term before the seam
  λ x . f (g (head x)) ::{C} delay (λ y . map {C} f (map {B} g y)) ⧁ tail x
cannot justify
  λ y . map {C} f (map {B} g y)
=
  map {C} (λ y . f (g y))
no hint applies there
cannot justify
  delay (λ y . map {C} f (map {B} g y)) ⧁ tail x
≗ (owned)
  delay (map {C} (λ y . f (g y))) ⧁ tail x
no hint applies there
-/
#guard_msgs (error) in
example : A.Closed → B.Closed → C.Closed →
    [f : B ⟶ C, g : A ⟶ B] ⊢[Δ] map f ∘ map g = map (f ∘ g) ⦂ A.sig ⟶ C.sig := by
  intro hA hB hC
  fix_unique ih with Φ := λ m . λ y . f (g (head y)) :: (delay (map (f ∘ g)) ⧁ tail y)
  eq_calc f g ⊢
      map f ∘ map g
    = { unfold map }
      λ y . (λ s . f (head s) :: (delay (map f) ⧁ tail s)) (map g y)
    = { unfold map }
      λ y . (λ a . f a :: (delay (map f) ⧁ tail (a :: (delay (map g) ⧁ tail y)))) (g (head y))
    = { tail_sig }
      λ y . (λ a . f a :: (delay (map f) ⧁ (delay (map g) ⧁ tail y))) (g (head y))
    = { unfold fmapE }
      λ y . f (g (head y)) :: (map f ▹ (map g ▹ tail y))
    = { fmapE_comp }
      λ y . f (g (head y)) :: (comp (map f) (map g) ▹ tail y)
    = { unfold comp fmapE }
      λ y . f (g (head y)) :: (delay (map f ∘ map g) ⧁ tail y)
    = { ih }
      λ y . f (g (head y)) :: (delay (map (f ∘ g)) ⧁ tail y)
    = { unfold map }
      map (f ∘ g)

/-! ### Reports -/

/--
error: cannot justify
  x
=
  y
no hint applies there
-/
#guard_msgs (error) in
example : [x : A, y : A] ⊢[Δ] x = y ⦂ A := by
  eq_calc x y ⊢
      x
    = { beta }
      y

/--
error: eq_calc: the first term
  y
is not the left-hand side of the goal
  x
-/
#guard_msgs in
example : [x : A, y : A] ⊢[Δ] x = y ⦂ A := by
  eq_calc x y ⊢
      y
    = { beta }
      y

-- a hint that does not elaborate (a stale argument): its error, at the hint, and not a
-- report; the step is admitted and the next one still checked
/--
error: Function expected at
  h
but this term has type
  [Ⓔ A] ⊢[Δ] (Term.var 0).lam.delay.appE (Term.var 0) = Term.var 0 ⦂ Ⓔ A

Note: Expected a function because this term is being applied to the argument
  _
---
error: cannot justify
  d
=
  delay (λ x . x) ⧁ d
no hint applies there
-/
#guard_msgs (error) in
example (h : [d : Ⓔ A] ⊢[Δ] delay (λ y . y) ⧁ d = d ⦂ Ⓔ A) :
    [d : Ⓔ A] ⊢[Δ] delay (λ y . y) ⧁ d = delay (λ y . y) ⧁ d ⦂ Ⓔ A := by
  eq_calc d ⊢
      delay (λ y . y) ⧁ d
    = { h _ }
      d
    = { beta }
      delay (λ y . y) ⧁ d
-- … also in a tactic that recovers from the error and then fails
/--
error: Function expected at
  h
but this term has type
  [Ⓔ A] ⊢[Δ] (Term.var 0).lam.delay.appE (Term.var 0) = Term.var 0 ⦂ Ⓔ A

Note: Expected a function because this term is being applied to the argument
  _
---
error: cannot justify
  d
=
  delay (λ x . x) ⧁ d
no hint applies there
-/
#guard_msgs (error) in
example (hA : (Ⓔ A).Closed) (h : [d : Ⓔ A] ⊢[Δ] delay (λ y . y) ⧁ d = d ⦂ Ⓔ A)
    (T : [d : Ⓔ A] ⊢[Δ] d ⦂ Ⓔ A) :
    [d : Ⓔ A] ⊢[Δ] delay (λ y . y) ⧁ d = delay (λ y . y) ⧁ d ⦂ Ⓔ A := by
  eq_calc d ⊢
      delay (λ y . y) ⧁ d
    = { by simpa using EqJ.subst_stable hA (h _) T .var }
      d
    = { beta }
      delay (λ y . y) ⧁ d

end Equality
