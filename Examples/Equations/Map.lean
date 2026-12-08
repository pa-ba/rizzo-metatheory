import Examples.Equations.Atoms

/-!
The signal laws for `map` and `const`, derived by calculation in the
equational theory.

`{ unfold map }` instantiates `f` by a stable term and `s` by a repeatable
one; any other signal is bound by a `let` first. Laws about all values of a
signal are proved by uniqueness of fixed points on an equation of functions, not of signals.
-/

open Term Typ EqCalc

variable {Δ : ChanCtx}

namespace Equality

-- from here on `case`, `fix` and `recur` are keywords
open RizzoNotation

-----------------------------------
-- The laws                      --
-----------------------------------

/-- `map id = id`, by uniqueness of fixed points. -/
theorem map_id {A : Typ} : A.Closed →
    ⊢[Δ] [rz| map {A} (λ x . x)] = [rz| λ x . x] ⦂ A.sig ⟶ A.sig := by
  intro hA
  fix_unique ih
  eq_calc ⊢
      map (λ x . x)
    = { unfold map }
      λ s . head s :: (delay (map (λ x . x)) ⧁ tail s)
    = { ih }
      λ s . head s :: (delay (λ x . x) ⧁ tail s)
    = { unfold fmapE }
      λ s . head s :: ((λ x . x) ▹ tail s)
    = { fmapE_id }
      λ s . head s :: tail s
    = { sig_eta }
      λ s . s

/-- `map f ∘ map g = map (f ∘ g)`, by uniqueness of fixed points. -/
theorem map_map {A B C : Typ} : A.Closed → B.Closed → C.Closed →
    [f : B ⟶ C, g : A ⟶ B] ⊢[Δ] map f ∘ map g = map (f ∘ g) ⦂ A.sig ⟶ C.sig := by
  intro hA hB hC
  fix_unique ih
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

/-- `map f (const x) = const (f x)`, without induction. -/
theorem map_const {A B : Typ} : A.Closed → B.Closed →
    [f : A ⟶ B, x : A] ⊢[Δ] map f (const x) = const (f x) ⦂ B.sig := by
  intro hA hB
  eq_calc f x ⊢
      map f (const x)
    = { unfold const map }
      f x :: (delay (map f) ⧁ tail (x :: never))
    = { tail_sig }
      f x :: (delay (map f) ⧁ never)
    = { appE_never, unfold const }
      const (f x)

-----------------------------------
-- For a variable                --
-----------------------------------

/-- `map id xs = xs`. -/
theorem map_id_var {A : Typ} : A.Closed → [xs : A.sig] ⊢[Δ] map (λ x . x) xs = xs ⦂ A.sig := by
  intro hA
  eq_calc xs ⊢
      map (λ x . x) xs
    = { map_id }
      (λ x . x) xs
    = { beta }
      xs

/-- `map f (map g xs) = map (f ∘ g) xs`. -/
theorem map_map_var {A B C : Typ} : A.Closed → B.Closed → C.Closed →
    [f : B ⟶ C, g : A ⟶ B, xs : A.sig] ⊢[Δ] map f (map g xs) = map (f ∘ g) xs ⦂ C.sig := by
  intro hA hB hC
  eq_calc f g xs ⊢
      map f (map g xs)
    = { beta }
      (map f ∘ map g) xs
    = { map_map }
      map (f ∘ g) xs

/-- `map f ▹ (map g ▹ d) = map (f ∘ g) ▹ d`. -/
theorem map_map_fmapE {A B C : Typ} : A.Closed → B.Closed → C.Closed →
    [f : B ⟶ C, g : A ⟶ B, d : Ⓔ A.sig] ⊢[Δ] map f ▹ (map g ▹ d) = map (f ∘ g) ▹ d ⦂ Ⓔ C.sig := by
  intro hA hB hC
  eq_calc f g d ⊢
      map f ▹ (map g ▹ d)
    = { fmapE_comp }
      comp (map f) (map g) ▹ d
    = { unfold comp, map_map }
      map (f ∘ g) ▹ d

-----------------------------------
-- Signals that are never updated --
-----------------------------------

/-- `tail (const x) = never`: a constant is never updated. -/
theorem tail_const {A : Typ} : A.Closed → [x : A] ⊢[Δ] tail (const x) = never ⦂ Ⓔ A.sig := by
  intro hA
  eq_calc x ⊢
      tail (const x)
    = { unfold const, tail_never }
      never

end Equality
