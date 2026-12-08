import Examples.Equations.Atoms

/-!
`Ⓐ` as an applicative functor: its four laws, the functor laws of `delay f ⊛ a` derived
from them, and two laws beyond: `Ⓐ` is commutative, and a delayed computation whose
result is not used may be dropped.
-/

open Term Typ EqCalc

variable {Δ : ChanCtx} {A B C : Typ}

namespace Equality

open RizzoNotation

-----------------------------------
-- The applicative laws          --
-----------------------------------

/-- **Identity**: `delay id ⊛ a = a`. -/
theorem appA_identity : A.Closed → [a : Ⓐ A] ⊢[Δ] delay (λ x . x) ⊛ a = a ⦂ Ⓐ A := by
  intro hA
  eq_calc a ⊢
      delay (λ x . x) ⊛ a
    = { appA_id }
      a

/-- **Composition**: `delay comp ⊛ u ⊛ v ⊛ w = u ⊛ (v ⊛ w)`. -/
theorem appA_composition : A.Closed → B.Closed → C.Closed →
    [u : Ⓐ (B ⟶ C), v : Ⓐ (A ⟶ B), w : Ⓐ A] ⊢[Δ] delay comp ⊛ u ⊛ v ⊛ w = u ⊛ (v ⊛ w) ⦂ Ⓐ C := by
  intro hA hB hC
  eq_calc u v w ⊢
      delay comp ⊛ u ⊛ v ⊛ w
    = { unfold comp }
      delay (λ f g x . f (g x)) ⊛ u ⊛ v ⊛ w
    = { appA_comp }
      u ⊛ (v ⊛ w)

/-- **Homomorphism**: `delay f ⊛ delay x = delay (f x)`. -/
theorem appA_homomorphism : A.Closed → B.Closed →
    [f : A ⟶ B, x : A] ⊢[Δ] delay f ⊛ delay x = delay (f x) ⦂ Ⓐ B := by
  intro hA hB
  eq_calc f x ⊢
      delay f ⊛ delay x
    = { appA_delay }
      delay (f x)

/-- **Interchange**: `u ⊛ delay y = delay (λ f . f y) ⊛ u`. -/
theorem appA_interchange : A.Closed → B.Closed →
    [u : Ⓐ (A ⟶ B), y : A] ⊢[Δ] u ⊛ delay y = delay (λ f . f y) ⊛ u ⦂ Ⓐ B := by
  intro hA hB
  eq_calc u y ⊢
      u ⊛ delay y
    = { EqJ.appA_interchange }
      delay (λ f . f y) ⊛ u

-----------------------------------
-- `delay f ⊛ a` as a functor    --
-----------------------------------

/-- `delay f ⊛ (delay g ⊛ a) = delay (f ∘ g) ⊛ a`, from composition and homomorphism. -/
theorem appA_map_comp : A.Closed → B.Closed → C.Closed →
    [f : B ⟶ C, g : A ⟶ B, a : Ⓐ A] ⊢[Δ] delay f ⊛ (delay g ⊛ a) = delay (f ∘ g) ⊛ a ⦂ Ⓐ C := by
  intro hA hB hC
  eq_calc f g a ⊢
      delay f ⊛ (delay g ⊛ a)
    = { appA_comp }
      delay (λ f g x . f (g x)) ⊛ delay f ⊛ delay g ⊛ a
    = { appA_delay }
      delay ((λ f g x . f (g x)) f) ⊛ delay g ⊛ a
    = { appA_delay }
      delay ((λ f g x . f (g x)) f g) ⊛ a
    = { beta }
      delay (f ∘ g) ⊛ a

-----------------------------------
-- Commutativity and discarding  --
-----------------------------------

/-- **Commutativity**: `delay (λ x y . (x, y)) ⊛ a ⊛ b = delay (λ y x . (x, y)) ⊛ b ⊛ a`. -/
theorem appA_commutative : A.Closed → B.Closed →
    [a : Ⓐ A, b : Ⓐ B] ⊢[Δ] delay (λ x y . (x, y)) ⊛ a ⊛ b = delay (λ y x . (x, y)) ⊛ b ⊛ a ⦂
      Ⓐ (A ⨂ B) := by
  intro hA hB
  eq_calc a b ⊢
      delay (λ x y . (x, y)) ⊛ a ⊛ b
    = { appA_swap }
      delay (λ y x . (x, y)) ⊛ b ⊛ a

/-- **Discarding**: `delay (λ _ . y) ⊛ a = delay y`. -/
theorem appA_discard : A.Closed → B.Closed →
    [a : Ⓐ A, y : B] ⊢[Δ] delay (λ _ . y) ⊛ a = delay y ⦂ Ⓐ B := by
  intro hA hB
  eq_calc a y ⊢
      delay (λ _ . y) ⊛ a
    = { appA_const }
      delay y

/-- `delay (λ x y . y) ⊛ a ⊛ b = b`, from discarding and identity. -/
theorem appA_discard_first : A.Closed → B.Closed →
    [a : Ⓐ A, b : Ⓐ B] ⊢[Δ] delay (λ x y . y) ⊛ a ⊛ b = b ⦂ Ⓐ B := by
  intro hA hB
  eq_calc a b ⊢
      delay (λ x y . y) ⊛ a ⊛ b
    = { appA_const }
      delay (λ y . y) ⊛ b
    = { appA_id }
      b

end Equality
