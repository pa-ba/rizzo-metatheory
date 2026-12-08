import Rizzo.Equality.BetaAffine
import Rizzo.Equality.BetaNow
import Rizzo.Equality.BetaChain

/-!
β in the relation, `(λ x . b) u = b[u/x]`, by cases on the usage of `x` against the duplicability
of `u`.
-/

open Typ Term

namespace Equality

/-- **β when the usage of the variable is at most the duplicability of the argument.** A chain
only for a stable argument used later; one link otherwise. -/
theorem LogEq.Plus.beta {Δ Γ i A B b u} : A.Closed → Ctx.Closed Γ → (A :: Γ) ⊢[Δ] b ⦂ B →
    Γ ⊢[Δ] u ⦂ A → b.usage 0 false ≤ u.dupAt A →
    LogEq.Plus Δ Γ i (Term.app (Term.lam b) u) (b.inst 0 u) B := by
  intro hA hΓ Tb Tu hg
  by_cases h₁ : b.Affine 0
  · exact .single (LogEq.beta_affine hA hΓ Tb Tu h₁)
  by_cases hU : b.usage 0 false = .thunk
  · -- dup `Ω` cannot come from the type, so `u` is stable
    rw [hU, Usage.thunk_le_iff, Term.dupAt_eq_thunk, Term.dup_eq_thunk_iff] at hg
    exact LogEq.Plus.beta_stable hA hΓ Tb Tu hg
  have hN : b.NowOnly 0 := Usage.le_many_iff.mpr hU
  by_cases hD : A.IsValueType
  · exact .single (LogEq.beta_value hA hΓ Tb Tu hD hN)
  have hω : .many ≤ u.dupAt A := Usage.le_trans (Usage.many_le_iff.mpr h₁) hg
  rw [Term.dupAt_of_not_value hD] at hω
  exact .single (LogEq.beta_repeatable hA hΓ Tb Tu (Term.Repeatable.of_dup hω) hN)

end Equality
