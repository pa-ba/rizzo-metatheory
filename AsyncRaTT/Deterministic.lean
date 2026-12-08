import AsyncRaTT.Semantics

/-!
The operational semantics of Async RaTT is deterministic.
-/

namespace AsyncRaTT

/-- Values evaluate to themselves. -/
theorem Eval.value_inv : t.IsValue → Eval t σ v σ' → v = t ∧ σ' = σ := by
  intro V R; induction R <;> simp_all [Term.IsValue]

theorem Eval.determ : Eval t σ v₁ σ₁ → Eval t σ v₂ σ₂ → v₁ = v₂ ∧ σ₁ = σ₂ := by
  intro R₁ R₂
  induction R₁ generalizing v₂ σ₂ <;> cases R₂ <;> grind [Term.IsValue, Eval.value_inv]

/-- A value is decomposed into output signals in only one way. -/
theorem SigsVal.determ : SigsVal w vs₁ ls₁ → SigsVal w vs₂ ls₂ → vs₁ = vs₂ ∧ ls₁ = ls₂ := by
  intro S₁ S₂; induction S₁ generalizing vs₂ ls₂ <;> cases S₂ <;> grind

theorem InitStep.determ : InitStep t vs₁ s₁ → InitStep t vs₂ s₂ → vs₁ = vs₂ ∧ s₁ = s₂ := by
  intro S₁ S₂; cases S₁; cases S₂; grind [Eval.determ, SigsVal.determ]

theorem ReactSigs.determ : ReactSigs κ σ ls os₁ ls₁ σ₁ → ReactSigs κ σ ls os₂ ls₂ σ₂ →
    os₁ = os₂ ∧ ls₁ = ls₂ ∧ σ₁ = σ₂ := by
  intro S₁ S₂; induction S₁ generalizing os₂ ls₂ σ₂ <;> cases S₂ <;> grind [Eval.determ]

theorem ReactStep.determ : ReactStep s e os₁ s₁ → ReactStep s e os₂ s₂ → os₁ = os₂ ∧ s₁ = s₂ := by
  intro S₁ S₂; cases S₁; cases S₂; grind [ReactSigs.determ]

theorem Steps.determ : Steps t es vs₁ bs₁ s₁ → Steps t es vs₂ bs₂ s₂ →
    vs₁ = vs₂ ∧ bs₁ = bs₂ ∧ s₁ = s₂ := by
  intro S₁ S₂
  induction S₁ generalizing vs₂ bs₂ s₂ <;> cases S₂ <;> grind [InitStep.determ, ReactStep.determ]

end AsyncRaTT
