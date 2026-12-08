import Rizzo.Equality.Laws

/-!
Substituting two related terms for a variable, wherever it occurs. The substitution's
entry for the variable holds the terms themselves, evaluated where the variable is used.
-/

open Typ Term

namespace Equality

-------------------------------------------
-- A substitution with two related terms --
-------------------------------------------

/-- The entry for the variable: `u₁` and `u₂`, closed by the substitutions for `Γ₂`,
well typed. -/
def CongrEntry (A : Typ) (u₁ u₂ : Term) (_ : Nat) (W : World) (η₁ η₂ : List Term)
    (e₁ e₂ : Term) : Prop :=
  e₁ = u₁.subs η₁ 0 ∧ e₂ = u₂.subs η₂ 0 ∧ (⊢[W.Δ₁, W.ε₁.now.type] e₁ ⦂ A) ∧
    (⊢[W.Δ₂, W.ε₂.now.type] e₂ ⦂ A)

/-- Closing substitutions for `Γ₁ ++ A :: Γ₂` with a `CongrEntry` at `|Γ₁|`. -/
abbrev CongrRel (Γ₁ : Ctx) (A : Typ) (Γ₂ : Ctx) (u₁ u₂ : Term) :
    Nat → World → List Term → List Term → Prop :=
  MidRel (CongrEntry A u₁ u₂) Γ₁ Γ₂

lemma CongrEntry.mid {A u₁ u₂} : MidEntry A (CongrEntry A u₁ u₂) where
  mono := fun ⟨e₁, e₂, T₁, T₂⟩ h => ⟨e₁, e₂, hasTypeL_mono h T₁, hasTypeR_mono h T₂⟩
  typedL := fun h => h.2.2.1
  typedR := fun h => h.2.2.2

lemma CongrRel.laterRel {Γ₁ A Γ₂ u₁ u₂} : Ctx.Closed (Γ₁ ++ A :: Γ₂) →
    LaterRel (Γ₁ ++ A :: Γ₂) (CongrRel Γ₁ A Γ₂ u₁ u₂) :=
  fun hΓ => MidRel.laterRel CongrEntry.mid (fun h _ => h)
    (fun ⟨e₁, e₂, T₁, T₂⟩ T => ⟨e₁, e₂, T.typedL T₁, T.typedR T₂⟩) hΓ

lemma CongrRel.var {Δ Γ₁ A Γ₂ u₁ u₂ i x B} : LogEq Δ Γ₂ i u₁ u₂ A → (Γ₁ ++ A :: Γ₂)[x]? = some B →
    LogEqR Δ (CongrRel Γ₁ A Γ₂ u₁ u₂) i (Term.var x) (Term.var x) B :=
  fun hU h => MidRel.var (fun hj hW hΔ Cη he => by
    obtain ⟨rfl, rfl, -, -⟩ := he; exact hU _ hj _ hW hΔ _ _ Cη) h

/-- **The fundamental property under a `CongrRel` substitution.** -/
theorem CongrRel.fund {Δ A Γ₂ u₁ u₂} (i : Nat) : LogEq Δ Γ₂ i u₁ u₂ A →
    ∀ {Γ₁ t B}, ((Γ₁ ++ A :: Γ₂) ⊢[Δ] t ⦂ B) →
      Ctx.Closed (Γ₁ ++ A :: Γ₂) → LogEqR Δ (CongrRel Γ₁ A Γ₂ u₁ u₂) i t t B :=
  fun hU => fund_of (ctx := (· ++ A :: Γ₂)) (ext := List.cons) (fun _ _ => rfl)
    (R := fun Γ₁ => CongrRel Γ₁ A Γ₂ u₁ u₂) CongrRel.laterRel (fun C V => MidRel.cons C V)
    (fun _ h => CongrRel.var hU h) (reflBelow i)

/-- **Substituting related terms** for a variable, also under `λ` or `delay`. -/
theorem LogEq.congr_inst {Δ Γ i A B b u₁ u₂} : A.Closed → Ctx.Closed Γ → (A :: Γ) ⊢[Δ] b ⦂ B →
    Γ ⊢[Δ] u₁ ⦂ A → Γ ⊢[Δ] u₂ ⦂ A → LogEq Δ Γ i u₁ u₂ A →
    LogEq Δ Γ i (b.inst 0 u₁) (b.inst 0 u₂) B := by
  intro hA hΓ Tb T₁ T₂ hU
  intro j hj W hW hΔ γ₁ γ₂ C
  rw [C.inst_subsL hΓ hΔ Tb T₁, C.inst_subsR hΓ hΔ Tb T₂]
  exact CongrRel.fund i hU (Γ₁ := []) Tb (hΓ.cons hA) j hj W hW hΔ _ _
    ⟨[], [], γ₁, γ₂, _, _, rfl, rfl, .nil, C, rfl, rfl, C.subsL hΓ hΔ T₁, C.subsR hΓ hΔ T₂⟩

/-- `LogEq.congr_inst` for a chain, link by link. -/
theorem LogEq.Plus.congr_inst {Δ Γ i A B b u₁ u₂} : A.Closed → Ctx.Closed Γ → (A :: Γ) ⊢[Δ] b ⦂ B →
    Γ ⊢[Δ] u₁ ⦂ A → Γ ⊢[Δ] u₂ ⦂ A → LogEq.Plus Δ Γ i u₁ u₂ A →
    LogEq.Plus Δ Γ i (b.inst 0 u₁) (b.inst 0 u₂) B :=
  fun hA hΓ Tb T₁ T₂ hU =>
    hU.map (F := (b.inst 0 ·)) T₁ T₂ (fun T₁ T₂ h => LogEq.congr_inst hA hΓ Tb T₁ T₂ h)
      (fun T => HasType.inst (Γ₁ := []) Tb T)

end Equality
