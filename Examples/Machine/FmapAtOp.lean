import Examples.Machine.HeadRuns

/-!
A counterexample to `f ▹ (v @ d) = f v @ d`: the left applies `f` when `d`
fires, the right now, which differ for `f = λ _ . head ws`.
-/

open Term Typ RizzoNotation

/-- Shows what `h (wait κ₂) false (λ _ . head ws)` delivers; `ws` is updated on `κ₁`. -/
def Term.fmapEAtOpCtx : Term :=
  [rz| h ⊢
    let ws = ~(flipSig (wait (chan κ₁))) in
    false ::{BoolT} ((λ b . b ::{BoolT} never) ▹ h (wait (chan κ₂)) false (λ _ . head ws))]

lemma HasType.fmapEAtOpCtx {Δ : ChanCtx} : 𝟭 ∈ Δ.lookup κ₁ → 𝟭 ∈ Δ.lookup κ₂ →
    [Ⓔ 𝟭 ⟶ BoolT ⟶ (BoolT ⟶ BoolT) ⟶ Ⓔ BoolT] ⊢[Δ] Term.fmapEAtOpCtx ⦂ BoolT.sig := by
  intro hκ₁ hκ₂
  type_check [Term.fmapEAtOpCtx] using [HasType.flipSig, HasType.fmapE]

/-- `f ▹ (v @ d) = f v @ d` is not derivable: the left shows `true`, `f` applied when `d`
fired, the right `false`, `f` applied at the start. -/
theorem fmapEAtOp_not_derivable :
    [f : BoolT ⟶ BoolT, v : BoolT, d : Ⓔ 𝟭] ⊬[Δ_heads]
      f ▹ (v @ d) = f v @ d ⦂ Ⓔ BoolT :=
  .of_heads (τ := τ_heads) (h₁ := in1 unit) (h₂ := in2 unit) ⟨by eq_tc, by eq_tc⟩
    (HasType.fmapEAtOpCtx rfl rfl)
