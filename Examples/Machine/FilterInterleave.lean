import Examples.Machine.HeadRuns

/-!
A counterexample to `filter p (interleave f xs ys) = interleave f (filter p xs) (filter p ys)`:
when `xs` and `ys` fire at once, the left combines then tests, the right
tests then combines.
-/

open Term Typ RizzoNotation

/-- `false :: h ys xs f p`, with `xs` and `ys` firing together on `κ₁`. -/
def Term.filterInterleaveCtx : Term :=
  [rz| h ⊢ false ::{BoolT} h ((λ _ . true ::{BoolT} never) ▹ wait (chan κ₁))
    ((λ _ . false ::{BoolT} never) ▹ wait (chan κ₁)) (λ x _ . x) (λ x . x)]

lemma HasType.filterInterleaveCtx {Δ : ChanCtx} : 𝟭 ∈ Δ.lookup κ₁ →
    [Ⓔ BoolT.sig ⟶ Ⓔ BoolT.sig ⟶ (BoolT ⟶ BoolT ⟶ BoolT) ⟶ (BoolT ⟶ BoolT) ⟶ Ⓔ BoolT.sig]
      ⊢[Δ] Term.filterInterleaveCtx ⦂ BoolT.sig := by
  intro hκ₁
  type_check [Term.filterInterleaveCtx] using [HasType.fmapE]

/-- `filter p (interleave f xs ys) = interleave f (filter p xs) (filter p ys)`
is not derivable: the left shows `false`, as `filter` drops `f false true`, the right
`true`, the value of `ys`. -/
theorem filterInterleave_not_derivable :
    [p : BoolT ⟶ BoolT, f : BoolT ⟶ BoolT ⟶ BoolT, xs : Ⓔ BoolT.sig, ys : Ⓔ BoolT.sig]
        ⊬[Δ_heads] filter {BoolT} p (interleave {BoolT} f xs ys) =
          interleave {BoolT} f (filter {BoolT} p xs) (filter {BoolT} p ys) ⦂ Ⓔ BoolT.sig :=
  .of_heads (τ := τ_heads) (h₁ := in2 unit) (h₂ := in1 unit) ⟨by eq_tc, by eq_tc⟩
    (HasType.filterInterleaveCtx rfl)
