import Examples.Machine.HeadRuns

/-!
Counterexamples to the associativity of `sample` (up to regrouping
pairs), with a `sample` or a `zip` inside: when `xs` is updated after
`ys`, the left pairs `zs` with the current value of `xs` and the right
with an old one.
-/

open Term Typ RizzoNotation

/-- `xs` updated on `κ₁`, `zs` on `κ₂`, `ys` never. -/
def Term.sampleAssocCtx : Term :=
  [rz| h ⊢
    let xs = ~(flipSig (wait (chan κ₁))) in
    let ys = false ::{BoolT} never in
    let zs = ~(flipSig (wait (chan κ₂))) in
    h zs ys xs]

lemma HasType.sampleAssocCtx {Δ : ChanCtx} : 𝟭 ∈ Δ.lookup κ₁ → 𝟭 ∈ Δ.lookup κ₂ →
    [BoolT.sig ⟶ BoolT.sig ⟶ BoolT.sig ⟶ (BoolT ⨂ (BoolT ⨂ BoolT)).sig] ⊢[Δ]
      Term.sampleAssocCtx ⦂ (BoolT ⨂ (BoolT ⨂ BoolT)).sig := by
  intro hκ₁ hκ₂
  type_check [Term.sampleAssocCtx] using [HasType.flipSig]

/-- `sample xs (sample ys zs) = map r (sample (sample xs ys) zs)` is not
derivable, `r` regrouping the pairs: the left shows `(true, (false, true))`, `xs`
read at `κ₂`, the right `(false, (false, true))`, `xs` read at the start. -/
theorem sampleAssoc_not_derivable :
    [xs : BoolT.sig, ys : BoolT.sig, zs : BoolT.sig] ⊬[Δ_heads]
      sample {BoolT} {BoolT ⨂ BoolT} xs (sample {BoolT} {BoolT} ys zs) =
        map {BoolT ⨂ (BoolT ⨂ BoolT)} (λ p . (pr1 (pr1 p), (pr2 (pr1 p), pr2 p)))
          (sample {BoolT ⨂ BoolT} {BoolT} (sample {BoolT} {BoolT} xs ys) zs) ⦂
        (BoolT ⨂ (BoolT ⨂ BoolT)).sig :=
  .of_heads (τ := τ_heads) (h₁ := pair (in1 unit) (pair (in2 unit) (in1 unit)))
    (h₂ := pair (in2 unit) (pair (in2 unit) (in1 unit))) ⟨by eq_tc, by eq_tc⟩
    (HasType.sampleAssocCtx rfl rfl)

-----------------------------------
-- through `zip`                 --
-----------------------------------

/-- `sample xs (zip ys zs) = map r (zip (sample xs ys) zs)` is not derivable: at an update
of `zs` alone the left reads `head xs` anew and shows `(true, (false, true))`, the right
keeps the head `sample xs ys` read last and shows `(false, (false, true))`. -/
theorem sampleZip_not_derivable :
    [xs : BoolT.sig, ys : BoolT.sig, zs : BoolT.sig] ⊬[Δ_heads]
      sample {BoolT} {BoolT ⨂ BoolT} xs (zip {BoolT} {BoolT} ys zs) =
        map {BoolT ⨂ (BoolT ⨂ BoolT)} (λ p . (pr1 (pr1 p), (pr2 (pr1 p), pr2 p)))
          (zip {BoolT ⨂ BoolT} {BoolT} (sample {BoolT} {BoolT} xs ys) zs) ⦂
        (BoolT ⨂ (BoolT ⨂ BoolT)).sig :=
  .of_heads (τ := τ_heads) (h₁ := pair (in1 unit) (pair (in2 unit) (in1 unit)))
    (h₂ := pair (in2 unit) (pair (in2 unit) (in1 unit))) ⟨by eq_tc, by eq_tc⟩
    (HasType.sampleAssocCtx rfl rfl)
