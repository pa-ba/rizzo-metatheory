import Examples.Machine.HeadRuns

/-!
Counterexamples to the naturality laws of `zip`, `sample` (first signal)
and `switchAt` when the function variable is `λ _ . head ws`, which reads
a signal: the two sides apply it at different moments.
-/

open Term Typ RizzoNotation

-----------------------------------
-- `zip` after `map`             --
-----------------------------------

/-- The hole applied to `ys` (updated on `κ₂`), `xs` (never updated) and
`f`, which reads a signal updated on `κ₁`. -/
def Term.natCtx : Term :=
  [rz| h ⊢
    let ws = ~(flipSig (wait (chan κ₁))) in
    let xs = false ::{BoolT} never in
    let ys = ~(flipSig (wait (chan κ₂))) in
    h ys xs (λ _ . head ws)]

lemma HasType.natCtx {Δ : ChanCtx} : 𝟭 ∈ Δ.lookup κ₁ → 𝟭 ∈ Δ.lookup κ₂ →
    [BoolT.sig ⟶ BoolT.sig ⟶ (BoolT ⟶ BoolT) ⟶ (BoolT ⨂ BoolT).sig] ⊢[Δ]
      Term.natCtx ⦂ (BoolT ⨂ BoolT).sig := by
  intro hκ₁ hκ₂
  type_check [Term.natCtx] using [HasType.flipSig]

/-- `zip (map f xs) ys = map (λ p . (f (pr1 p), pr2 p)) (zip xs ys)` is not derivable: the
left shows `(false, true)`, `f` applied at the start, the right `(true, true)`, `f` applied
again at `κ₂`. -/
theorem zipMap_not_derivable :
    [f : BoolT ⟶ BoolT, xs : BoolT.sig, ys : BoolT.sig] ⊬[Δ_heads]
      zip {BoolT} {BoolT} (map {BoolT} f xs) ys =
        map {BoolT ⨂ BoolT} (λ p . (f (pr1 p), pr2 p)) (zip {BoolT} {BoolT} xs ys) ⦂
        (BoolT ⨂ BoolT).sig :=
  .of_heads (τ := τ_heads) (h₁ := pair (in2 unit) (in1 unit)) (h₂ := pair (in1 unit) (in1 unit))
    ⟨by eq_tc, by eq_tc⟩ (HasType.natCtx rfl rfl)

-----------------------------------
-- `sample` after `map`          --
-----------------------------------

/-- `sample (map g xs) ys = map (λ p . (g (pr1 p), pr2 p)) (sample xs ys)` is not
derivable: the left shows `(false, true)`, `g` applied at the start, the right
`(true, true)`, `g` applied at `κ₂`. -/
theorem sampleMapFst_not_derivable :
    [g : BoolT ⟶ BoolT, xs : BoolT.sig, ys : BoolT.sig] ⊬[Δ_heads]
      sample {BoolT} {BoolT} (map {BoolT} g xs) ys =
        map {BoolT ⨂ BoolT} (λ p . (g (pr1 p), pr2 p)) (sample {BoolT} {BoolT} xs ys) ⦂
        (BoolT ⨂ BoolT).sig :=
  .of_heads (τ := τ_heads) (h₁ := pair (in2 unit) (in1 unit)) (h₂ := pair (in1 unit) (in1 unit))
    ⟨by eq_tc, by eq_tc⟩ (HasType.natCtx rfl rfl)

-----------------------------------
-- `map` after `switchAt`        --
-----------------------------------

/-- Both signals constant, the switch at `κ₂`. -/
def Term.mapSwitchAtCtx : Term :=
  [rz| h ⊢
    let ws = ~(flipSig (wait (chan κ₁))) in
    let xs = false ::{BoolT} never in
    let ys = false ::{BoolT} never in
    h (wait (chan κ₂)) ys xs (λ _ . head ws)]

lemma HasType.mapSwitchAtCtx {Δ : ChanCtx} : 𝟭 ∈ Δ.lookup κ₁ → 𝟭 ∈ Δ.lookup κ₂ →
    [Ⓔ 𝟭 ⟶ BoolT.sig ⟶ BoolT.sig ⟶ (BoolT ⟶ BoolT) ⟶ BoolT.sig] ⊢[Δ]
      Term.mapSwitchAtCtx ⦂ BoolT.sig := by
  intro hκ₁ hκ₂
  type_check [Term.mapSwitchAtCtx] using [HasType.flipSig]

/-- `map f (switchAt xs ys d) = switchAt (map f xs) (map f ys) d` is not derivable: the left
shows `true`, `f` applied at the switch, the right `false`, `f` applied at the start. -/
theorem mapSwitchAt_not_derivable :
    [f : BoolT ⟶ BoolT, xs : BoolT.sig, ys : BoolT.sig, d : Ⓔ 𝟭] ⊬[Δ_heads]
      map {BoolT} f (switchAt {BoolT} xs ys d) =
        switchAt {BoolT} (map {BoolT} f xs) (map {BoolT} f ys) d ⦂ BoolT.sig :=
  .of_heads (τ := τ_heads) (h₁ := in1 unit) (h₂ := in2 unit) ⟨by eq_tc, by eq_tc⟩
    (HasType.mapSwitchAtCtx rfl rfl)
