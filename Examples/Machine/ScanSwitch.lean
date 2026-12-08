import Examples.Machine.HeadRuns

/-!
A counterexample to `scan f b (switch xs d) = switch (scan f b xs) (scan f b ▹ d)`:
the left keeps accumulating across the switch, the right restarts from `b`.
-/

open Term Typ RizzoNotation

/-- `f` is parity (`not acc`), `b = false`, `xs = unit :: never`, `d` fires on `κ₁`. -/
def Term.scanSwitchCtx : Term :=
  [rz| h ⊢ h (mkSig {𝟭} (wait (chan κ₁))) (unit ::{𝟭} never) false
    (λ acc _ . if acc then false else true)]

lemma HasType.scanSwitchCtx {Δ : ChanCtx} : 𝟭 ∈ Δ.lookup κ₁ →
    [Ⓔ 𝟭.sig ⟶ 𝟭.sig ⟶ BoolT ⟶ (BoolT ⟶ 𝟭 ⟶ BoolT) ⟶ BoolT.sig] ⊢[Δ]
      Term.scanSwitchCtx ⦂ BoolT.sig := by
  intro hκ₁
  type_check [Term.scanSwitchCtx] using [HasType.mkSig]

/-- `scan f b (switch xs d) = switch (scan f b xs) (scan f b ▹ d)` is not
derivable: the left shows `false`, its `scan` has seen two values, the right `true`,
the new `scan` has seen one. -/
theorem scanSwitch_not_derivable :
    [f : BoolT ⟶ 𝟭 ⟶ BoolT, b : BoolT, xs : 𝟭.sig, d : Ⓔ 𝟭.sig] ⊬[Δ_heads]
        scan {BoolT} f b (switch {𝟭} xs d) =
          switch {BoolT} (scan {BoolT} f b xs) (scan {BoolT} f b ▹ d) ⦂ BoolT.sig :=
  .of_heads (τ := τ_heads) (h₁ := in2 unit) (h₂ := in1 unit) ⟨by eq_tc, by eq_tc⟩
    (HasType.scanSwitchCtx rfl)
