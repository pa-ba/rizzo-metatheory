import Examples.Machine.HeadRuns

/-!
Counterexamples to four laws whose two sides always hold the same value
but are updated at different moments (different clocks). The observer
`clockObs` sees the clock through the tail; the laws are refuted at `𝟭`.
-/

open Term Typ RizzoNotation

------------------
-- The observer --
------------------

/-- `false` until the signal in the hole is first updated, `true` after. -/
def Term.clockObs (X : Term) : Term := [rz| let s = ~X in ~(flipSig [rz| s ⊢ tail s])]

------------------------------------------
-- `map (λ p . pr1 p) (zip xs ys) = xs` --
------------------------------------------

/-- The hole applied to `ys`, updated on `κ₁`, and `xs`, never updated. -/
def Term.mapFstZipCtx : Term :=
  clockObs [rz| h ⊢ h (unit ::{𝟭} mkSig {𝟭} (wait (chan κ₁))) (unit ::{𝟭} never)]

lemma HasType.mapFstZipCtx {Δ : ChanCtx} : 𝟭 ∈ Δ.lookup κ₁ →
    [𝟭.sig ⟶ 𝟭.sig ⟶ 𝟭.sig] ⊢[Δ] Term.mapFstZipCtx ⦂ BoolT.sig := by
  intro hκ₁
  type_check [Term.mapFstZipCtx, Term.clockObs] using [HasType.flipSig, HasType.mkSig]

/-- `map (λ p . pr1 p) (zip xs ys) = xs` is not derivable: the left shows `true`, the `zip`
updated with `ys`, the right `false`, `xs` never updated. -/
theorem mapFstZip_not_derivable :
    [xs : 𝟭.sig, ys : 𝟭.sig] ⊬[Δ_heads]
        map {𝟭} (λ p . pr1 p) (zip {𝟭} {𝟭} xs ys) = xs ⦂ 𝟭.sig :=
  .of_heads (τ := τ_heads) (h₁ := in1 unit) (h₂ := in2 unit) ⟨by eq_tc, by eq_tc⟩
    (HasType.mapFstZipCtx rfl)

-----------------------------
-- `switchAt xs xs d = xs` --
-----------------------------

/-- The hole applied to `d = wait κ₁` and `xs`, never updated. -/
def Term.switchAtSelfCtx : Term := clockObs [rz| h ⊢ h (wait (chan κ₁)) (unit ::{𝟭} never)]

lemma HasType.switchAtSelfCtx {Δ : ChanCtx} : 𝟭 ∈ Δ.lookup κ₁ →
    [Ⓔ 𝟭 ⟶ 𝟭.sig ⟶ 𝟭.sig] ⊢[Δ] Term.switchAtSelfCtx ⦂ BoolT.sig := by
  intro hκ₁
  type_check [Term.switchAtSelfCtx, Term.clockObs] using [HasType.flipSig]

/-- `switchAt xs xs d = xs` is not derivable: the left shows `true`, the `switch` updated
when `d` fires, the right `false`, `xs` never updated. -/
theorem switchAtSelf_not_derivable :
    [xs : 𝟭.sig, d : Ⓔ 𝟭] ⊬[Δ_heads] switchAt {𝟭} xs xs d = xs ⦂ 𝟭.sig :=
  .of_heads (τ := τ_heads) (h₁ := in1 unit) (h₂ := in2 unit) ⟨by eq_tc, by eq_tc⟩
    (HasType.switchAtSelfCtx rfl)

----------------------------------------------------------------------------
-- `map (λ _ . c) xs = const c` and `scan (λ acc _ . acc) b xs = const b` --
----------------------------------------------------------------------------

/-- The hole applied to `xs`, updated on `κ₁`, and `unit`. -/
def Term.constCtx : Term := clockObs [rz| h ⊢ h (unit ::{𝟭} mkSig {𝟭} (wait (chan κ₁))) unit]

lemma HasType.constCtx {Δ : ChanCtx} : 𝟭 ∈ Δ.lookup κ₁ →
    [𝟭.sig ⟶ 𝟭 ⟶ 𝟭.sig] ⊢[Δ] Term.constCtx ⦂ BoolT.sig := by
  intro hκ₁
  type_check [Term.constCtx, Term.clockObs] using [HasType.flipSig, HasType.mkSig]

/-- `map (λ _ . c) xs = const c` is not derivable: the left shows `true`, updated with `xs`,
the right `false`, `const c` never updated. -/
theorem mapConstFn_not_derivable :
    [c : 𝟭, xs : 𝟭.sig] ⊬[Δ_heads] map {𝟭} (λ _ . c) xs = const {𝟭} c ⦂ 𝟭.sig :=
  .of_heads (τ := τ_heads) (h₁ := in1 unit) (h₂ := in2 unit) ⟨by eq_tc, by eq_tc⟩
    (HasType.constCtx rfl)

/-- `scan (λ acc _ . acc) b xs = const b` is not derivable: the left shows `true`, updated
with `xs`, the right `false`. -/
theorem scanKeepAcc_not_derivable :
    [b : 𝟭, xs : 𝟭.sig] ⊬[Δ_heads] scan {𝟭} (λ acc _ . acc) b xs = const {𝟭} b ⦂ 𝟭.sig :=
  .of_heads (τ := τ_heads) (h₁ := in1 unit) (h₂ := in2 unit) ⟨by eq_tc, by eq_tc⟩
    (HasType.constCtx rfl)
