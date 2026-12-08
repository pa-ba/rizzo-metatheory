import Examples.WellTyped.SignalCombinators
import Examples.WellTyped.Simple

/-!
The machine-example programs.
-/

open Term Typ RizzoNotation

variable {Γ : Ctx} {Δ : ChanCtx} {H : HeapTy}

/-- The two input channels read by the example programs. -/
abbrev κ₁ : Chan := 0
abbrev κ₂ : Chan := 1

/-- `Char`, by code points. -/
abbrev CharTy : Typ := NatTy

/-- A character: the numeral of its code point. -/
abbrev Term.char (c : Char) : Term := Term.numeral c.toNat

termdef Term.sampleProg : Term :=
  let xs = zero ::{NatTy} mkSig {NatTy} (wait (chan κ₁)) in
  let ys = ~(Term.char 'a') ::{CharTy} mkSig {CharTy} (wait (chan κ₂)) in
  sample {CharTy} {NatTy} ys xs

lemma HasType.sampleProg : NatTy ∈ Δ.lookup κ₁ → CharTy ∈ Δ.lookup κ₂ →
    Γ ⊢[Δ, H] sampleProg ⦂ (CharTy ⨂ NatTy).sig := by
  intro hκ₁ hκ₂
  type_check [Term.sampleProg]

termdef Term.filterProg : Term :=
  let xs = mkSig {NatTy} (wait (chan κ₁)) in
  zero ::{NatTy} filter {NatTy} isEven xs

lemma HasType.filterProg : NatTy ∈ Δ.lookup κ₁ → Γ ⊢[Δ, H] filterProg ⦂ NatTy.sig := by
  intro hκ
  type_check [Term.filterProg] using [HasType.mkSig, HasType.filter, HasType.isEven]

termdef Term.switchProg : Term :=
  let xs = zero ::{NatTy} mkSig {NatTy} (wait (chan κ₁)) in
  let ys = mkSig {NatTy} (wait (chan κ₂)) in
  switch {NatTy} xs ys

lemma HasType.switchProg : NatTy ∈ Δ.lookup κ₁ → NatTy ∈ Δ.lookup κ₂ →
    Γ ⊢[Δ, H] switchProg ⦂ NatTy.sig := by
  intro hκ₁ hκ₂
  type_check [Term.switchProg] using [HasType.mkSig, HasType.switch]
