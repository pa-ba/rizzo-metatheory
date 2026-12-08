import Examples.Machine.HeadRuns

/-!
Shared building blocks for the `newchan` refutations: channel types,
events, and programs that allocate channels or hold an `Ⓔ`-value twice.
-/

open Term Typ RizzoNotation

-----------------------------------
-- Building blocks of programs   --
-----------------------------------

/-- The type of the channels that the refuting programs allocate. -/
abbrev ChanT : Typ := Typ.chan 𝟭

/-- Pairs of channels. -/
abbrev ChanT2 : Typ := ChanT ⨂ ChanT

/-- The identity. -/
def Term.sameFn : Term := [rz| λ y . y]

/-- A function that allocates a channel each time it is called. -/
def Term.freshFn : Term := [rz| λ _ . newchan {𝟭}]

lemma HasType.freshFn {Γ Δ} {A : Typ} : A.Closed → Γ ⊢[Δ] Term.freshFn ⦂ A ⟶ ChanT := by
  intro hA
  type_check [Term.freshFn]

/-- The event `X` evaluated once and held by two signals, each of which
advances it itself. -/
def Term.heldTwice (X : Term) : Term :=
  [rz| let e = ~X in (newchan {𝟭} ::{ChanT} e, newchan {𝟭} ::{ChanT} e)]

lemma HasType.heldTwice {Γ Δ X} : Γ ⊢[Δ] X ⦂ Ⓔ ChanT.sig →
    Γ ⊢[Δ] Term.heldTwice X ⦂ ChanT.sig ⨂ ChanT.sig := by
  intro TX
  type_check [Term.heldTwice]

/-- A signal of `just unit`, updated at each event on `κ₁`. -/
def Term.justSig : Term :=
  [rz| just unit ::{MaybeT 𝟭} mkSig {MaybeT 𝟭} ((λ _ . just unit) ▹ wait (chan κ₁))]

lemma HasType.justSig {Γ} {Δ : ChanCtx} : 𝟭 ∈ Δ.lookup κ₁ →
    Γ ⊢[Δ] Term.justSig ⦂ (MaybeT 𝟭).sig := by
  intro hκ₁
  type_check [Term.justSig] using [HasType.mkSig, HasType.fmapE]

/-- Fires at each event on `κ₁`; each advance allocates a channel `c` and
delivers a signal showing `c`, then a new channel at each event on `c`. -/
def Term.ownChanEv : Term :=
  [rz| (λ _ . let c = newchan {𝟭} in c ::{ChanT} mkSig {ChanT} ((λ _ . newchan {𝟭}) ▹ wait c))
        ▹ wait (chan κ₁)]

lemma HasType.ownChanEv {Γ} {Δ : ChanCtx} : 𝟭 ∈ Δ.lookup κ₁ →
    Γ ⊢[Δ] Term.ownChanEv ⦂ Ⓔ ChanT.sig := by
  intro hκ₁
  type_check [Term.ownChanEv] using [HasType.mkSig, HasType.fmapE]
