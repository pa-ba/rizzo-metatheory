import Examples.Machine.Newchan.ChanRuns

/-!
Counterexamples to laws about `watch`, `filter` and `filterMap` for an allocating `f`, and
to the unit law of `filter` as an equation. Each program stores the resulting `Ⓔ`-value in
two signals (`Term.heldTwice`): where `f` is applied in the advance of the `Ⓔ`-value, each
holder calls it; where it is applied in a signal inside the `Ⓔ`-value, it is called once.
-/

open Term Typ RizzoNotation

---------------------------------------------
-- `f ▹ watch xs = watch (map (fmap f) xs)` --
---------------------------------------------

/-- The hole applied to a signal present at each event on `κ₁` and an
allocating function; two signals hold the result. -/
def Term.watchFmapCtx : Term :=
  heldTwice [rz| h ⊢ mkSig {ChanT} (h ~Term.justSig ~Term.freshFn)]

lemma HasType.watchFmapCtx {Δ : ChanCtx} : 𝟭 ∈ Δ.lookup κ₁ →
    [(MaybeT 𝟭).sig ⟶ (𝟭 ⟶ ChanT) ⟶ Ⓔ ChanT] ⊢[Δ] Term.watchFmapCtx ⦂ ChanT.sig ⨂ ChanT.sig := by
  intro hκ₁
  type_check [Term.watchFmapCtx]
    using [HasType.heldTwice, HasType.mkSig, HasType.justSig, HasType.freshFn]

/-- `f ▹ watch xs = watch (map (fmap f) xs)` fails: the left calls `f` in
each advance of the event. -/
theorem watchFmap_not_derivable :
    [f : 𝟭 ⟶ ChanT, xs : (MaybeT 𝟭).sig] ⊬[Δ_heads]
        f ▹ watch xs =
          watch (map {MaybeT ChanT} (fmapMaybe f) xs) ⦂
        Ⓔ ChanT :=
  .of_shown (τ := τ_one) (p₁ := [0, 1]) (p₂ := [0, 0]) ⟨by eq_tc, by eq_tc⟩
    (HasType.watchFmapCtx rfl)

--------------------------------------------------------------------------------------
-- `(map f ▹) ∘ filter p = filterMap (λ x . if p x then just (f x) else nothing)`  --
--------------------------------------------------------------------------------------

/-- Fires at the first event on `κ₁` with a unit signal updated at each
event on `κ₁`. -/
def Term.unitsEv : Term := [rz| mkSig {𝟭} (wait (chan κ₁))]

/-- The hole applied to an always-true test, an allocating function and
`unitsEv`; two signals hold the result. -/
def Term.filterCtx : Term :=
  heldTwice [rz| h ⊢ h (λ _ . true) ~Term.freshFn ~Term.unitsEv]

lemma HasType.filterCtx {Δ : ChanCtx} {P : Typ} : P.Closed → 𝟭 ∈ Δ.lookup κ₁ →
    [(P ⟶ BoolT) ⟶ (𝟭 ⟶ ChanT) ⟶ Ⓔ 𝟭.sig ⟶ Ⓔ ChanT.sig] ⊢[Δ] Term.filterCtx ⦂
      ChanT.sig ⨂ ChanT.sig := by
  intro hP hκ₁
  type_check [Term.filterCtx, Term.unitsEv] using [HasType.heldTwice, HasType.mkSig, HasType.freshFn]

/-- `(map f ▹) ∘ filter p = filterMap (λ x . if p x then just (f x) else nothing)`
fails: on the left each holder builds its own `map f`. -/
theorem mapFilter_not_derivable :
    [f : 𝟭 ⟶ ChanT, p : 𝟭 ⟶ BoolT] ⊬[Δ_heads]
        (λ s . map {ChanT} f ▹ filter {𝟭} p s) =
          filterMap {ChanT} (λ x . if p x then just (f x) else nothing) ⦂
        Ⓔ 𝟭.sig ⟶ Ⓔ ChanT.sig :=
  .of_shown (τ := τ_one) (p₁ := [0, 1]) (p₂ := [0, 0]) ⟨by eq_tc, by eq_tc⟩
    (HasType.filterCtx .unit rfl)

/-- `map f ▹ filter p s = filterMap (λ x . if p x then just (f x) else nothing) s`
fails. -/
theorem mapFilterVar_not_derivable :
    [s : Ⓔ 𝟭.sig, f : 𝟭 ⟶ ChanT, p : 𝟭 ⟶ BoolT] ⊬[Δ_heads]
        map {ChanT} f ▹ filter {𝟭} p s =
          filterMap {ChanT} (λ x . if p x then just (f x) else nothing) s ⦂ Ⓔ ChanT.sig :=
  .of_shown (τ := τ_one) (p₁ := [0, 1]) (p₂ := [0, 0]) ⟨by eq_tc, by eq_tc⟩
    (HasType.filterCtx .unit rfl)

--------------------------------------------------------------------------
-- `filter p ∘ (map f ▹) = (map f ▹) ∘ filter (λ x . p (f x))`          --
--------------------------------------------------------------------------

/-- `filter p ∘ (map f ▹) = (map f ▹) ∘ filter (λ x . p (f x))` fails: on
the right each holder builds its own `map f`. -/
theorem filterMap_not_derivable :
    [f : 𝟭 ⟶ ChanT, p : ChanT ⟶ BoolT] ⊬[Δ_heads]
        (λ s . filter {ChanT} p (map {ChanT} f ▹ s)) =
          (λ s . map {ChanT} f ▹ filter {𝟭} (λ x . p (f x)) s) ⦂
        Ⓔ 𝟭.sig ⟶ Ⓔ ChanT.sig :=
  .of_shown (τ := τ_one) (p₁ := [0, 0]) (p₂ := [0, 1]) ⟨by eq_tc, by eq_tc⟩
    (HasType.filterCtx (by solve_wf) rfl)

/-- `filter p (map f ▹ s) = map f ▹ filter (λ x . p (f x)) s` fails, by
`λ`-abstracting `s`. -/
theorem filterMapVar_not_derivable :
    [s : Ⓔ 𝟭.sig, f : 𝟭 ⟶ ChanT, p : ChanT ⟶ BoolT] ⊬[Δ_heads]
        filter {ChanT} p (map {ChanT} f ▹ s) =
          map {ChanT} f ▹ filter {𝟭} (λ x . p (f x)) s ⦂ Ⓔ ChanT.sig :=
  ⟨⟨by eq_tc, by eq_tc⟩, fun h => filterMap_not_derivable.not_derivable
    (.lam (by solve_wf) h)⟩

-----------------------------------
-- `filter (λ _ . true) d = d`   --
-----------------------------------

/-- Fires at the first event on `κ₁` with a signal of fresh channels, each allocated in an advance. -/
def Term.freshEv : Term := [rz| mkSig {ChanT} ((λ _ . newchan {𝟭}) ▹ wait (chan κ₁))]

/-- The hole applied to `freshEv`; two signals hold the result. -/
def Term.filterTrueCtx : Term := heldTwice [rz| h ⊢ h ~Term.freshEv]

lemma HasType.filterTrueCtx {Δ : ChanCtx} : 𝟭 ∈ Δ.lookup κ₁ →
    [Ⓔ ChanT.sig ⟶ Ⓔ ChanT.sig] ⊢[Δ] Term.filterTrueCtx ⦂ ChanT.sig ⨂ ChanT.sig := by
  intro hκ₁
  type_check [Term.filterTrueCtx, Term.freshEv] using [HasType.heldTwice, HasType.mkSig]

/-- `filter (λ _ . true) d = d` fails, so the unit law holds as an owned equation only: the
left runs `d` once in its private signal, the right lets each holder run it. -/
theorem filterTrue_not_derivable :
    [d : Ⓔ ChanT.sig] ⊬[Δ_heads] filter {ChanT} (λ _ . true) d = d ⦂ Ⓔ ChanT.sig :=
  .of_shown (τ := τ_one) (p₁ := [0, 0]) (p₂ := [0, 1])
    ⟨by type_check using [HasType.filter], by eq_tc⟩ (HasType.filterTrueCtx rfl)
