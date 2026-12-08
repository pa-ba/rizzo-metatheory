import Examples.Machine.Newchan.Allocation

/-!
Counterexamples to rules of the equational theory without their side
conditions (β beyond the argument's duplicability, `case`, `select_diag`,
`watch_map_mkSig`, laws at non-stable terms). Each holds without
`newchan`; with it, the two sides allocate a different number of times.
-/

open Term Typ RizzoNotation

--------------------------------------------
-- β at a signal that is used twice       --
--------------------------------------------

/-- A signal showing `κ₁`, then a new channel at each event on `κ₁`. -/
def Term.freshSig : Term :=
  [rz| chan κ₁ ::{ChanT} mkSig {ChanT} ((λ _ . newchan {𝟭}) ▹ wait (chan κ₁))]

/-- `(λ x . (x, x)) (s :: t) = (s :: t, s :: t)` fails for a stored tail
`t` that allocates: after one event, one channel twice vs two channels. -/
theorem sigDup_not_derivable :
    Refuted Δ_heads [] [rz| (λ x . (x, x)) ~Term.freshSig]
      [rz| (~Term.freshSig, ~Term.freshSig)] (ChanT.sig ⨂ ChanT.sig) :=
  .of_shown (k := x₀) (τ := τ_one) (p₁ := [0, 0]) (p₂ := [0, 1]) ⟨by eq_tc, by eq_tc⟩ (.var rfl)

--------------------------------------------
-- β at a call that is used twice         --
--------------------------------------------

/-- The hole applied to a function that allocates on each call. -/
def Term.appDupCtx : Term := [rz| h ⊢ h ~Term.freshFn]

lemma HasType.appDupCtx {Δ} : [(𝟭 ⟶ ChanT) ⟶ ChanT2] ⊢[Δ] Term.appDupCtx ⦂ ChanT2 := by
  type_check [Term.appDupCtx] using [HasType.freshFn]

/-- `(λ x . (x, x)) (f unit) = (f unit, f unit)` fails: one call vs two
of an allocating `f`. -/
theorem appDup_not_derivable :
    [f : 𝟭 ⟶ ChanT] ⊬[Δ_heads] (λ x . (x, x)) (f unit) = (f unit, f unit) ⦂ ChanT2 :=
  .of_shown (p₁ := [0, 0]) (p₂ := [0, 1]) ⟨by eq_tc, by eq_tc⟩ HasType.appDupCtx

--------------------------------------------
-- β at a function that is used twice     --
--------------------------------------------

/-- A function `𝟭 ⟶ Bool` reading a signal on a private channel: `false`
until an event on it, then `true`. -/
def Term.privateFn : Term :=
  [rz| let c = newchan {𝟭} in
       let s = false ::{BoolT} ((λ _ . true ::{BoolT} never) ▹ wait c) in
       λ _ . head s]

/-- Calls both functions of the pair at the start and at each event on
`κ₁`, showing `κ₁` for `true` and `κ₂` for `false`. -/
def Term.fnDupCtx : Term :=
  [rz| h ⊢ let p = h in
           let obs = λ _ . (case (pr1 p) unit of in1 a . chan κ₁ | in2 b . chan κ₂,
                            case (pr2 p) unit of in1 a . chan κ₁ | in2 b . chan κ₂) in
           obs unit ::{ChanT2} mkSig {ChanT2} (obs ▹ wait (chan κ₁))]

lemma HasType.fnDupCtx {Δ : ChanCtx} : 𝟭 ∈ Δ.lookup κ₁ → 𝟭 ∈ Δ.lookup κ₂ →
    [(𝟭 ⟶ BoolT) ⨂ (𝟭 ⟶ BoolT)] ⊢[Δ] Term.fnDupCtx ⦂ ChanT2.sig := by
  intro hκ₁ hκ₂
  type_check [Term.fnDupCtx] using [HasType.mkSig, HasType.fmapE]

/-- Send an event on whichever of the right's channels `2`, `3` is left
unpaired, flipping one copy, then an event on `κ₁`. -/
def fnDupStrategy : Strategy :=
  .right 3 (.both κ₁ κ₁ .stop) fun _ => .right 2 (.both κ₁ κ₁ .stop) fun _ => .stop

/-- `(λ x . (x, x)) u = (u, u)` fails for a function `u` capturing a
signal on a channel it allocated: a function type is no value type. -/
theorem fnDup_not_derivable :
    Refuted Δ_heads [] [rz| (λ x . (x, x)) ~Term.privateFn]
      [rz| (~Term.privateFn, ~Term.privateFn)] ((𝟭 ⟶ BoolT) ⨂ (𝟭 ⟶ BoolT)) :=
  .of_game (σ := fnDupStrategy) (n := 2) ⟨by eq_tc, by eq_tc⟩ (HasType.fnDupCtx rfl rfl)

--------------------------------------------
-- `case` at a payload that is used twice --
--------------------------------------------

/-- `case in1 newchan of in1 x . (x, x) | in2 y . (y, y) = (newchan, newchan)`
fails: by `case_in1` it is the equation of `newchanDup_not_derivable`. -/
theorem caseDup₁_not_derivable :
    Refuted Δ_heads [] [rz| case in1 (newchan {𝟭}) of in1 x . (x, x) | in2 y . (y, y)]
      [rz| (newchan {𝟭}, newchan {𝟭})] ChanT2 := by
  refine newchanDup_not_derivable.of_eq ?_ (.refl (by eq_tc))
  eq_step [case_in1]

/-- `case in2 newchan of in1 x . (x, x) | in2 y . (y, y) = (newchan, newchan)`
fails: by `case_in2` it is the equation of `newchanDup_not_derivable`. -/
theorem caseDup₂_not_derivable :
    Refuted Δ_heads [] [rz| case in2 (newchan {𝟭}) of in1 x . (x, x) | in2 y . (y, y)]
      [rz| (newchan {𝟭}, newchan {𝟭})] ChanT2 := by
  refine newchanDup_not_derivable.of_eq ?_ (.refl (by eq_tc))
  eq_step [case_in2]

--------------------------------------------
-- `select d d`                           --
--------------------------------------------

/-- What `select` of two events of channels returns. -/
abbrev SelT : Typ := (ChanT ⨁ ChanT) ⨁ (ChanT ⨂ ChanT)

/-- The hole applied to an `Ⓔ`-value that allocates when it fires (at `κ₁`);
shows the two channels of the result. -/
def Term.selectDiagCtx : Term :=
  [rz| h ⊢ (newchan {𝟭}, newchan {𝟭}) ::{ChanT2} mkSig {ChanT2}
    ((λ r . case r of left a . (a, a) | right b . (b, b) | both a b . (a, b))
      ▹ h (~Term.freshFn ▹ wait (chan κ₁)))]

lemma HasType.selectDiagCtx {Δ : ChanCtx} : 𝟭 ∈ Δ.lookup κ₁ →
    [Ⓔ ChanT ⟶ Ⓔ SelT] ⊢[Δ] Term.selectDiagCtx ⦂ ChanT2.sig := by
  intro hκ₁
  type_check [Term.selectDiagCtx] using [HasType.mkSig, HasType.fmapE, HasType.freshFn]

/-- `select d d = (λ x . both x x) ▹ d` fails for an event variable `d`:
the left advances `d` twice. (It holds at `tail xs`.) -/
theorem selectDiag_not_derivable :
    [d : Ⓔ ChanT] ⊬[Δ_heads] select d d = delay (λ x . both x x) ⧁ d ⦂ Ⓔ SelT :=
  .of_shown (τ := τ_one) (p₁ := [0, 1]) (p₂ := [0, 0]) ⟨by eq_tc, by eq_tc⟩
    (HasType.selectDiagCtx rfl)

--------------------------------------------
-- Naturality of `watch`                  --
--------------------------------------------

/-- The hole applied to a signal present at each event on `κ₁` and an allocating
function; two signals hold the resulting `Ⓔ`-value (`Newchan/Filter.lean` refutes the
equation between `Ⓔ`-values). -/
def Term.watchMapStCtx : Term :=
  heldTwice [rz| h ⊢ h ~Term.justSig ~Term.freshFn]

lemma HasType.watchMapStCtx {Δ : ChanCtx} : 𝟭 ∈ Δ.lookup κ₁ →
    [(MaybeT 𝟭).sig ⟶ (𝟭 ⟶ ChanT) ⟶ Ⓔ ChanT.sig] ⊢[Δ] Term.watchMapStCtx ⦂
      ChanT.sig ⨂ ChanT.sig := by
  intro hκ₁
  type_check [Term.watchMapStCtx] using [HasType.heldTwice, HasType.justSig, HasType.freshFn]

/-- The rule `watch_map_mkSig` fails as an equation: it is sound only under
ownership, the `Ⓔ`-value stored as the tail of one signal. -/
theorem watchMapSt_not_derivable :
    [f : 𝟭 ⟶ ChanT, xs : (MaybeT 𝟭).sig] ⊬[Δ_heads]
        mkSig {ChanT} (f ▹ watch xs) =
          mkSig {ChanT} (watch (map {MaybeT ChanT} (fmapMaybe f) xs)) ⦂
        Ⓔ ChanT.sig :=
  .of_shown (τ := τ_one) (p₁ := [0, 1]) (p₂ := [0, 0]) ⟨by eq_tc, by eq_tc⟩
    (HasType.watchMapStCtx rfl)

--------------------------------------------
-- A law at a term that it uses twice     --
--------------------------------------------

/-- The hole applied to `κ₁` and an event whose signal waits on a channel
it allocates; shows that signal's head at each firing. -/
def Term.tailSelfCtx : Term :=
  [rz| h ⊢ newchan {𝟭} ::{ChanT} mkSig {ChanT} ((λ s . head s) ▹ h (chan κ₁) ~Term.ownChanEv)]

lemma HasType.tailSelfCtx {Δ : ChanCtx} : 𝟭 ∈ Δ.lookup κ₁ →
    [ChanT ⟶ Ⓔ ChanT.sig ⟶ Ⓔ ChanT.sig] ⊢[Δ] Term.tailSelfCtx ⦂ ChanT.sig := by
  intro hκ₁
  type_check [Term.tailSelfCtx] using [HasType.mkSig, HasType.fmapE, HasType.ownChanEv]

/-- An event on `κ₁`, then on the channel `3` that both machines show. -/
def tailSelfStrategy : Strategy := .both κ₁ κ₁ (.both 3 3 .stop)

/-- `tail (x :: d) = (x :: d) @ tail (x :: d)` fails: the right allocates
two signals, which wait on different channels. -/
theorem tailSelfSig_not_derivable :
    [d : Ⓔ ChanT.sig, x : ChanT] ⊬[Δ_heads]
        tail (x ::{ChanT} d) = (x ::{ChanT} d) @ tail (x ::{ChanT} d) ⦂ Ⓔ ChanT.sig :=
  .of_game (σ := tailSelfStrategy) (n := 2) ⟨by eq_tc, by eq_tc⟩ (HasType.tailSelfCtx rfl)
