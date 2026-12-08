import Examples.Machine.Newchan.ChanRuns

/-!
Counterexamples to laws about the `interleave` of an event with itself,
for an event `xs` whose advance allocates: `interleave f xs xs` advances
`xs` twice, the right-hand sides once. They hold at `tail xs` and other
stable events with `select e e = (λ x . both x x) ▹ e`.
-/

open Term Typ RizzoNotation

-------------------------------------------------
-- `interleave f xs xs = map (λ x . f x x) ▹ xs` --
-------------------------------------------------

/-- The hole applied to an event firing at each `κ₁` with a pair of new
channels, and a function keeping the first channel of each pair. -/
def Term.interleaveSelfCtx : Term :=
  [rz| h ⊢ (newchan {𝟭}, newchan {𝟭}) ::{ChanT2}
    h (mkSig {ChanT2} ((λ _ . (newchan {𝟭}, newchan {𝟭})) ▹ wait (chan κ₁)))
      (λ a b . (pr1 a, pr1 b))]

lemma HasType.interleaveSelfCtx {Δ : ChanCtx} : 𝟭 ∈ Δ.lookup κ₁ →
    [Ⓔ ChanT2.sig ⟶ (ChanT2 ⟶ ChanT2 ⟶ ChanT2) ⟶ Ⓔ ChanT2.sig] ⊢[Δ] Term.interleaveSelfCtx ⦂
      ChanT2.sig := by
  intro hκ₁
  type_check [Term.interleaveSelfCtx] using [HasType.mkSig, HasType.fmapE]

/-- `interleave f xs xs = map (λ x . f x x) ▹ xs` fails: two channels vs
one channel twice. -/
theorem interleaveSelf_not_derivable :
    [f : ChanT2 ⟶ ChanT2 ⟶ ChanT2, xs : Ⓔ ChanT2.sig] ⊬[Δ_heads]
        interleave {ChanT2} f xs xs = delay (map {ChanT2} (λ x . f x x)) ⧁ xs ⦂ Ⓔ ChanT2.sig :=
  .of_shown (τ := τ_one) (p₁ := [0, 1]) (p₂ := [0, 0]) ⟨by eq_tc, by eq_tc⟩
    (HasType.interleaveSelfCtx rfl)

---------------------------------------------
-- `interleave (λ x _ . x) xs xs = xs`     --
---------------------------------------------

/-- The hole applied to an event that allocates the channel its signal
waits on. -/
def Term.interleaveIdemCtx : Term := [rz| h ⊢ newchan {𝟭} ::{ChanT} h ~Term.ownChanEv]

def Term.interleaveIdemL : Term := [rz| λ xs . interleave {ChanT} (λ x y . x) xs xs]

lemma HasType.interleaveIdemCtx {Δ : ChanCtx} : 𝟭 ∈ Δ.lookup κ₁ →
    [Ⓔ ChanT.sig ⟶ Ⓔ ChanT.sig] ⊢[Δ] Term.interleaveIdemCtx ⦂ ChanT.sig := by
  intro hκ₁
  type_check [Term.interleaveIdemCtx] using [HasType.ownChanEv]

/-- An event on `κ₁`, then on the left's channel `4` (its second signal),
which no renaming can relate. -/
def interleaveIdemStrategy : Strategy := .both κ₁ κ₁ (.left 4 .stop fun _ => .stop)

/-- `interleave (λ x _ . x) xs xs = xs` fails in the game: the left's
second signal waits on a channel the right does not have. -/
theorem interleaveIdem_not_derivable :
    [xs : Ⓔ ChanT.sig] ⊬[Δ_heads] interleave {ChanT} (λ x y . x) xs xs = xs ⦂ Ⓔ ChanT.sig :=
  .of_game (σ := interleaveIdemStrategy) (n := 2) ⟨by eq_tc, by eq_tc⟩
    (HasType.interleaveIdemCtx rfl)

---------------------------------------------
-- With channels that no output shows      --
---------------------------------------------

/-- As `Term.ownChanEv`, but the signal does not show the channel it
waits on. -/
def Term.hiddenChanEv : Term :=
  [rz| (λ _ . let c = newchan {𝟭} in
          newchan {𝟭} ::{ChanT} mkSig {ChanT} ((λ _ . newchan {𝟭}) ▹ wait c))
        ▹ wait (chan κ₁)]

def Term.interleaveIdemHiddenCtx : Term := [rz| h ⊢ newchan {𝟭} ::{ChanT} h ~Term.hiddenChanEv]

/-- An event on `κ₁`, then on whichever of the left's channels `5`, `3`
the renaming leaves unrelated. -/
def interleaveIdemHiddenStrategy : Strategy :=
  .both κ₁ κ₁ (.left 5 .stop fun _ => .left 3 .stop fun _ => .stop)

/-- The idempotence law fails even when no output shows the channels the
signals wait on. -/
theorem interleaveIdem_hidden_game :
    Reflect.gameF 1000 interleaveIdemHiddenStrategy 2
      (Term.interleaveIdemHiddenCtx.sub Term.interleaveIdemL)
      (Term.interleaveIdemHiddenCtx.sub Term.sameFn) Δ_heads = true := by
  decide +kernel
