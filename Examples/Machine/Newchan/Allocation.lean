import Examples.Machine.Newchan.ChanRuns

/-!
Equations about channel allocation that fail: an allocation may not be
duplicated, and a wait on a channel only the program has is not dead,
since the environment may send an event on any channel.
-/

open Term Typ RizzoNotation

-----------------------------------
-- Duplicating an allocation     --
-----------------------------------

/-- `let c = newchan in (c, c) = (newchan, newchan)` fails. -/
theorem newchanDup_not_derivable :
    Refuted Δ_heads [] [rz| (λ c . (c, c)) (newchan {𝟭})]
      [rz| (newchan {𝟭}, newchan {𝟭})] ChanT2 :=
  .of_shown (k := x₀) (p₁ := [0, 0]) (p₂ := [0, 1]) ⟨by eq_tc, by eq_tc⟩ (.var rfl)

-----------------------------------
-- A wait on a private channel   --
-----------------------------------

/-- Shows a channel, and another once the `Ⓔ`-value in the hole fires. -/
def Term.firesCtx : Term :=
  [rz| e ⊢ newchan {𝟭} ::{ChanT} ((λ _ . newchan {𝟭} ::{ChanT} never) ▹ e)]

lemma HasType.firesCtx {Δ} : [Ⓔ 𝟭] ⊢[Δ] Term.firesCtx ⦂ ChanT.sig := by
  type_check [Term.firesCtx] using [HasType.fmapE]

/-- An event on the left's channel `3`, which the wait is on and no
renaming can relate. -/
def privateWaitStrategy : Strategy := .left 3 .stop fun _ => .stop

/-- `wait newchan = never` fails in the game, by an event on the wait's
private channel. -/
theorem privateWait_not_derivable :
    Refuted Δ_heads [] [rz| wait (newchan {𝟭})]
      [rz| never] (Ⓔ 𝟭) :=
  .of_game (σ := privateWaitStrategy) (n := 1) ⟨by eq_tc, by eq_tc⟩ HasType.firesCtx
