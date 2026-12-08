import Examples.Machine.Common
import Rizzo.GarbageCollection

/-!
A run that a collection changes: `deadSig` drops a signal whose tail
allocates a channel on advance, so the plain run ends with one channel
more than a run that frees the signal first. Collected and plain runs
agree at most up to the names of allocated channels.
-/

open Term Typ RizzoNotation

/-- The one input channel, of type `𝟭`. -/
def Δ_dead : ChanCtx := (∅ : ChanCtx).concat κ₁ 𝟭 (by fresh_loc)

/-- Drops a signal whose tail allocates a channel when it advances. -/
def Term.deadSig : Term :=
  [rz| pr1 (unit, unit ::{𝟭} (delay (λ _ . (λ _ . unit ::{𝟭} never) (newchan {𝟭})) ⧁ wait (chan κ₁)))]

lemma HasType.deadSig : ⊢[Δ_dead] Term.deadSig ⦂ 𝟭 := by
  have hκ : 𝟭 ∈ Δ_dead.lookup κ₁ := rfl
  type_check [Term.deadSig]

/-- The plain run allocates: after one event it has a channel more. -/
theorem deadSig_reacts {r} : (Term.deadSig, Δ_dead) [[κ₁ ↦ Term.unit]]⤳ r →
    r.1 = Term.unit ∧ r.2.keys = [1, κ₁] := by
  intro R
  have h : (Reflect.reactsF 1000 Term.deadSig Δ_dead [κ₁ ↦ Term.unit]).map
      (fun r => (r.1, r.2.keys)) = some (Term.unit, [1, κ₁]) := by decide +kernel
  obtain ⟨r', hr', hr⟩ := Option.map_eq_some_iff.mp h
  rw [Reacts.determ R (Reflect.reactsF_sound hr')]
  simpa using hr

/-- A run that frees the dead signal first ends with the context it started with. -/
theorem deadSig_reactsGc : (Term.deadSig, Δ_dead) [[κ₁ ↦ Term.unit]]⤳ᵍᶜ (Term.unit, Δ_dead) := by
  have h : (Reflect.initF 1000 Term.deadSig Δ_dead).map (fun r => (r.1.val, r.2.2.keys)) =
      some (Term.unit, [κ₁]) := by decide +kernel
  obtain ⟨⟨v, η, Δ'⟩, hr, hr'⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at hr'
  obtain ⟨hv, hΔ⟩ := hr'
  have I := Reflect.initF_sound hr
  have hΔ' : Δ' = Δ_dead := by
    have hl : Δ'.entries.length = 1 := by simpa [AList.keys, List.keys] using congrArg List.length hΔ
    cases I with | init R => exact (AList.ext (R.incr.chans.eq_of_length (by rw [hl]; rfl))).symm
  subst hΔ'
  -- `unit` refers to no signal, so dropping every signal is a safe collection
  have G : SafeGc v (∅ ✓[by simp [AList.Disjoint]] η) (∅ ✓[by simp [AList.Disjoint]] ∅) :=
    ⟨AList.refl _, AList.le_empty _, by simp [hv, Term.locs],
      fun _ _ hs => by simp [AList.lookup] at hs⟩
  have S : (Term.deadSig, Δ_dead) [[κ₁ ↦ Term.unit]]⟹+ᵍᶜ (v, ∅, Δ_dead) :=
    .react (.init I) (Reflect.unitEvent_sound rfl) (.react (.gc G .nil))
  have := ReactsGc.reacts S
  rwa [hv, heapSub_eq_locListSub] at this
