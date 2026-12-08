import AsyncRaTT.Embedding.Trace

/-!
Bisimilarity of an Async RaTT program and its Rizzo translation, a reading of
trace equality since both machines are deterministic and productive. Async
RaTT states carry the current outputs, as it produces them on transitions.
-/

namespace ToRizzo

--------------------------------------------
-- The two systems                         --
--------------------------------------------

/-- An Async RaTT machine state with the current outputs and their flags. -/
abbrev AState : Type := AsyncRaTT.State × List AsyncRaTT.Term × List Bool

abbrev RState : Type := MVal × Heap × ChanCtx

/-- Async RaTT transitions, labelled by a well-typed input. -/
def AStep (Δ : AsyncRaTT.ChanCtx) (s : AState) (e : AsyncRaTT.Event) (s' : AState) : Prop :=
  e.WellTyped Δ ∧ ∃ os, AsyncRaTT.ReactStep s.1 e os s'.1 ∧
    s'.2.1 = List.zipWith (fun o v => o.getD v) os s.2.1 ∧
    s'.2.2 = os.map Option.isSome

/-- Rizzo transitions, driven by the translated input. -/
def RStep (Δ : AsyncRaTT.ChanCtx) (r : RState) (e : AsyncRaTT.Event) (r' : RState) : Prop :=
  e.WellTyped Δ ∧ ReactStep r (trEvent e) r'

def AObs (s : AState) : List AsyncRaTT.Term × List Bool := s.2

/-- The heads and tick flags of a Rizzo state's output signals. -/
def RObs (r : RState) (o : List Term × List Bool) : Prop :=
  ∃ Ls, SigLocs r.1.val Ls ∧ HeapOut r.2.1 Ls o.1 o.2

def AInit (t : AsyncRaTT.Term) (s : AState) : Prop :=
  AsyncRaTT.Steps t [] s.2.1 s.2.2 s.1

def RInit (t : Term) (Δ : ChanCtx) (r : RState) : Prop :=
  (t, Δ) [([] : List Event)]⟹+ r

--------------------------------------------
-- Bisimulation                            --
--------------------------------------------

/-- A bisimulation between the two systems, observations up to translation. -/
structure IsBisim (Δ : AsyncRaTT.ChanCtx) (R : AState → RState → Prop) : Prop where
  obs : ∀ {s r}, R s r → RObs r (trOut (AObs s))
  forth : ∀ {s r e s'}, R s r → AStep Δ s e s' → ∃ r', RStep Δ r e r' ∧ R s' r'
  back : ∀ {s r e r'}, R s r → RStep Δ r e r' → ∃ s', AStep Δ s e s' ∧ R s' r'

def Bisimilar (Δ : AsyncRaTT.ChanCtx) (s : AState) (r : RState) : Prop :=
  ∃ R, IsBisim Δ R ∧ R s r

/-- The states the two machines reach on the same input sequence. -/
def Sync (Δ : AsyncRaTT.ChanCtx) (t : AsyncRaTT.Term) (s : AState) (r : RState) : Prop :=
  ∃ es : List AsyncRaTT.Event, (∀ e ∈ es, e.WellTyped Δ) ∧
    AsyncRaTT.Steps t es s.2.1 s.2.2 s.1 ∧
    (translate t, trChanCtx Δ) [es.map trEvent]⟹+ r

theorem sync_isBisim {Δ T As t} : Δ.ValueTypes → T.IsSigs As → AsyncRaTT.HasType Δ .nil t T →
    IsBisim Δ (Sync Δ t) := by
  intro hΔ hSigs Ty
  have TT : ⊢[trChanCtx Δ] translate t ⦂ trTyp T := translate_typing Ty
  have hcons : ∀ (e : AsyncRaTT.Event) (es : List AsyncRaTT.Event), e.WellTyped Δ →
      (∀ e' ∈ es, e'.WellTyped Δ) → ∀ e' ∈ e :: es, e'.WellTyped Δ :=
    fun _ _ he hes => List.forall_mem_cons.mpr ⟨he, hes⟩
  refine ⟨?obs, ?forth, ?back⟩
  case obs =>
    rintro ⟨sA, vs, bs⟩ ⟨p, ηR, Δr⟩ ⟨es, hes, SA, SR⟩
    exact (translate_adequate hΔ hSigs Ty hes).2 vs bs sA SA p ηR Δr SR
  case forth =>
    rintro ⟨sA, vs, bs⟩ ⟨p, ηR, Δr⟩ e ⟨sA', vs', bs'⟩ ⟨es, hes, SA, SR⟩ ⟨he, os, RS, rfl, rfl⟩
    obtain ⟨hIsEvent, ηR', Δr', RR⟩ := translate_productive TT SR he
    exact ⟨(p, ηR', Δr'), ⟨he, RR⟩, e :: es, hcons e es he hes, SA.react RS,
      by simpa using SR.react hIsEvent RR⟩
  case back =>
    rintro ⟨sA, vs, bs⟩ ⟨p, ηR, Δr⟩ e r' ⟨es, hes, SA, SR⟩ ⟨he, RR⟩
    obtain ⟨vs₁, bs₁, sA₁, S₁⟩ :=
      (translate_adequate (es := e :: es) hΔ hSigs Ty (hcons e es he hes)).1
    cases S₁ with
    | react S₀ RS =>
      obtain ⟨rfl, rfl, rfl⟩ := SA.determ S₀
      have hIsEvent := IsEvent.le SR.incr_chans he.tr
      exact ⟨(sA₁, _, _), ⟨he, _, RS, rfl, rfl⟩, e :: es, hcons e es he hes, SA.react RS,
        by simpa using SR.react hIsEvent RR⟩

/-- **Bisimilarity**: a program and its translation have initial states, and
any two are bisimilar. -/
theorem translate_bisimilar {Δ T As t} : Δ.ValueTypes → T.IsSigs As →
    AsyncRaTT.HasType Δ .nil t T →
    (∃ s r, AInit t s ∧ RInit (translate t) (trChanCtx Δ) r) ∧
    ∀ s r, AInit t s → RInit (translate t) (trChanCtx Δ) r → Bisimilar Δ s r := by
  intro hΔ hSigs Ty
  refine ⟨?_, ?_⟩
  · obtain ⟨vs, bs, ls, ηA, p, Ls, ηR, Δr, SA, SR, -, -⟩ :=
      adequacy_run (N := 1) hΔ hSigs Ty [] (by simp) (by simp)
    exact ⟨((ls, ηA), vs, bs), (p, ηR, Δr), SA, SR⟩
  · intro s r hA hR
    exact ⟨Sync Δ t, sync_isBisim hΔ hSigs Ty, [], by simp, hA, hR⟩

end ToRizzo
