import AsyncRaTT.Embedding.Adequacy

/-!
Trace equality for the Async RaTT → Rizzo translation. Inputs are in reverse
order, so the trace follows by applying adequacy to every suffix of the input.
-/

namespace AsyncRaTT

/-- What is observed of the run of `t` on the input `es` (in reverse
order): the latest values of the output signals, and which of them the
last event updated. -/
def Observes (t : Term) (es : List Event) (o : List Term × List Bool) : Prop :=
  ∃ s, Steps t es o.1 o.2 s

lemma Observes.determ {t es} {o o' : List Term × List Bool} :
    Observes t es o → Observes t es o' → o = o' := by
  rintro ⟨s, S⟩ ⟨s', S'⟩
  obtain ⟨h₁, h₂, -⟩ := S.determ S'
  exact Prod.ext h₁ h₂

/-- The output trace of `t` on `es`: the observation after every prefix of the
input, both in reverse order. -/
def Trace (t : Term) : List Event → List (List Term × List Bool) → Prop :=
  Traces (Observes t)

lemma Trace.determ {t es} {os os' : List (List Term × List Bool)} :
    Trace t es os → Trace t es os' → os = os' :=
  Traces.determ (Obs := Observes t) (fun _ _ _ => Observes.determ)

end AsyncRaTT

namespace ToRizzo

/-- The translation of one Async RaTT observation. -/
def trOut (o : List AsyncRaTT.Term × List Bool) : List Term × List Bool :=
  (o.1.map translate, o.2)

/-- Adequacy for the input `es`, as one observation of both machines. -/
lemma translate_observes {Δ T As t} {es : List AsyncRaTT.Event} : Δ.ValueTypes → T.IsSigs As →
    AsyncRaTT.HasType Δ .nil t T → (∀ e ∈ es, e.WellTyped Δ) →
    ∃ o, AsyncRaTT.Observes t es o ∧
      SigObserves (translate t) (trChanCtx Δ) (es.map trEvent) (trOut o) := by
  intro hΔ hSigs Ty hes
  obtain ⟨vs, bs, ls, ηA, r, Ls, ηR, Δr, SA, SR, SL, I⟩ :=
    adequacy_run (N := es.length + 1) hΔ hSigs Ty es hes (by omega)
  obtain ⟨Wl, -, hnow, -, C⟩ := I
  exact ⟨(vs, bs), ⟨(ls, ηA), SA⟩, ⟨r, ηR, Δr, Ls, SR, SL, hnow ▸ C.out⟩⟩

/-- **Trace preservation**: the two machines have output traces, and the
Rizzo one is the translation of the Async RaTT one. -/
theorem translate_trace {Δ T As t} {es : List AsyncRaTT.Event} : Δ.ValueTypes → T.IsSigs As →
    AsyncRaTT.HasType Δ .nil t T → (∀ e ∈ es, e.WellTyped Δ) →
    ∃ os, AsyncRaTT.Trace t es os ∧
      SigTrace (translate t) (trChanCtx Δ) (es.map trEvent) (os.map trOut) := by
  intro hΔ hSigs Ty
  induction es with
  | nil =>
    intro hes
    obtain ⟨o, hO, hR⟩ := translate_observes hΔ hSigs Ty hes
    exact ⟨[o], .cons hO .nil, .cons hR .nil⟩
  | cons e es' ih =>
    intro hes
    obtain ⟨os, hOs, hRs⟩ := ih fun e' h => hes e' (by simp [h])
    obtain ⟨o, hO, hR⟩ := translate_observes hΔ hSigs Ty hes
    refine ⟨o :: os, ?_, ?_⟩
    · simpa [AsyncRaTT.Trace, Traces, List.tails_cons] using List.Forall₂.cons hO hOs
    · simpa [SigTrace, Traces, List.map_cons, List.tails_cons] using List.Forall₂.cons hR hRs

/-- **Trace equality**: any output traces of the two machines agree under `trOut`. -/
theorem translate_trace_eq {Δ T As t} {es : List AsyncRaTT.Event}
    {os : List (List AsyncRaTT.Term × List Bool)} {rs : List (List Term × List Bool)} :
    Δ.ValueTypes → T.IsSigs As → AsyncRaTT.HasType Δ .nil t T → (∀ e ∈ es, e.WellTyped Δ) →
    AsyncRaTT.Trace t es os → SigTrace (translate t) (trChanCtx Δ) (es.map trEvent) rs →
    rs = os.map trOut := by
  intro hΔ hSigs Ty hes hOs hRs
  obtain ⟨os', hOs', hRs'⟩ := translate_trace hΔ hSigs Ty hes
  rw [hOs.determ hOs']
  exact hRs.determ hRs'

end ToRizzo
