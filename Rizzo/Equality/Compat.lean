import Rizzo.Equality.Signals

/-!
Compatibility lemmas for the binary fundamental property: one per typing
rule, relating `f s₁ … sₙ` to `f t₁ … tₙ` for related arguments, so they
double as validity of the congruence rules. Formers that postpone nothing
are stated for any `SubstRel`; `lam`, `delay`, `fix` need a `LaterRel`.
-/

open Typ Term

namespace Equality

-------------------------------------
-- Unfolding the later clauses     --
-------------------------------------

lemma VRel.delayA_typed {i A W t₁ t₂} :
    VRel i (Ⓐ A) W (MVal.delay t₁) (MVal.delay t₂) →
    (⊢[W.Δ₁, W.ε₁.now.type] t₁ ⦂ A) ∧ (⊢[W.Δ₂, W.ε₂.now.type] t₂ ⦂ A) := by
  intro V
  obtain ⟨_, _, e₁, e₂, T₁, T₂⟩ := V.delayA_wf
  cases e₁; cases e₂
  exact ⟨T₁, T₂⟩

/-- The obligations of two related delayed computations at a tick below `i`. -/
lemma VRel.delayA_obl {i A W t₁ t₂} :
    VRel i (Ⓐ A) W (MVal.delay t₁) (MVal.delay t₂) → ∀ {j}, j < i →
    ∀ τ W', Tick j W τ W' →
      TRel j A W' t₁ t₂ ∧ VRel j (Ⓐ A) W' (MVal.delay t₁) (MVal.delay t₂) := by
  intro V j hj
  obtain ⟨_, _, e₁, e₂, -, -, hobl⟩ := VRel.delayA_def.mp V
  cases e₁; cases e₂
  exact hobl j hj

/-- …with the two delayed computations typed in the tick world. -/
lemma VRel.delayA_obl_typed {i A W t₁ t₂} (V : VRel i (Ⓐ A) W (MVal.delay t₁) (MVal.delay t₂)) {j}
    (hj : j < i) {τ W'} : Tick j W τ W' →
    TRel j A W' t₁ t₂ ∧ (⊢{W'.ε₁} t₁ ⦂ A) ∧ (⊢{W'.ε₂} t₂ ⦂ A) := by
  intro T
  obtain ⟨h, V'⟩ := V.delayA_obl hj τ W' T
  exact ⟨h, V'.delayA_typed.1, V'.delayA_typed.2⟩

/-- Related delayed functions, evaluated and applied to related values. -/
lemma VRel.app_delayed {j C C' f₁ f₂} {P : World} {u₁ u₂ : MVal} : TRel j (C ⟶ C') P f₁ f₂ →
    VRel j C P u₁ u₂ →
    ∃ (c₁ c₂ : MVal) (P' : World),
      (Term.app f₁ u₁.val, P.ε₁) ⇓ (c₁, P'.ε₁) ∧ (Term.app f₂ u₂.val, P.ε₂) ⇓ (c₂, P'.ε₂) ∧
      World.Ext j P P' ∧ VRel j C' P' c₁ c₂ := by
  intro hf Vu
  obtain ⟨F₁, F₂, P₀, Rf₁, Rf₂, X₀, VF⟩ := hf.elim
  obtain ⟨fb₁, fb₂, rfl, rfl, -, -, happ, -⟩ := VRel.arr_def.mp VF
  obtain ⟨c₁, c₂, P', Rc₁, Rc₂, X₁, Vc⟩ :=
    (happ j le_rfl _ (World.le.refl _) X₀.wf u₁ u₂ (Vu.mono X₀.toLe)).elim
  exact ⟨c₁, c₂, P', .app Rf₁ (.value u₁.property) Rc₁, .app Rf₂ (.value u₂.property) Rc₂,
    X₀.trans X₁, Vc⟩

lemma VRel.delayE_obl {i A W} {v₁ v₂ : MVal} : VRel i (Ⓔ A) W v₁ v₂ → ∀ {j}, j < i →
    ∀ τ W', Tick j W τ W' →
      (v₁.tickedOn W'.ε₁.now τ.ev₁ = v₂.tickedOn W'.ε₂.now τ.ev₂) ∧
      (∀ e₁ e₂, τ = .both e₁ e₂ → v₁.ticked W'.ε₁.now e₁.chan = true →
        ∃ w₁ w₂ W'', World.Ext j W' W'' ∧
          (v₁, W'.ε₁) [e₁]⇘ (w₁, W''.ε₁) ∧ (v₂, W'.ε₂) [e₂]⇘ (w₂, W''.ε₂) ∧
          VRel j A W'' w₁ w₂) ∧
      VRel j (Ⓔ A) W' v₁ v₂ :=
  fun V _ hj => (VRel.delayE_def.mp V).2.2 _ hj

-------------------------------------------
-- Extending a world by one machine       --
-------------------------------------------

/-- Allocation does not change whether values related at `Ⓔ A` tick. -/
lemma VRel.ticked_le {i A W W'} {v₁ v₂ : MVal} (V : VRel i (Ⓔ A) W v₁ v₂) (h : W.le W')
    (κ₁ κ₂ : Chan) :
    v₁.val.ticked W'.ε₁.now κ₁ = v₁.val.ticked W.ε₁.now κ₁ ∧
      v₂.val.ticked W'.ε₂.now κ₂ = v₂.val.ticked W.ε₂.now κ₂ := by
  obtain ⟨T₁, T₂⟩ := V.delayE_wf
  exact ⟨(HasType.ticked_Sub T₁ h.now₁).symm, (HasType.ticked_Sub T₂ h.now₂).symm⟩

/-- Where the left of a pair related at `Ⓔ A` ticks, both advance, to related
values in an extension that is again a tick world. -/
lemma VRel.delayE_adv {i j A W W' e₁ e₂} {v₁ v₂ : MVal} : VRel i (Ⓔ A) W v₁ v₂ → j < i →
    Tick j W (.both e₁ e₂) W' → v₁.val.ticked W'.ε₁.now e₁.chan = true →
    ∃ w₁ w₂ W'', (v₁, W'.ε₁) [e₁]⇘ (w₁, W''.ε₁) ∧ (v₂, W'.ε₂) [e₂]⇘ (w₂, W''.ε₂) ∧
      VRel j A W'' w₁ w₂ ∧ Tick j W (.both e₁ e₂) W'' ∧ World.Ext j W' W'' := by
  intro V hj T h
  obtain ⟨-, adv, -⟩ := V.delayE_obl hj _ W' T
  obtain ⟨w₁, w₂, W'', X, R₁, R₂, Vw⟩ := adv e₁ e₂ rfl h
  exact ⟨w₁, w₂, W'', R₁, R₂, Vw, T.ext X R₁.extend R₂.extend, X⟩

---------------------------------
-- Values at the later types   --
---------------------------------

/-- `never` never ticks. -/
lemma VRel.never {A : Typ} : A.Closed → ∀ {i W}, VRel i (Ⓔ A) W MVal.never MVal.never := by
  intro hA
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
      intro W
      refine VRel.delayE_def.mpr ⟨.never hA, .never hA, fun j hj τ W' T => ?_⟩
      exact ⟨by rw [MVal.tickedOn_never, MVal.tickedOn_never],
        fun _ _ _ h => absurd h (by simp), ih j hj⟩

/-- Reflexivity below index `i`: what `wait` needs to relate the values two
paired events carry. -/
def ReflBelow (i : Nat) : Prop :=
  ∀ k, k < i → ∀ {Δ Γ t A}, (Γ ⊢[Δ] t ⦂ A) → Ctx.Closed Γ → LogEq Δ Γ k t t A

lemma ReflBelow.mono {i j} : ReflBelow i → j ≤ i → ReflBelow j :=
  fun h hj k hk => h k (by omega)

/-- Substitutions of channels that the world pairs are related. -/
lemma Chans.Subs.crel {W : World} {Γ} {γ₁ γ₂ : List Term} (h : Chans.Subs W.ch Γ γ₁ γ₂) (i : Nat) :
    CRel i Γ W γ₁ γ₂ := by
  induction h with
  | nil => exact .nil
  | cons hb h₁ h₂ _ ih =>
      exact .cons (p₁ := IsMValue.chan) (p₂ := IsMValue.chan)
        (VRel.chan_def.mpr ⟨_, _, rfl, rfl, hb, h₁, h₂⟩) ih

/-- `wait` on paired channels. The event values are instances of one term at
paired channels, so reflexivity below `i` relates them. -/
lemma VRel.wait {A κ₁ κ₂} :
    ∀ {i W}, ReflBelow i → W.ρ κ₁ κ₂ → W.Δ₁.lookup κ₁ = some A → W.Δ₂.lookup κ₂ = some A →
      VRel i (Ⓔ A) W (MVal.wait κ₁) (MVal.wait κ₂) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
      intro W hrefl hb hκ₁ hκ₂
      refine VRel.delayE_def.mpr
        ⟨.wait (.chan hκ₁), .wait (.chan hκ₂), fun j hj τ W' T => ?_⟩
      have hb' : W'.ρ κ₁ κ₂ := T.bij hb
      have hκ₁' : W'.Δ₁.lookup κ₁ = some A := AList.le.lookup T.chans₁ hκ₁
      have hκ₂' : W'.Δ₂.lookup κ₂ = some A := AList.le.lookup T.chans₂ hκ₂
      have tk : ∀ {κ : Chan} {η : Heap} {e : Event},
          (MVal.wait κ).ticked η e.chan = decide (e.chan = κ) := by
        intro κ η e; simp [MVal.ticked, MVal.wait, Term.ticked]
      have hch : W'.ch.Wf := World.Wf.ch T.wf
      refine ⟨?_, fun e₁ e₂ hτ htk => ?_, ih j hj (hrefl.mono hj.le) hb' hκ₁' hκ₂'⟩
      · cases τ with
        | both e₁ e₂ =>
            obtain ⟨-, -, hbe, -⟩ := T.event
            show (MVal.wait κ₁).ticked W'.ε₁.now e₁.chan = (MVal.wait κ₂).ticked W'.ε₂.now e₂.chan
            rw [tk, tk]
            exact decide_eq_decide.mpr ⟨fun h => hch.func (h ▸ hbe) hb',
              fun h => hch.inj hbe (h ▸ hb')⟩
        | left e =>
            show (MVal.wait κ₁).ticked W'.ε₁.now e.chan = false
            rw [tk]
            exact decide_eq_false fun (h : e.chan = κ₁) => T.event.2 κ₂ (by rw [h]; exact hb')
        | right e =>
            show false = (MVal.wait κ₂).ticked W'.ε₂.now e.chan
            rw [tk]
            exact (decide_eq_false fun (h : e.chan = κ₂) => T.event.2 κ₁ (by rw [h]; exact hb')).symm
      · subst hτ
        rw [tk] at htk
        have hc₁ : e₁.chan = κ₁ := of_decide_eq_true htk
        obtain ⟨-, -, hbe, A', hl₁, -, Δv, Γ, t, γ₁, γ₂, hO, hΓ, hγ, Tv, hv₁, hv₂⟩ := T.event
        have hc₂ : e₂.chan = κ₂ := hch.func (hc₁ ▸ hbe) hb'
        obtain ⟨κa, v⟩ := e₁
        obtain ⟨κb, v'⟩ := e₂
        simp only at hc₁ hc₂ hv₁ hv₂ hl₁
        subst hc₁ hc₂ hv₁ hv₂
        have hAA : A' = A := by rw [hκ₁'] at hl₁; exact (Option.some.inj hl₁).symm
        subst hAA
        have hv := hrefl j hj Tv hΓ j le_rfl W' T.wf hO γ₁ γ₂ (hγ.crel j)
        obtain ⟨w₁, w₂, W'', R₁, R₂, X, Vw⟩ := hv.elim
        exact ⟨w₁, w₂, W'', X, .wait R₁, .wait R₂, Vw⟩

/-- `select` of related values. -/
lemma VRel.select {A B : Typ} : A.Closed → B.Closed →
    ∀ {i W} {u₁ u₂ w₁ w₂ : MVal}, VRel i (Ⓔ A) W u₁ u₂ → VRel i (Ⓔ B) W w₁ w₂ →
      VRel i (Ⓔ ((A ⨁ B) ⨁ (A ⨂ B))) W (u₁.select w₁) (u₂.select w₂) := by
  intro hA hB
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
      intro W u₁ u₂ w₁ w₂ Vu Vw
      obtain ⟨Tu₁, Tu₂⟩ := Vu.delayE_wf
      obtain ⟨Tw₁, Tw₂⟩ := Vw.delayE_wf
      refine VRel.delayE_def.mpr ⟨.select hA hB Tu₁ Tw₁, .select hA hB Tu₂ Tw₂,
        fun j hj τ W' T => ?_⟩
      obtain ⟨agu, advu, persu⟩ := Vu.delayE_obl hj τ W' T
      obtain ⟨agw, advw, persw⟩ := Vw.delayE_obl hj τ W' T
      refine ⟨by rw [MVal.tickedOn_select, MVal.tickedOn_select, agu, agw],
        fun e₁ e₂ hτ htk => ?_, ih j hj persu persw⟩
      subst hτ
      simp only [TickEv.ev₁, TickEv.ev₂, MVal.tickedOn_some, MVal.ticked] at agu agw
      rw [MVal.ticked_select] at htk
      obtain ⟨Tw₁', Tw₂'⟩ := persw.delayE_wf
      cases hu : u₁.val.ticked W'.ε₁.now e₁.chan <;> cases hw : w₁.val.ticked W'.ε₁.now e₁.chan
      · simp [hu, hw] at htk
      · -- only `w` ticks
        obtain ⟨b₁, b₂, W'', hle, B₁, B₂, Vb⟩ := advw e₁ e₂ rfl hw
        refine ⟨_, _, W'', hle, .select2 (by simpa using hw) (by simp [hu])  B₁,
          .select2 (by simpa [← agw] using hw) (by simp [← agu, hu]) B₂, ?_⟩
        exact VRel.in1 (VRel.in2 Vb)
      · -- only `u` ticks
        obtain ⟨a₁, a₂, W'', hle, A₁, A₂, Va⟩ := advu e₁ e₂ rfl hu
        refine ⟨_, _, W'', hle, .select1 (by simpa using hu) (by simp [hw]) A₁,
          .select1 (by simpa [← agu] using hu) (by simp [← agw, hw]) A₂, ?_⟩
        exact VRel.in1 (VRel.in1 Va)
      · -- both tick: `u` advances first, `w` in the world that reaches
        obtain ⟨a₁, a₂, W'', A₁, A₂, Va, T'', hle⟩ := Vu.delayE_adv hj T hu
        obtain ⟨-, advw', -⟩ := Vw.delayE_obl hj _ W'' T''
        have hw' : w₁.val.ticked W''.ε₁.now e₁.chan = true := by
          rw [← HasType.ticked_Sub Tw₁' hle.now₁]; exact hw
        obtain ⟨b₁, b₂, W''', hle', B₁, B₂, Vb⟩ := advw' e₁ e₂ rfl hw'
        refine ⟨_, _, W''', hle.trans hle', .select3 (by simpa using hu) (by simpa using hw) A₁ B₁,
          .select3 (by simpa [← agu] using hu) (by simpa [← agw] using hw) A₂ B₂, ?_⟩
        exact VRel.in2 (VRel.pair (Va.mono hle'.toLe) Vb)

/-- `delay t ⊛ u` of related values. -/
lemma VRel.appE {A B} :
    ∀ {i W} {t₁ t₂ : Term} {u₁ u₂ : MVal},
      VRel i (Ⓐ (A ⟶ B)) W (MVal.delay t₁) (MVal.delay t₂) → VRel i (Ⓔ A) W u₁ u₂ →
      VRel i (Ⓔ B) W ((MVal.delay t₁).appE u₁) ((MVal.delay t₂).appE u₂) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
      intro W t₁ t₂ u₁ u₂ Vt Vu
      obtain ⟨Tt₁, Tt₂⟩ := Vt.delayA_typed
      obtain ⟨Tu₁, Tu₂⟩ := Vu.delayE_wf
      refine VRel.delayE_def.mpr ⟨.appE (.delay Tt₁) Tu₁, .appE (.delay Tt₂) Tu₂,
        fun j hj τ W' T => ?_⟩
      obtain ⟨agu, -, persu⟩ := Vu.delayE_obl hj τ W' T
      obtain ⟨-, perst⟩ := Vt.delayA_obl hj τ W' T
      refine ⟨by rw [MVal.tickedOn_appE, MVal.tickedOn_appE, agu], fun e₁ e₂ hτ htk => ?_,
        ih j hj perst persu⟩
      subst hτ
      obtain ⟨a₁, a₂, W'', A₁, A₂, Va, T'', hle⟩ := Vu.delayE_adv hj T htk
      obtain ⟨hT, -⟩ := Vt.delayA_obl hj _ W'' T''
      obtain ⟨f₁, f₂, W₃, R₁, R₂, X₃, Vf⟩ := hT.elim
      obtain ⟨b₁, b₂, rfl, rfl, -, -, happ, -⟩ := VRel.arr_def.mp Vf
      obtain ⟨r₁, r₂, W₄, R₁', R₂', X₄, Vr⟩ :=
        (happ j le_rfl _ (World.le.refl _) X₃.wf a₁ a₂ (Va.mono X₃.toLe)).elim
      exact ⟨r₁, r₂, W₄, hle.trans (X₃.trans X₄),
        .appE A₁ (.app R₁ (.value a₁.property) R₁'), .appE A₂ (.app R₂ (.value a₂.property) R₂'), Vr⟩

/-- `delay s ⊛ delay t`, i.e. `delay (s t)`, of related values. -/
lemma VRel.appA {A B} :
    ∀ {i W} {s₁ s₂ t₁ t₂ : Term},
      VRel i (Ⓐ (A ⟶ B)) W (MVal.delay s₁) (MVal.delay s₂) →
      VRel i (Ⓐ A) W (MVal.delay t₁) (MVal.delay t₂) →
      VRel i (Ⓐ B) W (MVal.delay (s₁.app t₁)) (MVal.delay (s₂.app t₂)) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
      intro W s₁ s₂ t₁ t₂ Vs Vt
      obtain ⟨Ts₁, Ts₂⟩ := Vs.delayA_typed
      obtain ⟨Tt₁, Tt₂⟩ := Vt.delayA_typed
      refine VRel.delayA_def.mpr ⟨_, _, rfl, rfl, .app Ts₁ Tt₁, .app Ts₂ Tt₂,
        fun j hj τ W' T => ⟨?_, ?_⟩⟩
      · obtain ⟨hs, -⟩ := Vs.delayA_obl hj τ W' T
        obtain ⟨f₁, f₂, W₁, R₁, R₂, X₁, Vf⟩ := hs.elim
        have T₁ : Tick j W τ W₁ := T.ext X₁ R₁.extend R₂.extend
        obtain ⟨ht, -⟩ := Vt.delayA_obl hj τ _ T₁
        obtain ⟨u₁, u₂, W₂, R₁', R₂', X₂, Vu⟩ := ht.elim
        obtain ⟨b₁, b₂, rfl, rfl, -, -, happ, -⟩ := VRel.arr_def.mp Vf
        obtain ⟨r₁, r₂, W₃, R₁'', R₂'', X₃, Vr⟩ :=
          (happ j le_rfl _ X₂.toLe X₂.wf u₁ u₂ Vu).elim
        exact TRel.intro (.app R₁ R₁' R₁'') (.app R₂ R₂' R₂'') (X₁.trans (X₂.trans X₃)) Vr
      · exact ih j hj (Vs.delayA_obl hj τ W' T).2 (Vt.delayA_obl hj τ W' T).2

----------------------------------
-- Allocating a pair of signals --
----------------------------------

/-- Each machine allocates a signal; the two are the holders of a new island
based at `W` that owns `o₁` and `o₂`. -/
def World.allocO (W : World) (A : Typ) (a₁ a₂ d₁ d₂ : MVal) (o₁ o₂ : Option Loc) : World :=
  ⟨W.σ₁.insert W.σ₁.alloc ⟨A, a₁, false, d₁⟩ W.σ₁.alloc_fresh,
    W.σ₂.insert W.σ₂.alloc ⟨A, a₂, false, d₂⟩ W.σ₂.alloc_fresh, W.ch,
    ⟨W.σ₁.alloc, W.σ₂.alloc, A, W, o₁, o₂⟩ :: W.isl⟩

/-- The left machine of `allocO`. -/
lemma World.allocO_ε₁ {J : World} {ε : Env} {A} {a₁ a₂ d₁ d₂ : MVal} {o₁ o₂ : Option Loc} :
    J.ε₁ = ε →
    (J.allocO A a₁ a₂ d₁ d₂ o₁ o₂).ε₁ =
      (ε.store.insert ε.store.alloc ⟨A, a₁, false, d₁⟩ ε.store.alloc_fresh ⧸ ε.chans) := by
  intro h
  subst h; rfl

/-- The right machine of `allocO`. -/
lemma World.allocO_ε₂ {J : World} {ε : Env} {A} {a₁ a₂ d₁ d₂ : MVal} {o₁ o₂ : Option Loc} :
    J.ε₂ = ε →
    (J.allocO A a₁ a₂ d₁ d₂ o₁ o₂).ε₂ =
      (ε.store.insert ε.store.alloc ⟨A, a₂, false, d₂⟩ ε.store.alloc_fresh ⧸ ε.chans) := by
  intro h
  subst h; rfl

/-- `allocO` with an island that owns nothing. -/
def World.alloc (W : World) (A : Typ) (a₁ a₂ d₁ d₂ : MVal) : World :=
  W.allocO A a₁ a₂ d₁ d₂ none none

lemma World.le_allocO {W : World} {A} {a₁ a₂ d₁ d₂ : MVal} {o₁ o₂ : Option Loc} :
    W.le (W.allocO A a₁ a₂ d₁ d₂ o₁ o₂) :=
  ⟨(Store.le.insert _ _ _ (Store.alloc_fresh _)).now, (Store.le.insert _ _ _ (Store.alloc_fresh _)).now,
    AList.refl _, AList.refl _, ChanRen.Le.refl _, fun _ hκ => List.mem_cons_of_mem _ hκ⟩

/-- **A new island** over two signals allocated together, whatever their heads, with
stored tails related once: the world stays well formed. The island owns what the
stored tails own, signals no existing island accounts for. -/
theorem World.allocO_wf {j A} {W : World} {a₁ a₂ d₁ d₂ : MVal} {o₁ o₂ : Option Loc}
    (hW : W.Wf j) (Od : OwnRel j (.sig A) W o₁ o₂ d₁ d₂)
    (ho₁ : ∀ r ∈ o₁, r ∈ W.ε₁.now ∧ ∀ κ ∈ W.isl, r ∉ κ.locs₁)
    (ho₂ : ∀ r ∈ o₂, r ∈ W.ε₂.now ∧ ∀ κ ∈ W.isl, r ∉ κ.locs₂)
    (T₁ : ⊢ (W.allocO A a₁ a₂ d₁ d₂ o₁ o₂).ε₁ ⦂Env)
    (T₂ : ⊢ (W.allocO A a₁ a₂ d₁ d₂ o₁ o₂).ε₂ ⦂Env) :
    (W.allocO A a₁ a₂ d₁ d₂ o₁ o₂).Wf j ∧
      ⟨W.σ₁.alloc, W.σ₂.alloc, A, W, o₁, o₂⟩ ∈ (W.allocO A a₁ a₂ d₁ d₂ o₁ o₂).isl ∧
      (W.allocO A a₁ a₂ d₁ d₂ o₁ o₂).ε₁.now.lookup W.σ₁.alloc = some ⟨A, a₁, false, d₁⟩ ∧
      (W.allocO A a₁ a₂ d₁ d₂ o₁ o₂).ε₂.now.lookup W.σ₂.alloc = some ⟨A, a₂, false, d₂⟩ := by
  set W' : World := W.allocO A a₁ a₂ d₁ d₂ o₁ o₂ with hW'
  let ι : Island := ⟨W.σ₁.alloc, W.σ₂.alloc, A, W, o₁, o₂⟩
  have hle : W.le W' := World.le_allocO
  have f₁ : W.σ₁.alloc ∉ W.ε₁.now := Store.alloc_not_mem_now _
  have f₂ : W.σ₂.alloc ∉ W.ε₂.now := Store.alloc_not_mem_now _
  have lk₁ : W'.ε₁.now.lookup W.σ₁.alloc = some ⟨A, a₁, false, d₁⟩ :=
    Store.lookup_insert _ _ _ (Store.alloc_fresh _)
  have lk₂ : W'.ε₂.now.lookup W.σ₂.alloc = some ⟨A, a₂, false, d₂⟩ :=
    Store.lookup_insert _ _ _ (Store.alloc_fresh _)
  have hj : ι.Justified (OwnRel j) W' :=
    { le := hle
      below₁ := by
        have e : W'.ε₁.now.below W.σ₁.alloc = W.ε₁.now := Heap.below_cons (p := f₁)
        show W.ε₁.now.le (W'.ε₁.now.below W.σ₁.alloc)
        rw [e]
      below₂ := by
        have e : W'.ε₂.now.below W.σ₂.alloc = W.ε₂.now := Heap.below_cons (p := f₂)
        show W.ε₂.now.le (W'.ε₂.now.below W.σ₂.alloc)
        rw [e]
      own₁ := fun r hr => (ho₁ r hr).1
      own₂ := fun r hr => (ho₂ r hr).1
      tails := ⟨_, _, lk₁, lk₂, rfl, rfl, Od⟩ }
  have hwf : W'.Wf j :=
    World.WfAt.cons_island (ι := ι) hW hle T₁ T₂ hW.ch
      (fun κ hκ => by
        rcases List.mem_cons.mp hκ with rfl | h
        · exact .inl rfl
        · exact .inr h) hj hW
      (fun x hx κ hκ hx' => by
        rcases IslandOf.mem_locs₁.mp hx with rfl | ho
        · exact f₁ (hW.mem_locs₁ κ hκ _ hx')
        · exact (ho₁ x ho).2 κ hκ hx')
      (fun x hx κ hκ hx' => by
        rcases IslandOf.mem_locs₂.mp hx with rfl | ho
        · exact f₂ (hW.mem_locs₂ κ hκ _ hx')
        · exact (ho₂ x ho).2 κ hκ hx')
  exact ⟨hwf, List.mem_cons_self, lk₁, lk₂⟩

/-- **Island introduction.** Two signals allocated together, with heads related
by `RB` and stored tails related once, are related by a new island (`World.allocO_wf`). -/
theorem Rel.sig_allocO {RB : Rel} (hRB : RB.Mono) {j A} {W : World} {a₁ a₂ d₁ d₂ : MVal}
    {o₁ o₂ : Option Loc} (hW : W.Wf j) (Va : RB j W a₁ a₂) (Od : OwnRel j (.sig A) W o₁ o₂ d₁ d₂)
    (ho₁ : ∀ r ∈ o₁, r ∈ W.ε₁.now ∧ ∀ κ ∈ W.isl, r ∉ κ.locs₁)
    (ho₂ : ∀ r ∈ o₂, r ∈ W.ε₂.now ∧ ∀ κ ∈ W.isl, r ∉ κ.locs₂)
    (T₁ : ⊢ (W.allocO A a₁ a₂ d₁ d₂ o₁ o₂).ε₁ ⦂Env)
    (T₂ : ⊢ (W.allocO A a₁ a₂ d₁ d₂ o₁ o₂).ε₂ ⦂Env) :
    (W.allocO A a₁ a₂ d₁ d₂ o₁ o₂).Wf j ∧
      Rel.sig A RB j (W.allocO A a₁ a₂ d₁ d₂ o₁ o₂) (MVal.loc W.σ₁.alloc) (MVal.loc W.σ₂.alloc) := by
  obtain ⟨hwf, hι, lk₁, lk₂⟩ := World.allocO_wf hW Od ho₁ ho₂ T₁ T₂
  exact ⟨hwf, _, _, _, _, rfl, rfl, lk₁, lk₂, rfl, rfl, hRB World.le_allocO Va,
    World.Linked.of_island hι (AList.mem_of_lookup_eq_some lk₁) (AList.mem_of_lookup_eq_some lk₂)⟩

/-- A new island over stored tails that own nothing gives a result (`World.Ext`). -/
theorem World.Ext.alloc {j A} {W : World} {a₁ a₂ d₁ d₂ : MVal} : W.Wf j →
    OnceRel j (.sig A) W d₁ d₂ → ⊢ (W.alloc A a₁ a₂ d₁ d₂).ε₁ ⦂Env →
    ⊢ (W.alloc A a₁ a₂ d₁ d₂).ε₂ ⦂Env → World.Ext j W (W.alloc A a₁ a₂ d₁ d₂) := by
  intro hW Od T₁ T₂
  obtain ⟨hwf, -⟩ := World.allocO_wf hW Od (fun _ h => by simp at h) (fun _ h => by simp at h) T₁ T₂
  refine ⟨World.le_allocO, ⟨fun _ _ h => .inl h, fun κ hκ => ?_⟩, hwf⟩
  rcases List.mem_cons.mp hκ with rfl | h
  · refine .inr ⟨fun x hx => ?_, fun x hx => ?_⟩
    · obtain rfl : x = W.σ₁.alloc := by simpa [IslandOf.locs₁] using hx
      exact Store.alloc_not_mem_now _
    · obtain rfl : x = W.σ₂.alloc := by simpa [IslandOf.locs₂] using hx
      exact Store.alloc_not_mem_now _
  · exact .inl h

/-- Island introduction for stored tails that own nothing; the new world is
a result (`World.Ext`). -/
theorem Rel.sig_alloc {RB : Rel} (hRB : RB.Mono) {j A} {W : World} {a₁ a₂ d₁ d₂ : MVal} : W.Wf j →
    RB j W a₁ a₂ → OnceRel j (.sig A) W d₁ d₂ → ⊢ (W.alloc A a₁ a₂ d₁ d₂).ε₁ ⦂Env →
    ⊢ (W.alloc A a₁ a₂ d₁ d₂).ε₂ ⦂Env →
    World.Ext j W (W.alloc A a₁ a₂ d₁ d₂) ∧
      Rel.sig A RB j (W.alloc A a₁ a₂ d₁ d₂) (MVal.loc W.σ₁.alloc) (MVal.loc W.σ₂.alloc) := by
  intro hW Va Od T₁ T₂
  exact ⟨World.Ext.alloc hW Od T₁ T₂, (Rel.sig_allocO hRB hW Va Od (fun _ h => by simp at h)
    (fun _ h => by simp at h) T₁ T₂).2⟩

/-- Island introduction at a closed type (`Rel.sig_alloc`). -/
theorem VRel.sig_alloc {j A} {W : World} {a₁ a₂ d₁ d₂ : MVal} : W.Wf j → VRel j A W a₁ a₂ →
    OnceRel j (.sig A) W d₁ d₂ → ⊢ (W.alloc A a₁ a₂ d₁ d₂).ε₁ ⦂Env →
    ⊢ (W.alloc A a₁ a₂ d₁ d₂).ε₂ ⦂Env →
    World.Ext j W (W.alloc A a₁ a₂ d₁ d₂) ∧
      VRel j (.sig A) (W.alloc A a₁ a₂ d₁ d₂) (MVal.loc W.σ₁.alloc) (MVal.loc W.σ₂.alloc) := by
  intro hW Va Od T₁ T₂
  obtain ⟨X, V⟩ := Rel.sig_alloc (RB := VRelE A []) (VRelE.mono SemEnv.All.nil) hW Va Od T₁ T₂
  exact ⟨X, by rw [VRel, VRelE.nil_sig]; exact V⟩

---------------------------
-- The shape of a proof  --
---------------------------

/-- A relation on closing substitutions for `Γ` that survives results
(`World.Ext`) and relates only well-typed substitutions. -/
structure SubstRel (Γ : Ctx) (R : Nat → World → List Term → List Term → Prop) : Prop where
  mono : ∀ {j W W' γ₁ γ₂}, R j W γ₁ γ₂ → World.Ext j W W' → R j W' γ₁ γ₂
  typedL : ∀ {j W γ₁ γ₂}, R j W γ₁ γ₂ → ⊢C[W.Δ₁, W.ε₁.now.type] γ₁ ⦂ Γ
  typedR : ∀ {j W γ₁ γ₂}, R j W γ₁ γ₂ → ⊢C[W.Δ₂, W.ε₂.now.type] γ₂ ⦂ Γ

lemma CRel.substRel {Γ} : Ctx.Closed Γ → SubstRel Γ (fun j W => CRel j Γ W) :=
  fun hΓ => ⟨fun C X => C.mono X.toLe, fun C => C.typedL hΓ, fun C => C.typedR hΓ⟩

namespace SubstRel

variable {Γ : Ctx} {R : Nat → World → List Term → List Term → Prop}

lemma closedL (hR : SubstRel Γ R) {j W γ₁ γ₂} : R j W γ₁ γ₂ → ∀ u ∈ γ₁, u.Closed :=
  fun C => (hR.typedL C).closed_mem

lemma closedR (hR : SubstRel Γ R) {j W γ₁ γ₂} : R j W γ₁ γ₂ → ∀ u ∈ γ₂, u.Closed :=
  fun C => (hR.typedR C).closed_mem

/-- A source term closed by related substitutions is well typed. -/
lemma subsL (hR : SubstRel Γ R) {j W γ₁ γ₂ Δ t A} : W.Over Δ → R j W γ₁ γ₂ → Γ ⊢[Δ] t ⦂ A →
    ⊢{W.ε₁} t.subs γ₁ 0 ⦂ A :=
  fun hΔ C T => HasType.subs_top (hR.typedL C) (T.le (AList.le_empty _) hΔ.le₁)

lemma subsR (hR : SubstRel Γ R) {j W γ₁ γ₂ Δ t A} : W.Over Δ → R j W γ₁ γ₂ → Γ ⊢[Δ] t ⦂ A →
    ⊢{W.ε₂} t.subs γ₂ 0 ⦂ A :=
  fun hΔ C T => HasType.subs_top (hR.typedR C) (T.le (AList.le_empty _) hΔ.le₂)

end SubstRel

lemma CRel.subsL {i Γ W γ₁ γ₂ Δ t A} : Ctx.Closed Γ → W.Over Δ → CRel i Γ W γ₁ γ₂ →
    (Γ ⊢[Δ] t ⦂ A) → ⊢{W.ε₁} t.subs γ₁ 0 ⦂ A :=
  fun hΓ hΔ C T => (CRel.substRel hΓ).subsL hΔ C T

lemma CRel.subsR {i Γ W γ₁ γ₂ Δ t A} : Ctx.Closed Γ → W.Over Δ → CRel i Γ W γ₁ γ₂ →
    (Γ ⊢[Δ] t ⦂ A) → ⊢{W.ε₂} t.subs γ₂ 0 ⦂ A :=
  fun hΓ hΔ C T => (CRel.substRel hΓ).subsR hΔ C T

/-- A `SubstRel` that also survives future worlds, lower indices and ticks:
what `lam`, `delay` and `fix` need. -/
structure LaterRel (Γ : Ctx) (R : Nat → World → List Term → List Term → Prop) : Prop
    extends SubstRel Γ R where
  future : ∀ {j W W' γ₁ γ₂}, R j W γ₁ γ₂ → W.le W' → R j W' γ₁ γ₂
  down : ∀ {j k W γ₁ γ₂}, R j W γ₁ γ₂ → k ≤ j → R k W γ₁ γ₂
  tick : ∀ {j W W' τ γ₁ γ₂}, R (j + 1) W γ₁ γ₂ → Tick j W τ W' → R j W' γ₁ γ₂

lemma CRel.laterRel {Γ} : Ctx.Closed Γ → LaterRel Γ (fun j W => CRel j Γ W) :=
  fun hΓ => { CRel.substRel hΓ with
    future := fun C h => C.mono h, down := fun C hk => C.down hk,
    tick := fun C T => C.tick T }

/-- Evaluate related subterms to related values in a result world. -/
lemma LogEqR.run {Δ R i s₁ s₂ A} (hs : LogEqR Δ R i s₁ s₂ A) {j W γ₁ γ₂} : j ≤ i → W.Wf j →
    W.Over Δ → R j W γ₁ γ₂ →
    ∃ (u₁ u₂ : MVal) (W₁ : World),
      (s₁.subs γ₁ 0, W.ε₁) ⇓ (u₁, W₁.ε₁) ∧ (s₂.subs γ₂ 0, W.ε₂) ⇓ (u₂, W₁.ε₂) ∧
      World.Ext j W W₁ ∧ VRel j A W₁ u₁ u₂ :=
  fun hj hW hΔ C => (hs j hj W hW hΔ γ₁ γ₂ C).elim

/-- Evaluate two pairs of related subterms in sequence. -/
lemma LogEqR.run₂ {Δ Γ R i s₁ s₂ t₁ t₂ A B} (hR : SubstRel Γ R) (hs : LogEqR Δ R i s₁ s₂ A)
    (ht : LogEqR Δ R i t₁ t₂ B) {j W γ₁ γ₂} : j ≤ i → W.Wf j → W.Over Δ → R j W γ₁ γ₂ →
    ∃ (u₁ u₂ : MVal) (W₁ : World) (w₁ w₂ : MVal) (W₂ : World),
      (s₁.subs γ₁ 0, W.ε₁) ⇓ (u₁, W₁.ε₁) ∧ (s₂.subs γ₂ 0, W.ε₂) ⇓ (u₂, W₁.ε₂) ∧
      (t₁.subs γ₁ 0, W₁.ε₁) ⇓ (w₁, W₂.ε₁) ∧ (t₂.subs γ₂ 0, W₁.ε₂) ⇓ (w₂, W₂.ε₂) ∧
      World.Ext j W W₂ ∧ VRel j A W₂ u₁ u₂ ∧ VRel j B W₂ w₁ w₂ := by
  intro hj hW hΔ C
  obtain ⟨u₁, u₂, W₁, R₁, R₂, X₁, Vu⟩ := hs.run hj hW hΔ C
  obtain ⟨w₁, w₂, W₂, R₁', R₂', X₂, Vw⟩ := ht.run hj X₁.wf (hΔ.mono X₁.toLe) (hR.mono C X₁)
  exact ⟨u₁, u₂, W₁, w₁, w₂, W₂, R₁, R₂, R₁', R₂', X₁.trans X₂, Vu.mono X₂.toLe, Vw⟩

--------------------------------------
-- One lemma per typing rule        --
--------------------------------------

theorem LogEqR.unit {Δ R i} : LogEqR Δ R i Term.unit Term.unit 𝟭 :=
  fun _ _ _ hW _ _ _ _ =>
    (VRel.unit_def.mpr ⟨rfl, rfl⟩ : VRel _ 𝟭 _ MVal.unit MVal.unit).toTRel hW

theorem LogEq.var {Δ Γ i x A} : Γ[x]? = some A → LogEq Δ Γ i (Term.var x) (Term.var x) A := by
  intro h
  intro j _ W hW _ γ₁ γ₂ C
  obtain ⟨u₁, u₂, h₁, h₂, V⟩ := C.get h
  rw [Term.subs_var_zero h₁, Term.subs_var_zero h₂]
  exact V.toTRel hW

/-- η for `𝟭`: a variable of type `𝟭` is `unit`, the one value of that type. -/
theorem LogEq.unit_eta {Δ Γ i x} : Γ[x]? = some 𝟭 → LogEq Δ Γ i (Term.var x) Term.unit 𝟭 := by
  intro h
  intro j _ W hW _ γ₁ γ₂ C
  obtain ⟨u₁, u₂, h₁, -, V⟩ := C.get h
  rw [Term.subs_var_zero h₁]
  obtain ⟨e₁, -⟩ := VRel.unit_def.mp V
  obtain rfl : u₁ = MVal.unit := Subtype.ext e₁
  exact (VRel.unit_def.mpr ⟨rfl, rfl⟩ : VRel _ 𝟭 _ MVal.unit MVal.unit).toTRel hW

theorem LogEqR.chan {Δ R i κ A} : Δ.lookup κ = some A →
    LogEqR Δ R i (Term.chan κ) (Term.chan κ) (.chan A) :=
  fun h => fun _ _ _ hW hΔ _ _ _ =>
    (VRel.chan_def.mpr ⟨κ, κ, rfl, rfl, hΔ.bij κ (AList.lookup_isSome.mp (by simp [h])),
        AList.le.lookup hΔ.le₁ h, AList.le.lookup hΔ.le₂ h⟩ :
      VRel _ (.chan A) _ (MVal.chan κ) (MVal.chan κ)).toTRel hW

/-- `newchan` allocates a channel in each machine and pairs the two. -/
theorem LogEqR.newchan {Δ R i A} : A.Closed →
    LogEqR Δ R i (Term.newchan A) (Term.newchan A) (.chan A) := by
  intro hA
  intro j _ W hW _ γ₁ γ₂ _
  simp only [Term.subs]
  let C' : Chans := ⟨W.Δ₁.cons W.Δ₁.alloc A W.Δ₁.alloc_fresh, W.Δ₂.cons W.Δ₂.alloc A W.Δ₂.alloc_fresh,
    fun κ₁ κ₂ => W.ρ κ₁ κ₂ ∨ (κ₁ = W.Δ₁.alloc ∧ κ₂ = W.Δ₂.alloc)⟩
  let W' : World := ⟨W.σ₁, W.σ₂, C', W.isl⟩
  have R₁ : (Term.newchan A, W.ε₁) ⇓ (MVal.chan W.Δ₁.alloc, W'.ε₁) := Eval.newchan
  have R₂ : (Term.newchan A, W.ε₂) ⇓ (MVal.chan W.Δ₂.alloc, W'.ε₂) := Eval.newchan
  have hle : W.le W' :=
    ⟨AList.refl _, AList.refl _, AList.le.cons _ _ _ W.Δ₁.alloc_fresh,
      AList.le.cons _ _ _ W.Δ₂.alloc_fresh, fun _ _ h => .inl h, fun _ h => h⟩
  have l₁ : C'.Δ₁.lookup W.Δ₁.alloc = some A := AList.lookup_cons _ _ _ W.Δ₁.alloc_fresh
  have l₂ : C'.Δ₂.lookup W.Δ₂.alloc = some A := AList.lookup_cons _ _ _ W.Δ₂.alloc_fresh
  have old₁ : ∀ {κ₁ κ₂}, W.ρ κ₁ κ₂ → κ₁ ≠ W.Δ₁.alloc := by
    intro κ₁ κ₂ hb e
    exact W.Δ₁.alloc_fresh (e ▸ (hW.ch.mem hb).1)
  have old₂ : ∀ {κ₁ κ₂}, W.ρ κ₁ κ₂ → κ₂ ≠ W.Δ₂.alloc := by
    intro κ₁ κ₂ hb e
    exact W.Δ₂.alloc_fresh (e ▸ (hW.ch.mem hb).2)
  have hch : C'.Wf := by
    refine ⟨fun κ₁ κ₂ hb => ?_, fun κ₁ κ₂ κ₂' hb hb' => ?_, fun κ₁ κ₁' κ₂ hb hb' => ?_⟩
    · rcases hb with hb | ⟨rfl, rfl⟩
      · obtain ⟨B, h₁, h₂⟩ := hW.ch.typed hb
        exact ⟨B, AList.le.lookup hle.chans₁ h₁, AList.le.lookup hle.chans₂ h₂⟩
      · exact ⟨A, l₁, l₂⟩
    · rcases hb with hb | ⟨rfl, rfl⟩ <;> rcases hb' with hb' | ⟨h, rfl⟩
      · exact hW.ch.func hb hb'
      · exact absurd h (old₁ hb)
      · exact absurd rfl (old₁ hb')
      · rfl
    · rcases hb with hb | ⟨rfl, rfl⟩ <;> rcases hb' with hb' | ⟨rfl, h⟩
      · exact hW.ch.inj hb hb'
      · exact absurd h (old₂ hb)
      · exact absurd rfl (old₂ hb')
      · rfl
  have hwf : W'.Wf j :=
    World.WfAt.of_le hW hle (IsEnv.eval hW.env₁ (.newchan hA) R₁)
      (IsEnv.eval hW.env₂ (.newchan hA) R₂) hch (fun _ h => h)
  refine TRel.intro R₁ R₂ ⟨hle, ⟨fun κ₁ κ₂ hb => ?_, fun _ h => .inl h⟩, hwf⟩
    (VRel.chan_def.mpr ⟨_, _, rfl, rfl, .inr ⟨rfl, rfl⟩, l₁, l₂⟩)
  rcases hb with hb | ⟨rfl, rfl⟩
  · exact .inl hb
  · exact .inr ⟨W.Δ₁.alloc_fresh, W.Δ₂.alloc_fresh⟩

/-- `lam`: `hR'` extends the related substitutions by the argument. -/
theorem LogEqR.lam {Δ Γ R R' i b₁ b₂ A B} : LaterRel Γ R → A.Closed →
    (∀ {j W γ₁ γ₂} {u₁ u₂ : MVal}, R j W γ₁ γ₂ → VRel j A W u₁ u₂ →
      R' j W (u₁.val :: γ₁) (u₂.val :: γ₂)) → Typed₂ Δ (A :: Γ) b₁ b₂ B → LogEqR Δ R' i b₁ b₂ B →
    LogEqR Δ R i (Term.lam b₁) (Term.lam b₂) (A ⟶ B) := by
  intro hR hA hR' tb hb
  suffices H : ∀ j, j ≤ i → ∀ W, W.Wf j → W.Over Δ → ∀ γ₁ γ₂, R j W γ₁ γ₂ →
      VRel j (A ⟶ B) W (MVal.lam (b₁.subs γ₁ 1)) (MVal.lam (b₂.subs γ₂ 1)) from
    fun j hj W hW hΔ γ₁ γ₂ C => (H j hj W hW hΔ γ₁ γ₂ C).toTRel hW
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj W hW hΔ γ₁ γ₂ C
  refine VRel.arr_def.mpr ⟨_, _, rfl, rfl, hR.subsL hΔ C (.lam hA tb.left),
    hR.subsR hΔ C (.lam hA tb.right), fun k hk W' hle hW' u₁ u₂ Vu => ?_, fun k hk τ W' T => ?_⟩
  · rw [Term.sub, Term.subs_subs_closed (hR.closedL C), Term.sub,
      Term.subs_subs_closed (hR.closedR C)]
    exact hb k (hk.trans hj) W' hW' (hΔ.mono hle) _ _
      (hR' (hR.future (hR.down C hk) hle) Vu)
  · exact ih k hk (by omega) W' T.wf (T.over hΔ) γ₁ γ₂ (hR.tick (hR.down C hk) T)

/-- `lam` for `CRel`. -/
theorem LogEq.lam {Δ Γ i b₁ b₂ A B} : A.Closed → Ctx.Closed Γ → Typed₂ Δ (A :: Γ) b₁ b₂ B →
    LogEq Δ (A :: Γ) i b₁ b₂ B → LogEq Δ Γ i (Term.lam b₁) (Term.lam b₂) (A ⟶ B) :=
  fun hA hΓ tb hb => LogEqR.lam (CRel.laterRel hΓ) hA (fun C V => .cons V C) tb hb

theorem LogEqR.app {Δ Γ R i s₁ s₂ t₁ t₂ A B} : SubstRel Γ R → LogEqR Δ R i s₁ s₂ (A ⟶ B) →
    LogEqR Δ R i t₁ t₂ A → LogEqR Δ R i (Term.app s₁ t₁) (Term.app s₂ t₂) B := by
  intro hR hs ht
  intro j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨_, _, _, u₁, u₂, _, R₁, R₂, R₁', R₂', X, Vf, Vu⟩ := hs.run₂ hR ht hj hW hΔ C
  obtain ⟨b₁, b₂, rfl, rfl, -, -, happ, -⟩ := VRel.arr_def.mp Vf
  obtain ⟨r₁, r₂, W₃, R₁'', R₂'', X₃, Vr⟩ :=
    (happ j le_rfl _ (World.le.refl _) X.wf u₁ u₂ Vu).elim
  exact TRel.intro (.app R₁ R₁' R₁'') (.app R₂ R₂' R₂'') (X.trans X₃) Vr

/-- `sig`: the two allocated signals are linked by a new island. -/
theorem LogEqR.sig {Δ Γ R i s₁ s₂ t₁ t₂ A} : SubstRel Γ R → Typed₂ Δ Γ s₁ s₂ A →
    Typed₂ Δ Γ t₁ t₂ (Ⓔ (.sig A)) → LogEqR Δ R i s₁ s₂ A → LogEqR Δ R i t₁ t₂ (Ⓔ (.sig A)) →
    LogEqR Δ R i (Term.sig A s₁ t₁) (Term.sig A s₂ t₂) (.sig A) := by
  intro hR ts tt hs ht
  intro j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨u₁, u₂, _, w₁, w₂, W₂, R₁, R₂, R₁', R₂', X, Vu, Vw⟩ := hs.run₂ hR ht hj hW hΔ C
  have E₁ : ((Term.sig A s₁ t₁).subs γ₁ 0, W.ε₁) ⇓ (MVal.loc W₂.σ₁.alloc,
      (W₂.alloc A u₁ u₂ w₁ w₂).ε₁) := .sig R₁ R₁'
  have E₂ : ((Term.sig A s₂ t₂).subs γ₂ 0, W.ε₂) ⇓ (MVal.loc W₂.σ₂.alloc,
      (W₂.alloc A u₁ u₂ w₁ w₂).ε₂) := .sig R₂ R₂'
  obtain ⟨X₃, V⟩ := VRel.sig_alloc X.wf Vu Vw.once
    (IsEnv.eval hW.env₁ (hR.subsL hΔ C (.sig ts.left tt.left)) E₁)
    (IsEnv.eval hW.env₂ (hR.subsR hΔ C (.sig ts.right tt.right)) E₂)
  exact TRel.intro E₁ E₂ (X.trans X₃) V

theorem LogEqR.appA {Δ Γ R i s₁ s₂ t₁ t₂ A B} : SubstRel Γ R → LogEqR Δ R i s₁ s₂ (Ⓐ (A ⟶ B)) →
    LogEqR Δ R i t₁ t₂ (Ⓐ A) → LogEqR Δ R i (Term.appA s₁ t₁) (Term.appA s₂ t₂) (Ⓐ B) := by
  intro hR hs ht
  intro j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨_, _, _, _, _, _, R₁, R₂, R₁', R₂', X, Vf, Vu⟩ := hs.run₂ hR ht hj hW hΔ C
  obtain ⟨_, _, rfl, rfl, -⟩ := Vf.delayA_wf
  obtain ⟨_, _, rfl, rfl, -⟩ := Vu.delayA_wf
  exact TRel.intro (.appA R₁ R₁') (.appA R₂ R₂') X (VRel.appA Vf Vu)

theorem LogEqR.appE {Δ Γ R i s₁ s₂ t₁ t₂ A B} : SubstRel Γ R → LogEqR Δ R i s₁ s₂ (Ⓐ (A ⟶ B)) →
    LogEqR Δ R i t₁ t₂ (Ⓔ A) → LogEqR Δ R i (Term.appE s₁ t₁) (Term.appE s₂ t₂) (Ⓔ B) := by
  intro hR hs ht
  intro j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨_, _, _, _, _, _, R₁, R₂, R₁', R₂', X, Vf, Vu⟩ := hs.run₂ hR ht hj hW hΔ C
  obtain ⟨_, _, rfl, rfl, -⟩ := Vf.delayA_wf
  exact TRel.intro (.appE R₁ R₁') (.appE R₂ R₂') X (VRel.appE Vf Vu)

theorem LogEqR.in1 {Δ R i s₁ s₂ A B} : LogEqR Δ R i s₁ s₂ A →
    LogEqR Δ R i (Term.in1 s₁) (Term.in1 s₂) (A ⨁ B) := by
  intro hs
  intro j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨u₁, u₂, W₁, R₁, R₂, X₁, Vu⟩ := hs.run hj hW hΔ C
  exact TRel.intro (.in1 R₁) (.in1 R₂) X₁ (VRel.in1 Vu)

theorem LogEqR.in2 {Δ R i s₁ s₂ A B} : LogEqR Δ R i s₁ s₂ B →
    LogEqR Δ R i (Term.in2 s₁) (Term.in2 s₂) (A ⨁ B) := by
  intro hs
  intro j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨u₁, u₂, W₁, R₁, R₂, X₁, Vu⟩ := hs.run hj hW hΔ C
  exact TRel.intro (.in2 R₁) (.in2 R₂) X₁ (VRel.in2 Vu)

/-- `case`: `R₁`/`R₂` extend the substitutions by the payloads. -/
theorem LogEqR.case {Δ Γ R R₁ R₂ i t₁ t₂ b₁ b₁' b₂ b₂' A₁ A₂ B} : SubstRel Γ R →
    (∀ {j W γ₁ γ₂} {u₁ u₂ : MVal}, R j W γ₁ γ₂ → VRel j A₁ W u₁ u₂ →
      R₁ j W (u₁.val :: γ₁) (u₂.val :: γ₂)) →
    (∀ {j W γ₁ γ₂} {u₁ u₂ : MVal}, R j W γ₁ γ₂ → VRel j A₂ W u₁ u₂ →
      R₂ j W (u₁.val :: γ₁) (u₂.val :: γ₂)) → LogEqR Δ R i t₁ t₂ (A₁ ⨁ A₂) →
    LogEqR Δ R₁ i b₁ b₁' B → LogEqR Δ R₂ i b₂ b₂' B →
    LogEqR Δ R i (Term.case t₁ b₁ b₂) (Term.case t₂ b₁' b₂') B := by
  intro hR hR₁ hR₂ ht hb₁ hb₂
  intro j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨u₁, u₂, W₁, R₁', R₂', X₁, Vu⟩ := ht.run hj hW hΔ C
  have C₁ := hR.mono C X₁
  rcases VRel.sum_def.mp Vu with ⟨a₁, a₂, rfl, rfl, Va⟩ | ⟨a₁, a₂, rfl, rfl, Va⟩
  · obtain ⟨r₁, r₂, W₂, S₁, S₂, X, Vr⟩ :=
      (hb₁ j hj _ X₁.wf (hΔ.mono X₁.toLe) _ _ (hR₁ C₁ Va)).elim
    refine TRel.intro (.case1 R₁' ?_) (.case1 R₂' ?_) (X₁.trans X) Vr
    · rwa [Term.sub, Term.subs_subs_closed (hR.closedL C)]
    · rwa [Term.sub, Term.subs_subs_closed (hR.closedR C)]
  · obtain ⟨r₁, r₂, W₂, S₁, S₂, X, Vr⟩ :=
      (hb₂ j hj _ X₁.wf (hΔ.mono X₁.toLe) _ _ (hR₂ C₁ Va)).elim
    refine TRel.intro (.case2 R₁' ?_) (.case2 R₂' ?_) (X₁.trans X) Vr
    · rwa [Term.sub, Term.subs_subs_closed (hR.closedL C)]
    · rwa [Term.sub, Term.subs_subs_closed (hR.closedR C)]

/-- `case` for `CRel`. -/
theorem LogEq.case {Δ Γ i t₁ t₂ b₁ b₁' b₂ b₂' A₁ A₂ B} : Ctx.Closed Γ →
    LogEq Δ Γ i t₁ t₂ (A₁ ⨁ A₂) → LogEq Δ (A₁ :: Γ) i b₁ b₁' B → LogEq Δ (A₂ :: Γ) i b₂ b₂' B →
    LogEq Δ Γ i (Term.case t₁ b₁ b₂) (Term.case t₂ b₁' b₂') B :=
  fun hΓ ht hb₁ hb₂ =>
    LogEqR.case (CRel.substRel hΓ) (fun C V => .cons V C) (fun C V => .cons V C) ht hb₁ hb₂

/-- A `let`, `(λ x . b) t`: unlike `lam`, the bodies need only be related
now, so a `SubstRel` suffices. -/
theorem LogEqR.letIn {Δ Γ R R' i t₁ t₂ b₁ b₂ A B} : SubstRel Γ R →
    (∀ {j W γ₁ γ₂} {u₁ u₂ : MVal}, R j W γ₁ γ₂ → VRel j A W u₁ u₂ →
      R' j W (u₁.val :: γ₁) (u₂.val :: γ₂)) → LogEqR Δ R i t₁ t₂ A → LogEqR Δ R' i b₁ b₂ B →
    LogEqR Δ R i (Term.app (Term.lam b₁) t₁) (Term.app (Term.lam b₂) t₂) B := by
  intro hR hR' ht hb
  intro j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨u₁, u₂, W₁, R₁', R₂', X₁, Vu⟩ := ht.run hj hW hΔ C
  obtain ⟨r₁, r₂, W₂, S₁, S₂, X, Vr⟩ :=
    (hb j hj _ X₁.wf (hΔ.mono X₁.toLe) _ _ (hR' (hR.mono C X₁) Vu)).elim
  refine TRel.intro (.app (.value IsMValue.lam) R₁' ?_) (.app (.value IsMValue.lam) R₂' ?_)
    (X₁.trans X) Vr
  · rwa [Term.sub, Term.subs_subs_closed (hR.closedL C)]
  · rwa [Term.sub, Term.subs_subs_closed (hR.closedR C)]

theorem LogEqR.pair {Δ Γ R i s₁ s₂ t₁ t₂ A B} : SubstRel Γ R → LogEqR Δ R i s₁ s₂ A →
    LogEqR Δ R i t₁ t₂ B → LogEqR Δ R i (Term.pair s₁ t₁) (Term.pair s₂ t₂) (A ⨂ B) := by
  intro hR hs ht
  intro j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨_, _, _, _, _, _, R₁, R₂, R₁', R₂', X, Vu, Vw⟩ := hs.run₂ hR ht hj hW hΔ C
  exact TRel.intro (.pair R₁ R₁') (.pair R₂ R₂') X (VRel.pair Vu Vw)

theorem LogEqR.pr1 {Δ R i s₁ s₂ A B} : LogEqR Δ R i s₁ s₂ (A ⨂ B) →
    LogEqR Δ R i (Term.pr1 s₁) (Term.pr1 s₂) A := by
  intro hs
  intro j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨u₁, u₂, W₁, R₁, R₂, X₁, Vu⟩ := hs.run hj hW hΔ C
  obtain ⟨a₁, a₂, b₁, b₂, rfl, rfl, Va, -⟩ := VRel.prod_def.mp Vu
  exact TRel.intro (.pr1 R₁) (.pr1 R₂) X₁ Va

theorem LogEqR.pr2 {Δ R i s₁ s₂ A B} : LogEqR Δ R i s₁ s₂ (A ⨂ B) →
    LogEqR Δ R i (Term.pr2 s₁) (Term.pr2 s₂) B := by
  intro hs
  intro j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨u₁, u₂, W₁, R₁, R₂, X₁, Vu⟩ := hs.run hj hW hΔ C
  obtain ⟨a₁, a₂, b₁, b₂, rfl, rfl, -, Vb⟩ := VRel.prod_def.mp Vu
  exact TRel.intro (.pr2 R₁) (.pr2 R₂) X₁ Vb

/-- `delay`: the only compatibility lemma that raises the index. -/
theorem LogEqR.delay {Δ Γ R i s₁ s₂ A} : LaterRel Γ R → Typed₂ Δ Γ s₁ s₂ A → LogEqR Δ R i s₁ s₂ A →
    LogEqR Δ R (i + 1) (Term.delay s₁) (Term.delay s₂) (Ⓐ A) := by
  intro hR ts hs
  suffices H : ∀ j, j ≤ i + 1 → ∀ W, W.Wf j → W.Over Δ → ∀ γ₁ γ₂, R j W γ₁ γ₂ →
      VRel j (Ⓐ A) W (MVal.delay (s₁.subs γ₁ 0)) (MVal.delay (s₂.subs γ₂ 0)) from
    fun j hj W hW hΔ γ₁ γ₂ C => (H j hj W hW hΔ γ₁ γ₂ C).toTRel hW
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
      intro hj W hW hΔ γ₁ γ₂ C
      refine VRel.delayA_def.mpr ⟨_, _, rfl, rfl, hR.subsL hΔ C ts.left,
        hR.subsR hΔ C ts.right, fun k hk τ W' T => ⟨?_, ?_⟩⟩
      · exact hs k (by omega) W' T.wf (T.over hΔ) γ₁ γ₂ (hR.tick (hR.down C hk) T)
      · exact ih k hk (by omega) W' T.wf (T.over hΔ) γ₁ γ₂ (hR.tick (hR.down C hk) T)

/-- `delay` for `CRel`. -/
theorem LogEq.delay {Δ Γ i s₁ s₂ A} : Ctx.Closed Γ → Typed₂ Δ Γ s₁ s₂ A → LogEq Δ Γ i s₁ s₂ A →
    LogEq Δ Γ (i + 1) (Term.delay s₁) (Term.delay s₂) (Ⓐ A) :=
  fun hΓ ts hs => LogEqR.delay (CRel.laterRel hΓ) ts hs

theorem LogEqR.never {Δ R i A} : A.Closed → LogEqR Δ R i Term.never Term.never (Ⓔ A) :=
  fun hA => fun _ _ _ hW _ _ _ _ => (VRel.never hA).toTRel hW

theorem LogEqR.wait {Δ R i s₁ s₂ A} : LogEqR Δ R i s₁ s₂ (.chan A) → ReflBelow i →
    LogEqR Δ R i (Term.wait s₁) (Term.wait s₂) (Ⓔ A) := by
  intro hs hrefl
  intro j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨u₁, u₂, W₁, R₁, R₂, X₁, Vu⟩ := hs.run hj hW hΔ C
  obtain ⟨κ₁, κ₂, h₁, h₂, hb, hκ₁, hκ₂⟩ := VRel.chan_def.mp Vu
  obtain rfl : u₁ = MVal.chan κ₁ := Subtype.ext h₁
  obtain rfl : u₂ = MVal.chan κ₂ := Subtype.ext h₂
  exact TRel.intro (.wait R₁) (.wait R₂) X₁ (VRel.wait (hrefl.mono hj) hb hκ₁ hκ₂)

theorem LogEqR.select {Δ Γ R i s₁ s₂ t₁ t₂ A B} : SubstRel Γ R → A.Closed → B.Closed →
    LogEqR Δ R i s₁ s₂ (Ⓔ A) → LogEqR Δ R i t₁ t₂ (Ⓔ B) →
    LogEqR Δ R i (Term.select s₁ t₁) (Term.select s₂ t₂) (Ⓔ ((A ⨁ B) ⨁ (A ⨂ B))) := by
  intro hR hA hB hs ht
  intro j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨_, _, _, _, _, _, R₁, R₂, R₁', R₂', X, Vu, Vw⟩ := hs.run₂ hR ht hj hW hΔ C
  exact TRel.intro (.select R₁ R₁') (.select R₂ R₂') X (VRel.select hA hB Vu Vw)

/-- `fix`: the delayed recursive calls are related by induction on the index. -/
theorem LogEqR.fix {Δ Γ R R' i b₁ b₂ A} : LaterRel Γ R → A.Closed →
    (∀ {j W γ₁ γ₂} {u₁ u₂ : MVal}, R j W γ₁ γ₂ → VRel j (Ⓐ A) W u₁ u₂ →
      R' j W (u₁.val :: γ₁) (u₂.val :: γ₂)) → Typed₂ Δ (Ⓐ A :: Γ) b₁ b₂ A → LogEqR Δ R' i b₁ b₂ A →
    LogEqR Δ R i (Term.fix b₁) (Term.fix b₂) A := by
  intro hR hA hR' tb hb
  have H : ∀ j, j ≤ i → ∀ W, W.Wf j → W.Over Δ → ∀ γ₁ γ₂, R j W γ₁ γ₂ →
      VRel j (Ⓐ A) W (MVal.delay (Term.fix (b₁.subs γ₁ 1)))
        (MVal.delay (Term.fix (b₂.subs γ₂ 1))) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
        intro hj W hW hΔ γ₁ γ₂ C
        refine VRel.delayA_def.mpr ⟨_, _, rfl, rfl, hR.subsL hΔ C (.fix hA tb.left),
          hR.subsR hΔ C (.fix hA tb.right),
          fun k hk τ W' T => ⟨?_, ih k hk (by omega) W' T.wf (T.over hΔ) γ₁ γ₂
            (hR.tick (hR.down C hk) T)⟩⟩
        have Vd := ih k hk (by omega) W' T.wf (T.over hΔ) γ₁ γ₂ (hR.tick (hR.down C hk) T)
        obtain ⟨r₁, r₂, W₁, R₁, R₂, X, Vr⟩ :=
          (hb k (by omega) W' T.wf (T.over hΔ) _ _
            (hR' (hR.tick (hR.down C hk) T) Vd)).elim
        refine TRel.intro (.fix ?_) (.fix ?_) X Vr
        · rwa [Term.sub, Term.subs_subs_closed (hR.closedL C)]
        · rwa [Term.sub, Term.subs_subs_closed (hR.closedR C)]
  intro j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨r₁, r₂, W₁, R₁, R₂, X, Vr⟩ :=
    (hb j hj W hW hΔ _ _ (hR' C (H j hj W hW hΔ γ₁ γ₂ C))).elim
  refine TRel.intro (.fix ?_) (.fix ?_) X Vr
  · rwa [Term.sub, Term.subs_subs_closed (hR.closedL C)]
  · rwa [Term.sub, Term.subs_subs_closed (hR.closedR C)]

/-- `fix` for `CRel`. -/
theorem LogEq.fix {Δ Γ i b₁ b₂ A} : A.Closed → Ctx.Closed Γ → Typed₂ Δ (Ⓐ A :: Γ) b₁ b₂ A →
    LogEq Δ (Ⓐ A :: Γ) i b₁ b₂ A → LogEq Δ Γ i (Term.fix b₁) (Term.fix b₂) A :=
  fun hA hΓ tb hb => LogEqR.fix (CRel.laterRel hΓ) hA (fun C V => .cons V C) tb hb

theorem LogEqR.head {Δ R i s₁ s₂ A} : LogEqR Δ R i s₁ s₂ (.sig A) →
    LogEqR Δ R i (Term.head s₁) (Term.head s₂) A := by
  intro hs
  intro j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨u₁, u₂, W₁, R₁, R₂, X₁, Vu⟩ := hs.run hj hW hΔ C
  obtain ⟨l₁, l₂, s₁, s₂, rfl, rfl, hl₁, hl₂, -, -, Vhd, -⟩ := VRel.sig_def.mp Vu
  exact TRel.intro (.head R₁ hl₁) (.head R₂ hl₂) X₁ Vhd

theorem LogEqR.tail {Δ R i s₁ s₂ A} : LogEqR Δ R i s₁ s₂ (.sig A) →
    LogEqR Δ R i (Term.tail s₁) (Term.tail s₂) (Ⓔ (.sig A)) := by
  intro hs
  intro j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨u₁, u₂, W₁, R₁, R₂, X₁, Vu⟩ := hs.run hj hW hΔ C
  obtain ⟨l₁, l₂, -, -, rfl, rfl, -⟩ := VRel.sig_def.mp Vu
  exact TRel.intro (.tail R₁) (.tail R₂) X₁ (VRel.tail_loc Vu)

theorem LogEqR.watch {Δ R i s₁ s₂ A} : LogEqR Δ R i s₁ s₂ (.sig (A ⨁ 𝟭)) →
    LogEqR Δ R i (Term.watch s₁) (Term.watch s₂) (Ⓔ A) := by
  intro hs
  intro j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨u₁, u₂, W₁, R₁, R₂, X₁, Vu⟩ := hs.run hj hW hΔ C
  obtain ⟨l₁, l₂, -, -, rfl, rfl, -⟩ := VRel.sig_def.mp Vu
  exact TRel.intro (.watch R₁) (.watch R₂) X₁ (VRel.watch_loc Vu)

end Equality
