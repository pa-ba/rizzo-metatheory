import AsyncRaTT.Embedding.Properties

/-!
Compatibility of the logical relation for `delay` and for clock expressions.
-/

namespace ToRizzo

------------------------------------------------
-- Delayed computations                       --
------------------------------------------------

/-- The relation at `Ⓔ A` between a location storing `tA` and `delay F ⊛ c`,
given that `tA` and `F` applied to each value a tick provides are related. -/
theorem VRel.delay_intro {Δ m A T W} {l : AsyncRaTT.Loc} {tA : AsyncRaTT.Term}
    {θ : AsyncRaTT.ClockExp} {F : Term} {c : MVal} : W.σ.gc.lookup l = some tA →
    l.clock = θ.clockOf → F.Closed → c.val.Closed → ClockRel Δ θ T m W c →
    (∀ m' (W' : World) (r : MVal), m = m' + 1 → TickRel Δ θ T m' W' r →
      TRel Δ m' A W' tA (F.app r.val)) →
    VRel Δ m (.later A) W (.loc l) (MVal.appE (MVal.delay F) c) := by
  intro hl hΘ hF hc CR hbody
  have hclosed : (MVal.appE (MVal.delay F) c).val.Closed := ⟨hF, hc⟩
  have hvalid : ∀ ε : Env, Valid (MVal.appE (MVal.delay F) c).val ε → Valid c.val ε :=
    fun ε hV l' hl' => hV l' (by simp [MVal.appE, MVal.delay, Term.locs, hl'])
  have hticked : ∀ (η : Heap) (κ : Chan),
      (MVal.appE (MVal.delay F) c).ticked η κ = c.ticked η κ := by
    intro η κ; simp [MVal.ticked, MVal.appE, MVal.delay, Term.ticked]
  have hclockOf : (AsyncRaTT.Term.loc l).clockOf = θ.clockOf := hΘ
  refine VRel.later_iff.mpr ⟨.inl ⟨l, rfl⟩, hclosed,
    fun es e Wk W' Ts Tk hes => ⟨?_, fun hκ m' hm => ?_⟩⟩
  · rw [hticked, hclockOf]
    exact CR.ticked (Ts.mono_valid hvalid) (Tk.mono_valid hvalid) (by simpa [hclockOf] using hes)
  · subst hm
    obtain ⟨r, ε', Advc, TR⟩ := CR.adv (Ts.mono_valid hvalid) (Tk.mono_valid hvalid)
      (by simpa [hclockOf] using hes) (by simpa [hclockOf] using hκ)
    obtain ⟨a', σ', rv, ε'', Ra, Rr, V⟩ := TRel_def.mp (hbody m' ⟨W'.σ, ε'⟩ r rfl TR)
    obtain ⟨η, hη, hσ⟩ := Tk.async
    have hlk : Wk.σ.gc.lookup l = some tA :=
      Ts.lookup_gc (fun e' he' => hes e' he') hl
    obtain ⟨ηN, ηL, hstore, hlookN⟩ :=
      AsyncRaTT.Store.lookup_tick hlk hκ hη hσ
    refine ⟨a', σ', rv, ε'', ?_, .appE Advc Rr, V⟩
    rw [hstore]
    exact .advLoc hlookN (hstore ▸ Ra)


------------------------------------------------
-- The `delay` case                          --
------------------------------------------------

/-- The Rizzo variables for the variables `zs` used by `adv∀` hold thunks, with bodies `ss`. -/
lemma advA_shapes {Δ} {Γ : AsyncRaTT.Ctx} {e S m W γA γR} : CRel Δ Γ e S m W γA γR →
    ∀ (zs : List Nat), (∀ z ∈ zs, ∃ B acc, Γ.lookup z = some (.always B, acc)) →
    ∃ ss : List Term, List.Forall₂ (fun z s => γR[e.ρ z]? = some (Term.delay s)) zs ss ∧
      ∀ s ∈ ss, s.Closed := by
  intro C
  intro zs
  induction zs with
  | nil => intro _; exact ⟨[], .nil, by simp⟩
  | cons z zs ih =>
    intro hz
    obtain ⟨B, acc, L⟩ := hz z (by simp)
    obtain ⟨a, r, hA, hR, V⟩ := C.var L (Or.inr trivial)
    obtain ⟨s, hrv⟩ := V.always_delay
    obtain ⟨ss, hss, hsc⟩ := ih (fun z' hz' => hz z' (by simp [hz']))
    exact ⟨s :: ss, .cons (by rw [hR, hrv]) hss,
      List.forall_mem_cons.mpr ⟨by simpa [hrv, Term.ClosedAt] using V.closedR, hsc⟩⟩

/-- Forcing the thunks of `advA_shapes` in sequence; each value is related to
every Async RaTT evaluation of the corresponding `adv∀`. -/
lemma advA_force {Δ} {Γ : AsyncRaTT.Ctx} {e S m W γA γR} (C : CRel Δ Γ e S (m + 1) W γA γR)
    {σ : AsyncRaTT.Store} :
    ∀ {zs : List Nat} {ss : List Term},
      List.Forall₂ (fun z s => γR[e.ρ z]? = some (Term.delay s)) zs ss →
      (∀ z ∈ zs, ∃ B acc, Γ.lookup z = some (.always B, acc)) → ∀ ε : Env,
      ∃ (ps : List MVal) (ε' : Env), EvalSeq ss ε (ps.map Subtype.val) ε' ∧ ε.le ε' ∧
        (∀ p ∈ ps, p.val.Closed) ∧
        ∀ ε₂ : Env, ε'.now.le ε₂.now → ε'.chans.le ε₂.chans →
          List.Forall₂ (fun z (p : MVal) => ∀ B acc, Γ.lookup z = some (.always B, acc) →
            ∃ a, γA[z]? = some a ∧ AdvARel Δ B m ⟨σ, ε₂⟩ a p) zs ps := by
  intro zs ss hss
  induction hss with
  | nil => intro _ ε; exact ⟨[], ε, .nil, Env.refl _, by simp, fun _ _ _ => .nil⟩
  | @cons z s zs ss hzs hss ih =>
    intro hz ε
    obtain ⟨B, acc, L⟩ := hz z (by simp)
    obtain ⟨a, r, hA, hR, V⟩ := C.var L (Or.inr trivial)
    have hrv : r.val = Term.delay s := by rw [hR] at hzs; exact Option.some.inj hzs
    obtain ⟨p, ε₁, Rp, AR⟩ := VRel.always_force (σ := σ) (ε := ε) V hrv
    obtain ⟨ps, ε', Rs, hle, hpc, hAR⟩ := ih (fun z' hz' => hz z' (by simp [hz'])) ε₁
    refine ⟨p :: ps, ε', .cons s p ss _ Rp Rs, Rp.incr.trans hle, ?_, ?_⟩
    · exact List.forall_mem_cons.mpr ⟨AR.closed, hpc⟩
    · intro ε₂ h₁ h₂
      refine .cons (fun B' acc' L' => ⟨a, hA, ?_⟩) (hAR ε₂ h₁ h₂)
      have : B' = B := by rw [L] at L'; simp at L'; exact L'.1.symm
      subst this
      exact EvalRel.mono (W := ⟨σ, ε₁⟩) (W' := ⟨σ, ε₂⟩)
        ⟨.refl _, hle.store.now.trans h₁, hle.chans.trans h₂⟩ AR

/-- The context relation for the body of a `delay`, mirroring `Inv.enter`. -/
lemma CRel.enter {Δ} {Γ : AsyncRaTT.Ctx} {θ T e S m W γA γR} {zs : List Nat}
    {σ : AsyncRaTT.Store} {ε₂} {c : MVal} {ps : List MVal} : CRel Δ Γ e S (m + 1) W γA γR →
    AsyncRaTT.ClockTy Δ Γ θ T → TickRel Δ (θ.subst γA 0) T m ⟨σ, ε₂⟩ c →
    (∀ p ∈ ps, p.val.Closed) →
    List.Forall₂ (fun z (p : MVal) => ∀ B acc, Γ.lookup z = some (.always B, acc) →
        ∃ a, γA[z]? = some a ∧ AdvARel Δ B m ⟨σ, ε₂⟩ a p) zs ps →
    CRel Δ (Γ.tick θ) (e.enter zs) (· ∈ zs) m ⟨σ, ε₂⟩ γA
      (c.val :: (ps.map Subtype.val).reverse ++ γR) := by
  intro C CT TR hpc hps
  have hlen : ps.length = zs.length := hps.length_eq.symm
  have hrev := List.forall₂_reverse_iff.mpr hps
  constructor
  · exact C.closedA
  · exact C.valueA
  · refine List.forall_mem_cons.mpr ⟨TR.closed, List.forall_mem_append.mpr ⟨?_, C.closedR⟩⟩
    simpa using hpc
  · intro x A₀ acc L h
    simp only [AsyncRaTT.Ctx.lookup, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at L
    obtain ⟨A, acc', L, rfl, rfl⟩ := L
    have hA : A.Stable := h.resolve_left (by simp)
    obtain ⟨a, r, hA', hR, V⟩ := C.var L (Or.inr hA)
    refine ⟨a, r, hA', ?_, (VRel.stable hA V).down⟩
    rw [TrEnv.enter, List.cons_append, List.getElem?_cons_succ,
      List.getElem?_append_right (by simp [hlen]), ← hR]
    congr 1
    simp [hlen]
  · intro Γ₀ θ₀ k A L CT'
    cases L
    refine ⟨c, rfl, ?_⟩
    rw [← CT.unique CT', List.drop_zero]
    exact TR
  · intro z B hz L
    simp only [AsyncRaTT.Ctx.lookup, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at L
    obtain ⟨B', acc', L, hB, -⟩ := L
    have hz' : z ∈ zs.reverse := List.mem_reverse.mpr hz
    have hi : zs.reverse.idxOf z < zs.reverse.length := List.idxOf_lt_length_iff.mpr hz'
    have hi' : zs.reverse.idxOf z < ps.reverse.length := by
      rw [List.length_reverse, hlen, ← List.length_reverse]; exact hi
    have hP := hrev.get hi hi'
    have hzget : zs.reverse.get ⟨zs.reverse.idxOf z, hi⟩ = z := by simp
    rw [hzget] at hP
    obtain ⟨a, hA, AR⟩ := hP B acc' (by rw [L, hB])
    refine ⟨a, ps.reverse.get ⟨zs.reverse.idxOf z, hi'⟩, hA, ?_, AR⟩
    rw [TrEnv.enter_α (by simpa using hi'), List.getElem?_eq_getElem hi']
    rfl

/-- Compatibility for `delay`. -/
theorem compat_delay {Δ} {Γ : AsyncRaTT.Ctx} {θ K A T} {e : TrEnv} {S m} {W : World} {γA γR} :
    CRel Δ Γ e S m W γA γR → AsyncRaTT.ClockTy Δ Γ θ T →
    (∀ z ∈ advAVars K, ∃ B acc, Γ.lookup z = some (.always B, acc)) →
    (tr (e.enter (advAVars K)) K).ClosedAt ((advAVars K).length + 1 + γR.length) →
    (∃ (c : MVal) (εc : Env), ((trClock e θ).subs γR 0, W.ε) ⇓ (c, εc) ∧
      ClockRel Δ (θ.subst γA 0) T m ⟨W.σ, εc⟩ c) →
    (∀ (m' : Nat) (W' : World) (γR' : List Term),
      γR'.length = (advAVars K).length + 1 + γR.length →
      CRel Δ (Γ.tick θ) (e.enter (advAVars K)) (· ∈ advAVars K) m' W' γA γR' →
      TRel Δ m' A W' (K.subst γA 0) ((tr (e.enter (advAVars K)) K).subs γR' 0)) →
    TRel Δ m (.later A) W ((AsyncRaTT.Term.delay θ K).subst γA 0)
      ((tr e (.delay θ K)).subs γR 0) := by
  intro C CT hzs hu ihθ ihK
  obtain ⟨c, εc, Rc, CR⟩ := ihθ
  obtain ⟨ss, hss, hsc⟩ := advA_shapes C (advAVars K) hzs
  have hlen : ss.length = (advAVars K).length := hss.length_eq.symm
  have Rfold := Eval.foldl_appA_vars (ε := W.ε) (G := Term.nlam (advAVars K).length
    (Term.lam ((tr (e.enter (advAVars K)) K).subs γR ((advAVars K).length + 1)))) hss
  have hFc : (Term.apps (Term.nlam (advAVars K).length
      (Term.lam ((tr (e.enter (advAVars K)) K).subs γR ((advAVars K).length + 1)))) ss).Closed :=
    Term.ClosedAt.apps
      (by simp only [Term.closedAt_nlam, Nat.zero_add]
          exact Term.ClosedAt.subs C.closedR hu) hsc
  have hrw : (tr e (.delay θ K)).subs γR 0
      = Term.appE
          ((advAVars K).foldl (fun f z => Term.appA f ((Term.var (e.ρ z)).subs γR 0))
            (Term.delay (Term.nlam (advAVars K).length
              (Term.lam ((tr (e.enter (advAVars K)) K).subs γR ((advAVars K).length + 1))))))
          ((trClock e θ).subs γR 0) := by
    simp only [tr, Term.subs, Term.subs_foldl_appA, Term.subs_nlam, Nat.zero_add]
  rw [hrw, show (AsyncRaTT.Term.delay θ K).subst γA 0
      = .delay (θ.subst γA 0) (K.subst γA 0) from rfl]
  refine TRel.intro AsyncRaTT.Eval.delay (Eval.appE Rfold Rc) ?_
  refine VRel.delay_intro AsyncRaTT.Store.lookup_allocLater rfl hFc (ClockRel.closed CR)
    (ClockRel.mono (W := ⟨W.σ, εc⟩)
      (W' := ⟨W.σ.allocLater (W.σ.fresh (θ.subst γA 0).clockOf) (K.subst γA 0), εc⟩)
      ⟨AsyncRaTT.Store.le.allocLater, AList.refl _, AList.refl _⟩ CR) ?_
  rintro m' W' r rfl TR
  obtain ⟨ps, ε₂, Rs, hle, hpc, hARs⟩ := advA_force (σ := W'.σ) C hss hzs W'.ε
  have hps : ps.length = ss.length := by
    have := Rs.length; simpa using this
  have hrsc : ∀ v ∈ (ps.map Subtype.val).reverse, v.Closed := by
    intro v hv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hv)
    exact hpc p hp
  have Cbody := CRel.enter C CT
    (TickRel.mono (W := W') (W' := ⟨W'.σ, ε₂⟩) ⟨.refl _, hle.store.now, hle.chans⟩ TR)
    hpc (hARs ε₂ (AList.refl _) (AList.refl _))
  obtain ⟨a', σ', rr, ε₃, RA, RR, V⟩ :=
    TRel_def.mp (ihK m' ⟨W'.σ, ε₂⟩ _ (by simp [hps, hlen]; omega) Cbody)
  refine TRel.intro RA ?_ V
  have Rapps := Eval.apps_nlam_seq (k := 0) (body := (tr (e.enter (advAVars K)) K).subs γR
      ((advAVars K).length + 1)) (f := Term.nlam (advAVars K).length
      (Term.lam ((tr (e.enter (advAVars K)) K).subs γR ((advAVars K).length + 1))))
    (by rw [Nat.add_zero, hlen]; exact Eval.value IsMValue.nlam_lam) Rs
    (fun v hv => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
      exact hpc p hp)
  simp only [Nat.zero_add, Term.nlam] at Rapps
  refine Eval.app Rapps (Eval.value r.property) ?_
  rw [show (((tr (e.enter (advAVars K)) K).subs γR ((advAVars K).length + 1)).subs
      ((ps.map Subtype.val).reverse) 1).sub r.val
      = (tr (e.enter (advAVars K)) K).subs (r.val :: (ps.map Subtype.val).reverse ++ γR) 0 from by
    rw [show (advAVars K).length + 1 = 1 + ((ps.map Subtype.val).reverse).length from by
        simp [hps, hlen]; omega,
      Term.subs_append_closed C.closedR, Term.sub,
      Term.subs_subs_closed (γ := (ps.map Subtype.val).reverse ++ γR)
        (fun v hv => by
          rcases List.mem_append.mp hv with h | h
          · exact hrsc v h
          · exact C.closedR v h)]
    rfl]
  exact RR

------------------------------------------------
-- Compatibility for clock expressions        --
------------------------------------------------

/-- The relation at `Ⓔ A` of a component the tick does not concern holds at
the next lower index in every later world. -/
lemma VRel.later_idle {Δ m A W Wk W' W'' es e v} {c : MVal} : VRel Δ (m + 1) (.later A) W v c →
    Ticks Δ (Valid c.val) W es Wk → Tick Δ (Valid c.val) Wk e W' →
    (∀ e' ∈ es, e'.chan ∉ v.clockOf) → e.chan ∉ v.clockOf → W'.le W'' →
    VRel Δ m (.later A) W'' v c :=
  fun V Ts Tk hes hκ hW =>
    VRel.down (VRel.mono hW (VRel.persist Tk hκ (VRel.persist_ticks Ts hes V)))

/-- For a tick on a union it suffices to treat two single components. -/
lemma TickRel.union_of {Δ m} {θ₁ θ₂ : AsyncRaTT.ClockExp} {A} {W : World} {r : MVal} :
    r.val.Closed →
    (∀ v₁ v₂, θ₁ = .cl v₁ → θ₂ = .cl v₂ → ∀ σ', W.σ.le σ' →
      ∃ a σ'', AsyncRaTT.Eval (.select v₁ v₂) σ' a σ'' ∧ VRel Δ m A ⟨σ'', W.ε⟩ a r) →
    TickRel Δ (.union θ₁ θ₂) A m W r := by
  intro hclosed hcl
  match θ₁, θ₂ with
  | .cl v₁, .cl v₂ => exact hcl v₁ v₂ rfl rfl
  | .cl _, .union _ _ | .union _ _, _ => exact hclosed

theorem compat_clock_cl {Δ m A} {W : World} {γA : List AsyncRaTT.Term} {γR : List Term}
    {e : TrEnv} {v : AsyncRaTT.Term} : v.IsValue → (∀ a ∈ γA, a.IsValue) →
    TRel Δ m (.later A) W (v.subst γA 0) ((tr e v).subs γR 0) →
    ∃ (c : MVal) (εc : Env), ((trClock e (.cl v)).subs γR 0, W.ε) ⇓ (c, εc) ∧
      ClockRel Δ ((AsyncRaTT.ClockExp.cl v).subst γA 0) A m ⟨W.σ, εc⟩ c := by
  intro hv hγA ih
  obtain ⟨a', σ', c, εc, RA, RR, V⟩ := TRel_def.mp ih
  obtain ⟨rfl, rfl⟩ := AsyncRaTT.Eval.value_inv (AsyncRaTT.Term.IsValue.subst hγA hv) RA
  exact ⟨c, εc, RR, V⟩

theorem compat_clock_union {Δ m A₁ A₂} {W : World} {γA : List AsyncRaTT.Term} {γR : List Term}
    {e : TrEnv} {θ₁ θ₂ : AsyncRaTT.ClockExp} :
    (∃ (c₁ : MVal) (ε₁ : Env), ((trClock e θ₁).subs γR 0, W.ε) ⇓ (c₁, ε₁) ∧
      ClockRel Δ (θ₁.subst γA 0) A₁ m ⟨W.σ, ε₁⟩ c₁) →
    (∀ W' : World, W.le W' → ∃ (c₂ : MVal) (ε₂ : Env),
      ((trClock e θ₂).subs γR 0, W'.ε) ⇓ (c₂, ε₂) ∧
      ClockRel Δ (θ₂.subst γA 0) A₂ m ⟨W'.σ, ε₂⟩ c₂) →
    ∃ (c : MVal) (εc : Env), ((trClock e (.union θ₁ θ₂)).subs γR 0, W.ε) ⇓ (c, εc) ∧
      ClockRel Δ ((AsyncRaTT.ClockExp.union θ₁ θ₂).subst γA 0) (A₁.selectTy A₂) m
        ⟨W.σ, εc⟩ c := by
  intro ih₁ ih₂
  obtain ⟨c₁, ε₁, R₁, CR₁⟩ := ih₁
  obtain ⟨c₂, ε₂, R₂, CR₂⟩ := ih₂ ⟨W.σ, ε₁⟩ (World.le.of_eval (.refl _) R₁.incr)
  have hc₁ : c₁.val.Closed := ClockRel.closed CR₁
  have hc₂ : c₂.val.Closed := ClockRel.closed CR₂
  have CR₁' : ClockRel Δ (θ₁.subst γA 0) A₁ m ⟨W.σ, ε₂⟩ c₁ :=
    ClockRel.mono (W := ⟨W.σ, ε₁⟩) (W' := ⟨W.σ, ε₂⟩)
      ⟨.refl _, R₂.incr.store.now, R₂.incr.chans⟩ CR₁
  rw [show (trClock e (.union θ₁ θ₂)).subs γR 0
      = Term.app (Term.app selectFn ((trClock e θ₁).subs γR 0)) ((trClock e θ₂).subs γR 0) from by
    simp [trClock, Term.subs, selectFn_closed.subs]]
  refine ⟨MVal.appE (MVal.delay (selectBody c₁.val c₂.val)) (MVal.select c₁ c₂), ε₂,
    selectFn_eval hc₁ hc₂ R₁ R₂, ?_⟩
  have hsub₁ : ∀ ε : Env,
      Valid (MVal.appE (MVal.delay (selectBody c₁.val c₂.val)) (MVal.select c₁ c₂)).val ε →
      Valid c₁.val ε :=
    fun ε hV l hl => hV l (by simp [MVal.appE, MVal.delay, MVal.select, Term.locs]; tauto)
  have hsub₂ : ∀ ε : Env,
      Valid (MVal.appE (MVal.delay (selectBody c₁.val c₂.val)) (MVal.select c₁ c₂)).val ε →
      Valid c₂.val ε :=
    fun ε hV l hl => hV l (by simp [MVal.appE, MVal.delay, MVal.select, Term.locs]; tauto)
  refine ⟨⟨selectBody_closed hc₁ hc₂, hc₁, hc₂⟩, fun es e Wk W' Ts Tk hes => ?_⟩
  have hes₁ : ∀ e' ∈ es, e'.chan ∉ (θ₁.subst γA 0).clockOf :=
    fun e' he' h => hes e' he' (by simp [AsyncRaTT.ClockExp.clockOf, h])
  have hes₂ : ∀ e' ∈ es, e'.chan ∉ (θ₂.subst γA 0).clockOf :=
    fun e' he' h => hes e' he' (by simp [AsyncRaTT.ClockExp.clockOf, h])
  have ht₁ := CR₁'.ticked (Ts.mono_valid hsub₁) (Tk.mono_valid hsub₁) hes₁
  have ht₂ := CR₂.ticked (Ts.mono_valid hsub₂) (Tk.mono_valid hsub₂) hes₂
  have hagree : (MVal.appE (MVal.delay (selectBody c₁.val c₂.val))
        (MVal.select c₁ c₂)).ticked W'.ε.now e.chan = true ↔
      e.chan ∈ (AsyncRaTT.ClockExp.union (θ₁.subst γA 0) (θ₂.subst γA 0)).clockOf := by
    simp only [MVal.ticked, MVal.appE, MVal.delay, MVal.select, Term.ticked,
      AsyncRaTT.ClockExp.clockOf, Finset.mem_union, decide_eq_true_eq]
    rw [ht₁, ht₂]
  refine ⟨hagree, fun hκ m' hm => ?_⟩
  subst hm
  obtain ⟨η, hη, hσW⟩ := Tk.async
  obtain ⟨ηN, ηL, hW'σ⟩ := AsyncRaTT.Store.tick_le_inv hσW
  simp only [AsyncRaTT.ClockExp.clockOf, Finset.mem_union] at hκ
  by_cases h₁ : e.chan ∈ (θ₁.subst γA 0).clockOf <;>
    by_cases h₂ : e.chan ∈ (θ₂.subst γA 0).clockOf
  -- both components tick
  · obtain ⟨r₁, ε'₁, Adv₁, TR₁⟩ := CR₁'.adv (Ts.mono_valid hsub₁) (Tk.mono_valid hsub₁) hes₁ h₁
    have Tk₂ : Tick Δ (Valid c₂.val) Wk e ⟨W'.σ, ε'₁⟩ :=
      ⟨Tk.event, Tk.async, Tk.rizzo.adv Adv₁,
        Valid.mono Adv₁.incr.store.now (hsub₂ _ Tk.valid)⟩
    obtain ⟨r₂, ε'₂, Adv₂, TR₂⟩ := CR₂.adv (Ts.mono_valid hsub₂) Tk₂ hes₂ h₂
    refine ⟨MVal.in2 (MVal.pair r₁ r₂), ε'₂,
      Adv.appE (Adv.select3 (ht₁.mpr h₁) (ht₂.mpr h₂) Adv₁ Adv₂) (selectBody_eval3 hc₁ hc₂),
      TickRel.union_of ⟨TR₁.closed, TR₂.closed⟩ ?_⟩
    intro v₁ v₂ hv₁ hv₂ σ' hσ'
    rw [hv₁] at TR₁ h₁
    rw [hv₂] at TR₂ h₂
    simp only [TickRel] at TR₁ TR₂
    obtain ⟨ηN', ηL', rfl⟩ := AsyncRaTT.Store.tick_le_inv (hW'σ ▸ hσ')
    obtain ⟨a₁, σ₁, Ra₁, Va₁⟩ := TR₁ _ hσ'
    obtain ⟨a₂, σ₂, Ra₂, Va₂⟩ := TR₂ σ₁ (hσ'.trans Ra₁.incr)
    refine ⟨_, σ₂, AsyncRaTT.Eval.select3 (by simpa [AsyncRaTT.ClockExp.clockOf] using h₁)
      (by simpa [AsyncRaTT.ClockExp.clockOf] using h₂) Ra₁ Ra₂, ?_⟩
    exact VRel.sum_def.mpr (.inr ⟨_, MVal.pair r₁ r₂, rfl, rfl,
      VRel.prod_def.mpr ⟨a₁, a₂, r₁, r₂, rfl, rfl,
        Va₁.mono (World.le.of_eval (W := ⟨σ₁, ε'₁⟩) Ra₂.incr Adv₂.incr), Va₂⟩⟩)
  -- only the first component ticks
  · obtain ⟨r₁, ε'₁, Adv₁, TR₁⟩ := CR₁'.adv (Ts.mono_valid hsub₁) (Tk.mono_valid hsub₁) hes₁ h₁
    refine ⟨MVal.in1 (MVal.in1 (MVal.pair r₁ c₂)), ε'₁,
      Adv.appE (Adv.select1 (ht₁.mpr h₁) (fun hh => h₂ (ht₂.mp hh)) Adv₁)
        (selectBody_eval1 hc₁ hc₂), TickRel.union_of ⟨TR₁.closed, hc₂⟩ ?_⟩
    intro v₁ v₂ hv₁ hv₂ σ' hσ'
    rw [hv₁] at TR₁ h₁
    rw [hv₂] at h₂ hes₂ CR₂
    simp only [TickRel] at TR₁
    simp only [ClockRel] at CR₂
    have hcl₂ : ¬ e.chan ∈ v₂.clockOf := by simpa [AsyncRaTT.ClockExp.clockOf] using h₂
    obtain ⟨ηN', ηL', rfl⟩ := AsyncRaTT.Store.tick_le_inv (hW'σ ▸ hσ')
    obtain ⟨a₁, σ₁, Ra₁, Va₁⟩ := TR₁ _ hσ'
    refine ⟨_, σ₁, AsyncRaTT.Eval.select1 (by simpa [AsyncRaTT.ClockExp.clockOf] using h₁)
      hcl₂ Ra₁, ?_⟩
    refine VRel.sum_def.mpr (.inl ⟨_, MVal.in1 (MVal.pair r₁ c₂), rfl, rfl, ?_⟩)
    refine VRel.sum_def.mpr (.inl ⟨_, MVal.pair r₁ c₂, rfl, rfl, ?_⟩)
    exact VRel.prod_def.mpr ⟨a₁, v₂, r₁, c₂, rfl, rfl, Va₁,
      CR₂.later_idle (Ts.mono_valid hsub₂) (Tk.mono_valid hsub₂)
        (fun e' he' => by simpa [AsyncRaTT.ClockExp.clockOf] using hes₂ e' he') hcl₂
        (World.le.of_eval (W := W') (hσ'.trans Ra₁.incr) Adv₁.incr)⟩
  -- only the second component ticks
  · obtain ⟨r₂, ε'₂, Adv₂, TR₂⟩ := CR₂.adv (Ts.mono_valid hsub₂) (Tk.mono_valid hsub₂) hes₂ h₂
    refine ⟨MVal.in1 (MVal.in2 (MVal.pair c₁ r₂)), ε'₂,
      Adv.appE (Adv.select2 (ht₂.mpr h₂) (fun hh => h₁ (ht₁.mp hh)) Adv₂)
        (selectBody_eval2 hc₁ hc₂), TickRel.union_of ⟨hc₁, TR₂.closed⟩ ?_⟩
    intro v₁ v₂ hv₁ hv₂ σ' hσ'
    rw [hv₂] at TR₂ h₂
    rw [hv₁] at h₁ hes₁ CR₁'
    simp only [TickRel] at TR₂
    simp only [ClockRel] at CR₁'
    have hcl₁ : ¬ e.chan ∈ v₁.clockOf := by simpa [AsyncRaTT.ClockExp.clockOf] using h₁
    obtain ⟨ηN', ηL', rfl⟩ := AsyncRaTT.Store.tick_le_inv (hW'σ ▸ hσ')
    obtain ⟨a₂, σ₂, Ra₂, Va₂⟩ := TR₂ _ hσ'
    refine ⟨_, σ₂, AsyncRaTT.Eval.select2 hcl₁
      (by simpa [AsyncRaTT.ClockExp.clockOf] using h₂) Ra₂, ?_⟩
    refine VRel.sum_def.mpr (.inl ⟨_, MVal.in2 (MVal.pair c₁ r₂), rfl, rfl, ?_⟩)
    refine VRel.sum_def.mpr (.inr ⟨_, MVal.pair c₁ r₂, rfl, rfl, ?_⟩)
    exact VRel.prod_def.mpr ⟨v₁, a₂, c₁, r₂, rfl, rfl,
      CR₁'.later_idle (Ts.mono_valid hsub₁) (Tk.mono_valid hsub₁)
        (fun e' he' => by simpa [AsyncRaTT.ClockExp.clockOf] using hes₁ e' he') hcl₁
        (World.le.of_eval (W := W') (hσ'.trans Ra₂.incr) Adv₂.incr), Va₂⟩
  -- at least one component must tick
  · exact absurd hκ (by simp [h₁, h₂])

end ToRizzo
