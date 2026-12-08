import Rizzo.Equality.TickWorlds
import Rizzo.Equality.Owned
import Rizzo.Equality.Laws

/-!
Owned equality in the relation of full Rizzo: validity of the rules of
`Γ ⊢[Δ] s ≗ t ⦂ A` (other than `keepS`, `watch_map_mkSig`) and of `sig`.

`s ≗ t ⦂ A`: `s` and `t` are equal as a value that is used once, now, and stored
as the tail of one signal. That signal consults its tail only until the tail
ticks, and holds it alone, so the tail may *own* signals its evaluation allocated
and nothing else refers to (`Owned`); `Own` carries that reading to every type.
-/

open Typ Term

namespace Equality

-----------------------------------------
-- Links, and what an update stores    --
-----------------------------------------

/-- **A signal an update gave the contents of `l'`** (in `Y` below) is linked as `l'` is. -/
lemma World.Linked.updatedL {W Y : World} {B l l'} {s' : Sig} {t₂ : MVal} {Δ'} : Y.le W →
    ⊢[Δ'] Y.ε₁.now ⦂now → l' ∈ Y.ε₁.now → W.ε₁.now.lookup l = some (s'.tickAt Y.ε₁.now l') →
    Y.Linked B (MVal.tail l') t₂ → W.Linked B (MVal.tail l) t₂ := by
  intro hY TY ml' hl h
  obtain ⟨q, hq⟩ := Heap.tailOf_eq_tail Y.ε₁.now l'
  have h' : Y.Linked B (MVal.tail q) t₂ := by
    have := World.Linked.tailOfL TY ml' h
    rwa [hq] at this
  exact World.Linked.stepL hl (by show Y.ε₁.now.tailOf l' = _; exact hq) (h'.mono hY)

-----------------------------------
-- `tail` of a signal it owns    --
-----------------------------------

/-- **`tail ℓ` against the stored tail of `ℓ`**: if `ℓ`'s stored tail `d₁` is related
to `d₂` in a world `X` below `ℓ`, then `tail ℓ` and `d₂` are related as stored
tails owning `ℓ`. -/
theorem OwnRel.tail_own {A} :
    ∀ {j : Nat} {W X : World} {ℓ : Loc} {a d₁ d₂ : MVal}
    {b : Bool}, X.Wf j → X.le W → X.ε₁.now.le (W.ε₁.now.below ℓ) →
    VRel j (Ⓔ (.sig A)) X d₁ d₂ → W.ε₁.now.lookup ℓ = some ⟨A, a, b, d₁⟩ →
    OwnRel j (.sig A) W (some ℓ) none (MVal.tail ℓ) d₂ := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro W X ℓ a d₁ d₂ b hX hXW hbel V hℓ
  obtain ⟨-, Td₂⟩ := V.delayE_wf
  have Tℓ : ⊢[W.Δ₁, W.ε₁.now.type] Term.loc ℓ ⦂ .sig A := .loc (by simp [Heap.type_lookup, hℓ])
  refine OwnRel_def.mpr ⟨.tail Tℓ, hasTypeR_mono hXW Td₂, fun k hk τ P M A₁ A₂ T S => ?_⟩
  obtain ⟨pℓ, gn, -⟩ := S.own₁
  obtain ⟨-, XR⟩ := S.own₂
  -- the world at the moment of `ℓ`, the right machine where the tick world has it
  have TM : Tick k X τ M := by
    exact S.tick X hXW (by simpa using hbel) (by simp) hX.mem
  have XM : World.Ext k M (M.onlyR P.ε₂) := World.Ext.onlyR_of TM.wf XR.incr T.wf.env₂
  have TM₂ : Tick k X τ (M.onlyR P.ε₂) := Tick.ext TM XM .done XR
  have hMP : (M.onlyR P.ε₂).le P :=
    ⟨S.le.now₁, AList.refl _, S.le.chans₁, AList.refl _, S.bij, S.isl⟩
  obtain ⟨ag, adv, pers⟩ := V.delayE_obl hk τ _ TM₂
  have hflag : (MVal.tail ℓ).tickedOn P.ε₁.now τ.ev₁ = d₁.tickedOn M.ε₁.now τ.ev₁ := pℓ.flag hℓ
  refine ⟨hflag.trans ag, fun e₁ e₂ hτ htk => ?_, fun hf => ?_⟩
  · subst hτ
    have htk₁ : d₁.ticked M.ε₁.now e₁.chan = true := hflag.symm.trans htk
    obtain ⟨w₁, w₂, Y, XY, R₁, R₂, Vw⟩ := adv e₁ e₂ rfl htk₁
    obtain ⟨l', s', B₁, L', lkℓ⟩ := pℓ.upd hℓ rfl htk₁
    have B₁' : (d₁, M.ε₁) [e₁]⇘ (MVal.loc l', A₁) := B₁
    have d := Adv.determ R₁ B₁'
    simp only [Prod.mk.injEq] at d
    obtain ⟨rfl, hY₁⟩ := d
    have L'' : Y.ε₁.now.lookup l' = some s' := by rw [hY₁]; exact L'
    have hYn : Y.ε₁.now.le P.ε₁.now := by rw [hY₁]; exact pℓ.now.trans Heap.below_le
    have hYc : Y.ε₁.chans.le P.ε₁.chans := by rw [hY₁]; exact pℓ.chans
    have pairP : ∀ {c₁ c₂}, P.ρ c₁ c₂ → c₂ ∈ P.Δ₂ := fun h => (T.wf.ch.mem h).2
    obtain ⟨J, eJ₁, eJ₂, hPJ, hYJ, hJ, hJρ, hJi⟩ := World.merge (E₁ := P.ε₁) (E₂ := Y.ε₂)
      T.wf hMP XY (AList.refl _) R₂.incr.store.now (AList.refl _) R₂.incr.chans hYn (AList.refl _)
      hYc (AList.refl _) T.wf.env₁ XY.wf.env₂
      (fun c₁ c₂ hb hc => S.chan₁ hb (by
        have h : c₁ ∈ Y.ε₁.chans := hc
        rwa [hY₁] at h))
      (fun c₁ c₂ hb _ => pairP hb)
      (fun ι hι x hx hY => (S.isl₁ ι hι x hx).2 (by
        have h : x ∈ Y.ε₁.now := hY
        rwa [hY₁] at h))
      (fun ι hι x hx _ => T.wf.mem_locs₂ ι hι x hx)
    refine ⟨MVal.loc ℓ, w₂, J, ⟨hPJ, ⟨fun c₁ c₂ hb => ?_, fun ι hι => ?_⟩, hJ⟩,
      by rw [eJ₁]; exact .tail, by rw [eJ₂]; exact R₂, ?_⟩
    · rcases (hJρ c₁ c₂).mp hb with hb | hb
      · exact .inl hb
      · rcases XY.fresh.chan hb with hm | ⟨n₁, n₂⟩
        · exact .inl (S.bij hm)
        · obtain ⟨_, h₁, -⟩ := XY.wf.ch.typed hb
          have hc : c₁ ∈ Y.ε₁.chans := AList.lookup_isSome.mp (by rw [World.ε₁_chans, h₁]; rfl)
          rw [hY₁] at hc
          exact .inr ⟨.inr ⟨hc, n₁⟩, .inl n₂⟩
    · rcases (hJi ι).mp hι with hι | hι
      · exact .inl hι
      · rcases XY.fresh.isl ι hι with hm | ⟨n₁, n₂⟩
        · exact .inl (S.isl ι hm)
        · refine .inr ⟨fun x hx => .inr (.inr ⟨?_, n₁ x hx⟩), fun x hx => .inl (n₂ x hx)⟩
          have h := XY.wf.mem_locs₁ ι hι x hx
          rwa [hY₁] at h
    · -- `ℓ` holds what its stored tail advanced to
      obtain ⟨k₁, k₂, r₁, r₂, q₁, q₂, hr₁, hr₂, ty₁, ty₂, hhd, hlk⟩ := VRel.sig_def.mp Vw
      cases q₁
      subst q₂
      rw [L'', Option.some.injEq] at hr₁
      subst hr₁
      have lkJ : J.ε₁.now.lookup ℓ = some (s'.tickAt Y.ε₁.now l') := by
        rw [eJ₁, hY₁]; exact lkℓ
      exact VRel.sig_def.mpr ⟨ℓ, k₂, _, r₂, rfl, rfl, lkJ, AList.le.lookup hYJ.now₂ hr₂, ty₁, ty₂,
        hhd.mono hYJ, World.Linked.updatedL hYJ XY.wf.nowL (mem_now_of_lookup L'') lkJ hlk⟩
  · -- `ℓ` was not updated
    have hf₁ : d₁.tickedOn M.ε₁.now τ.ev₁ = false := hflag.symm.trans hf
    obtain ⟨b', lk'⟩ := pℓ.kept hℓ hf₁
    exact ⟨_, _, Pass.refl, ih k hk XM.wf hMP (gn.trans pℓ.now) pers lk'⟩

-----------------------------------
-- `⧁` of stored tails           --
-----------------------------------

/-- Applying related delayed functions with `⧁` keeps a pair related once, with
what it owns. -/
lemma OwnRel.appE {A B} :
    ∀ {i W} {o₁ o₂ : Option Loc} {t₁ t₂ : Term} {u₁ u₂ : MVal},
      VRel i (Ⓐ (A ⟶ B)) W (MVal.delay t₁) (MVal.delay t₂) → OwnRel i A W o₁ o₂ u₁ u₂ →
      OwnRel i B W o₁ o₂ ((MVal.delay t₁).appE u₁) ((MVal.delay t₂).appE u₂) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ n ih =>
      intro W o₁ o₂ t₁ t₂ u₁ u₂ Vt Ou
      obtain ⟨Tt₁, Tt₂⟩ := Vt.delayA_typed
      obtain ⟨Tu₁, Tu₂⟩ := Ou.wf
      refine OwnRel_def.mpr ⟨.appE (.delay Tt₁) Tu₁, .appE (.delay Tt₂) Tu₂,
        fun k hk τ P M A₁ A₂ T S => ?_⟩
      obtain ⟨agu, advu, persu⟩ := (OwnRel_def.mp Ou).2.2 k hk τ P M A₁ A₂ T S
      obtain ⟨-, perst⟩ := Vt.delayA_obl hk τ P T
      refine ⟨by rw [MVal.tickedOn_appE, MVal.tickedOn_appE, agu], fun e₁ e₂ hτ htk => ?_,
        fun hnt => ?_⟩
      swap
      · -- `u` has not ticked
        obtain ⟨o₁', o₂', hp, Ou'⟩ := persu (by rw [MVal.tickedOn_appE] at hnt; exact hnt)
        exact ⟨o₁', o₂', hp, ih k hk perst Ou'⟩
      subst hτ
      obtain ⟨a₁, a₂, P₁, XK, R₁, R₂, Va⟩ := advu e₁ e₂ rfl htk
      have T₁ : Tick k W (.both e₁ e₂) P₁ := TickW.ext_both T XK.toLe XK.wf R₁.extend R₂.extend
      obtain ⟨hT, -⟩ := Vt.delayA_obl hk _ P₁ T₁
      obtain ⟨f₁, f₂, W₃, S₁, S₂, X₃, Vf⟩ := hT.elim
      obtain ⟨b₁, b₂, rfl, rfl, -, -, happ, -⟩ := VRel.arr_def.mp Vf
      obtain ⟨r₁, r₂, W₄, S₁', S₂', X₄, Vr⟩ :=
        (happ k le_rfl _ (World.le.refl _) X₃.wf a₁ a₂ (Va.mono X₃.toLe)).elim
      exact ⟨r₁, r₂, W₄, XK.trans_extW (X₃.trans X₄),
        .appE R₁ (.app S₁ (.value a₁.property) S₁'), .appE R₂ (.app S₂ (.value a₂.property) S₂'), Vr⟩

-----------------------------------
-- `select` of stored tails      --
-----------------------------------

/-- `select u w`, for `u` related once and `w` related values, is related once and
owns what `u` owns. -/
lemma OwnRel.selectL {A B : Typ} : A.Closed → B.Closed →
    ∀ {i W} {o₁ o₂ : Option Loc} {u₁ u₂ w₁ w₂ : MVal},
      OwnRel i A W o₁ o₂ u₁ u₂ → VRel i (Ⓔ B) W w₁ w₂ →
      OwnRel i ((A ⨁ B) ⨁ (A ⨂ B)) W o₁ o₂ (u₁.select w₁) (u₂.select w₂) := by
  intro hA hB
  intro i
  induction i using Nat.strong_induction_on with
  | _ n ih =>
      intro W o₁ o₂ u₁ u₂ w₁ w₂ Ou Vw
      obtain ⟨Tu₁, Tu₂⟩ := Ou.wf
      obtain ⟨Tw₁, Tw₂⟩ := Vw.delayE_wf
      refine OwnRel_def.mpr ⟨.select hA hB Tu₁ Tw₁, .select hA hB Tu₂ Tw₂,
        fun k hk τ P M A₁ A₂ T S => ?_⟩
      obtain ⟨agu, advu, persu⟩ := (OwnRel_def.mp Ou).2.2 k hk τ P M A₁ A₂ T S
      obtain ⟨agw, advw, persw⟩ := Vw.delayE_obl hk τ P T
      refine ⟨by rw [MVal.tickedOn_select, MVal.tickedOn_select, agu, agw],
        fun e₁ e₂ hτ htk => ?_, fun hnt => ?_⟩
      · subst hτ
        simp only [TickEv.ev₁, TickEv.ev₂, MVal.tickedOn_some, MVal.ticked] at agu agw
        rw [MVal.ticked_select] at htk
        cases hu : u₁.val.ticked P.ε₁.now e₁.chan <;> cases hw : w₁.val.ticked P.ε₁.now e₁.chan
        · simp [hu, hw] at htk
        · -- only `w` ticks
          obtain ⟨b₁, b₂, P₁, X, B₁, B₂, Vb⟩ := advw e₁ e₂ rfl hw
          refine ⟨_, _, P₁, X.toK, .select2 (by simpa using hw) (by simp [hu]) B₁,
            .select2 (by simpa [← agw] using hw) (by simp [← agu, hu]) B₂, ?_⟩
          exact VRel.in1 (VRel.in2 Vb)
        · -- only `u` ticks
          obtain ⟨a₁, a₂, P₁, XK, R₁, R₂, Va⟩ := advu e₁ e₂ rfl hu
          refine ⟨_, _, P₁, XK, .select1 (by simpa using hu) (by simp [hw]) R₁,
            .select1 (by simpa [← agu] using hu) (by simp [← agw, hw]) R₂, ?_⟩
          exact VRel.in1 (VRel.in1 Va)
        · -- both tick: `u` advances first, `w` in the world that reaches
          obtain ⟨a₁, a₂, P₁, XK, R₁, R₂, Va⟩ := advu e₁ e₂ rfl hu
          have T₁ : Tick k W (.both e₁ e₂) P₁ :=
            TickW.ext_both T XK.toLe XK.wf R₁.extend R₂.extend
          obtain ⟨-, advw', -⟩ := Vw.delayE_obl hk _ P₁ T₁
          obtain ⟨Tw₁', -⟩ := persw.delayE_wf
          have hw' : w₁.val.ticked P₁.ε₁.now e₁.chan = true := by
            rw [← HasType.ticked_Sub Tw₁' XK.now₁]; exact hw
          obtain ⟨b₁, b₂, P₂, X₂, B₁, B₂, Vb⟩ := advw' e₁ e₂ rfl hw'
          refine ⟨_, _, P₂, XK.trans_extW X₂,
            .select3 (by simpa using hu) (by simpa using hw) R₁ B₁,
            .select3 (by simpa [← agu] using hu) (by simpa [← agw] using hw) R₂ B₂, ?_⟩
          exact VRel.in2 (VRel.pair (Va.mono X₂.toLe) Vb)
      · -- neither ticks
        rw [MVal.tickedOn_select, Bool.or_eq_false_iff] at hnt
        obtain ⟨o₁', o₂', hp, Ou'⟩ := persu hnt.1
        exact ⟨o₁', o₂', hp, ih k hk Ou' persw⟩

/-- `select w u`, for `w` related values and `u` related once, is related once and
owns what `u` owns. -/
lemma OwnRel.selectR {A B : Typ} : A.Closed → B.Closed →
    ∀ {i W} {o₁ o₂ : Option Loc} {w₁ w₂ u₁ u₂ : MVal},
      VRel i (Ⓔ A) W w₁ w₂ → OwnRel i B W o₁ o₂ u₁ u₂ →
      OwnRel i ((A ⨁ B) ⨁ (A ⨂ B)) W o₁ o₂ (w₁.select u₁) (w₂.select u₂) := by
  intro hA hB
  intro i
  induction i using Nat.strong_induction_on with
  | _ n ih =>
      intro W o₁ o₂ w₁ w₂ u₁ u₂ Vw Ou
      obtain ⟨Tu₁, Tu₂⟩ := Ou.wf
      obtain ⟨Tw₁, Tw₂⟩ := Vw.delayE_wf
      refine OwnRel_def.mpr ⟨.select hA hB Tw₁ Tu₁, .select hA hB Tw₂ Tu₂,
        fun k hk τ P M A₁ A₂ T S => ?_⟩
      obtain ⟨agu, advu, persu⟩ := (OwnRel_def.mp Ou).2.2 k hk τ P M A₁ A₂ T S
      obtain ⟨agw, advw, persw⟩ := Vw.delayE_obl hk τ P T
      refine ⟨by rw [MVal.tickedOn_select, MVal.tickedOn_select, agu, agw],
        fun e₁ e₂ hτ htk => ?_, fun hnt => ?_⟩
      · subst hτ
        simp only [TickEv.ev₁, TickEv.ev₂, MVal.tickedOn_some, MVal.ticked] at agu agw
        rw [MVal.ticked_select] at htk
        cases hw : w₁.val.ticked P.ε₁.now e₁.chan <;> cases hu : u₁.val.ticked P.ε₁.now e₁.chan
        · simp [hu, hw] at htk
        · -- only `u` ticks
          obtain ⟨b₁, b₂, P₁, XK, B₁, B₂, Vb⟩ := advu e₁ e₂ rfl hu
          refine ⟨_, _, P₁, XK, .select2 (by simpa using hu) (by simp [hw]) B₁,
            .select2 (by simpa [← agu] using hu) (by simp [← agw, hw]) B₂, ?_⟩
          exact VRel.in1 (VRel.in2 Vb)
        · -- only `w` ticks
          obtain ⟨a₁, a₂, P₁, X, R₁, R₂, Va⟩ := advw e₁ e₂ rfl hw
          refine ⟨_, _, P₁, X.toK, .select1 (by simpa using hw) (by simp [hu]) R₁,
            .select1 (by simpa [← agw] using hw) (by simp [← agu, hu]) R₂, ?_⟩
          exact VRel.in1 (VRel.in1 Va)
        · -- both tick: `w` advances first, `u` in the world that reaches
          obtain ⟨a₁, a₂, P₁, X, R₁, R₂, Va⟩ := advw e₁ e₂ rfl hw
          have T₁ : Tick k W (.both e₁ e₂) P₁ :=
            TickW.ext_both T X.toLe X.wf R₁.extend R₂.extend
          have S₁ := S.ext X.toLe X.fresh R₁.extend R₂.extend
          obtain ⟨-, advu', -⟩ := (OwnRel_def.mp Ou).2.2 k hk _ P₁ M A₁ A₂ T₁ S₁
          have hu' : u₁.val.ticked P₁.ε₁.now e₁.chan = true := by
            rw [← HasType.ticked_Sub (T.typedL Tu₁) X.now₁]; exact hu
          obtain ⟨b₁, b₂, P₂, XK, B₁, B₂, Vb⟩ := advu' e₁ e₂ rfl hu'
          refine ⟨_, _, P₂, World.ExtK.extW_trans X XK,
            .select3 (by simpa using hw) (by simpa using hu) R₁ B₁,
            .select3 (by simpa [← agw] using hw) (by simpa [← agu] using hu) R₂ B₂, ?_⟩
          exact VRel.in2 (VRel.pair (Va.mono XK.toLe) Vb)
      · -- neither ticks
        rw [MVal.tickedOn_select, Bool.or_eq_false_iff] at hnt
        obtain ⟨o₁', o₂', hp, Ou'⟩ := persu hnt.2
        exact ⟨o₁', o₂', hp, ih k hk persw Ou'⟩

-----------------------------------
-- Owned equations               --
-----------------------------------

/-- The semantics of an owned equation at `A`: `LogEq` with `TRelO` at the result. -/
def LogEqO (Δ : ChanCtx) (Γ : Ctx) (i : Nat) (s t : Term) (A : Typ) : Prop :=
  ∀ j, j ≤ i → ∀ W, W.Wf j → W.Over Δ → ∀ γ₁ γ₂, CRel j Γ W γ₁ γ₂ →
    TRelO j A W (s.subs γ₁ 0) (t.subs γ₂ 0)

theorem LogEqO.symm {Δ Γ i s t A} : LogEqO Δ Γ i s t A → LogEqO Δ Γ i t s A := by
  intro h j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨v₁, v₂, W', o₁, o₂, R₁, R₂, X, Ow, O⟩ := h j hj W.swap hW.swap hΔ.swap γ₂ γ₁ C.symm
  refine ⟨v₂, v₁, W'.swap, o₂, o₁, by simpa using R₂, by simpa using R₁, ?_, ?_, O.symm⟩
  · have := X.swap
    simpa using this
  · have := Ow.swap
    simpa using this

/-- **An equation is an owned equation**, owning nothing. -/
theorem LogEqO.of_logEq {Δ Γ i s t A} : LogEq Δ Γ i s t A → LogEqO Δ Γ i s t A := by
  intro h
  intro j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨v₁, v₂, W', R₁, R₂, X, V⟩ := (h j hj W hW hΔ γ₁ γ₂ C).elim
  exact ⟨v₁, v₂, W', [], [], R₁, R₂, X, Owned.nil, V.own⟩

/-- **At an `Ⓔ`-free type an owned equation is an equation.** -/
theorem LogEqO.toLogEq {Δ Γ i s t A} : A.DelayEFree → LogEqO Δ Γ i s t A →
    LogEq Δ Γ i s t A := by
  intro hA h j hj W hW hΔ γ₁ γ₂ C
  exact (h j hj W hW hΔ γ₁ γ₂ C).toTRel hA

/-- At a channel type an owned equation is an equation: the owned relation is `VRel`. -/
theorem LogEqO.toLogEq_chan {Δ Γ i s t A} : LogEqO Δ Γ i s t (.chan A) →
    LogEq Δ Γ i s t (.chan A) := by
  intro h j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨_, _, _, _, _, R₁, R₂, X, _, O⟩ := h j hj W hW hΔ γ₁ γ₂ C
  exact TRel.intro R₁ R₂ X (Own.chan_def.mp O).2.2

/-- Chains of `LogEqO` through well-typed terms, where owned equality is valid. -/
abbrev LogEqO.Plus (Δ : ChanCtx) (Γ : Ctx) (i : Nat) (s t : Term) (A : Typ) : Prop :=
  Chain (LogEqO Δ Γ i · · A) (Γ ⊢[Δ] · ⦂ A) s t

-----------------------------------
-- Congruences                   --
-----------------------------------

/-- `lam`: bodies owned-equal under related arguments, in every future world and
across ticks, give functions owning nothing. -/
theorem LogEqO.lam {Δ Γ i b₁ b₂ A B} : A.Closed → Ctx.Closed Γ → Typed₂ Δ (A :: Γ) b₁ b₂ B →
    LogEqO Δ (A :: Γ) i b₁ b₂ B → LogEqO Δ Γ i (Term.lam b₁) (Term.lam b₂) (A ⟶ B) := by
  intro hA hΓ tb hb
  suffices H : ∀ j, j ≤ i → ∀ W, W.Wf j → W.Over Δ → ∀ γ₁ γ₂, CRel j Γ W γ₁ γ₂ →
      Own (A ⟶ B) j W [] [] (MVal.lam (b₁.subs γ₁ 1)) (MVal.lam (b₂.subs γ₂ 1)) from
    fun j hj W hW hΔ γ₁ γ₂ C => ⟨_, _, W, [], [], .value IsMValue.lam, .value IsMValue.lam,
      World.ExtW.refl hW, Owned.nil, H j hj W hW hΔ γ₁ γ₂ C⟩
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj W hW hΔ γ₁ γ₂ C
  refine Own.arr_trelO.mpr ⟨rfl, rfl, _, _, rfl, rfl, C.subsL hΓ hΔ (.lam hA tb.left),
    C.subsR hΓ hΔ (.lam hA tb.right), fun k hk W' hle hW' u₁ u₂ Vu => ?_, fun k hk τ W' T => ?_⟩
  · rw [Term.sub, Term.subs_subs_closed C.closedL, Term.sub, Term.subs_subs_closed C.closedR]
    exact hb k (hk.trans hj) W' hW' (hΔ.mono hle) _ _
      (.cons (p₁ := u₁.property) (p₂ := u₂.property) Vu ((C.down hk).mono hle))
  · exact ih k hk (by omega) W' T.wf (T.over hΔ) γ₁ γ₂ ((C.down hk).tick T)

/-- `app`: the same argument to owned-equal functions; the result owns what the
application allocated. -/
theorem LogEqO.app {Δ Γ i f₁ f₂ u A B} : Ctx.Closed Γ → LogEqO Δ Γ i f₁ f₂ (A ⟶ B) →
    Γ ⊢[Δ] u ⦂ A → LogEqO Δ Γ i (Term.app f₁ u) (Term.app f₂ u) B := by
  intro hΓ hf Tu
  intro j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨v₁, v₂, W₁, o₁, o₂, R₁, R₂, X₁, -, Of⟩ := hf j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨rfl, rfl, b₁, b₂, rfl, rfl, -, -, happ, -⟩ := Own.arr_trelO.mp Of
  obtain ⟨u₁, u₂, W₂, R₁', R₂', X₂, Vu⟩ :=
    run_refl Tu hΓ X₁.wf (hΔ.mono X₁.toLe) (C.mono X₁.toLe)
  obtain ⟨r₁, r₂, W₃, o₁, o₂, S₁, S₂, X₃, Ow, Or⟩ := happ j le_rfl _ X₂.toLe X₂.wf u₁ u₂ Vu
  exact ⟨r₁, r₂, W₃, o₁, o₂, .app R₁ R₁' S₁, .app R₂ R₂' S₂, X₁.trans (X₂.trans X₃),
    Ow.of_le (X₁.trans X₂).toLe, Or⟩

/-- `pair`, owned-equal in the first component; the second is the same term. -/
theorem LogEqO.pairL {Δ Γ i s₁ s₂ t A B} : Ctx.Closed Γ → LogEqO Δ Γ i s₁ s₂ A →
    Γ ⊢[Δ] t ⦂ B → LogEqO Δ Γ i (Term.pair s₁ t) (Term.pair s₂ t) (A ⨂ B) := by
  intro hΓ hs Tt
  intro j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨a₁, a₂, W₁, o₁, o₂, R₁, R₂, X₁, Ow, Oa⟩ := hs j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨b₁, b₂, W₂, R₁', R₂', X₂, Vb⟩ :=
    run_refl Tt hΓ X₁.wf (hΔ.mono X₁.toLe) (C.mono X₁.toLe)
  exact ⟨_, _, W₂, o₁, o₂, .pair R₁ R₁', .pair R₂ R₂', X₁.trans X₂, Ow.ext X₂,
    .pairL rfl rfl (Oa.mono X₂.toLe) Vb.own⟩

/-- `pair`, owned-equal in the second component; the first is the same term. -/
theorem LogEqO.pairR {Δ Γ i s t₁ t₂ A B} : Ctx.Closed Γ → Γ ⊢[Δ] s ⦂ A →
    LogEqO Δ Γ i t₁ t₂ B → LogEqO Δ Γ i (Term.pair s t₁) (Term.pair s t₂) (A ⨂ B) := by
  intro hΓ Ts ht
  intro j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨a₁, a₂, W₁, R₁, R₂, X₁, Va⟩ := run_refl Ts hΓ hW hΔ C
  obtain ⟨b₁, b₂, W₂, o₁, o₂, R₁', R₂', X₂, Ow, Ob⟩ :=
    ht j hj W₁ X₁.wf (hΔ.mono X₁.toLe) _ _ (C.mono X₁.toLe)
  exact ⟨_, _, W₂, o₁, o₂, .pair R₁ R₁', .pair R₂ R₂', X₁.trans X₂, Ow.of_le X₁.toLe,
    .pairR rfl rfl (Va.mono X₂.toLe).own Ob⟩

theorem LogEqO.in1 {Δ Γ i s₁ s₂ A B} : LogEqO Δ Γ i s₁ s₂ A →
    LogEqO Δ Γ i (Term.in1 s₁) (Term.in1 s₂) (A ⨁ B) := by
  intro hs
  intro j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨a₁, a₂, W₁, o₁, o₂, R₁, R₂, X₁, Ow, Oa⟩ := hs j hj W hW hΔ γ₁ γ₂ C
  exact ⟨_, _, W₁, o₁, o₂, .in1 R₁, .in1 R₂, X₁, Ow, .in1 rfl rfl Oa⟩

theorem LogEqO.in2 {Δ Γ i s₁ s₂ A B} : LogEqO Δ Γ i s₁ s₂ B →
    LogEqO Δ Γ i (Term.in2 s₁) (Term.in2 s₂) (A ⨁ B) := by
  intro hs
  intro j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨b₁, b₂, W₁, o₁, o₂, R₁, R₂, X₁, Ow, Ob⟩ := hs j hj W hW hΔ γ₁ γ₂ C
  exact ⟨_, _, W₁, o₁, o₂, .in2 R₁, .in2 R₂, X₁, Ow, .in2 rfl rfl Ob⟩

theorem LogEqO.cons {Δ Γ i s₁ s₂ A} : (μ A).Closed → LogEqO Δ Γ i s₁ s₂ (A.sub (μ A)) →
    LogEqO Δ Γ i (Term.cons A s₁) (Term.cons A s₂) (μ A) := by
  intro hA hs
  intro j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨a₁, a₂, W₁, o₁, o₂, R₁, R₂, X₁, Ow, Oa⟩ := hs j hj W hW hΔ γ₁ γ₂ C
  exact ⟨_, _, W₁, o₁, o₂, .cons R₁, .cons R₂, X₁, Ow, .cons hA rfl rfl Oa⟩

/-- `pr1`: the result owns the first component's signal, or nothing; the dropped
component's owned signal stays in the heap, referred to by nothing. -/
theorem LogEqO.pr1 {Δ Γ i s₁ s₂ A B} : LogEqO Δ Γ i s₁ s₂ (A ⨂ B) →
    LogEqO Δ Γ i (Term.pr1 s₁) (Term.pr1 s₂) A := by
  intro hs
  intro j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨v₁, v₂, W₁, o₁, o₂, R₁, R₂, X₁, Ow, O⟩ := hs j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨a₁, a₂, b₁, b₂, rfl, rfl, ⟨Oa, -⟩ | ⟨Oa, -⟩⟩ := Own.prod_def.mp O
  · exact ⟨_, _, W₁, o₁, o₂, .pr1 R₁, .pr1 R₂, X₁, Ow, Oa⟩
  · exact ⟨_, _, W₁, [], [], .pr1 R₁, .pr1 R₂, X₁, Owned.nil, Oa⟩

theorem LogEqO.pr2 {Δ Γ i s₁ s₂ A B} : LogEqO Δ Γ i s₁ s₂ (A ⨂ B) →
    LogEqO Δ Γ i (Term.pr2 s₁) (Term.pr2 s₂) B := by
  intro hs
  intro j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨v₁, v₂, W₁, o₁, o₂, R₁, R₂, X₁, Ow, O⟩ := hs j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨a₁, a₂, b₁, b₂, rfl, rfl, ⟨-, Ob⟩ | ⟨-, Ob⟩⟩ := Own.prod_def.mp O
  · exact ⟨_, _, W₁, [], [], .pr2 R₁, .pr2 R₂, X₁, Owned.nil, Ob⟩
  · exact ⟨_, _, W₁, o₁, o₂, .pr2 R₁, .pr2 R₂, X₁, Ow, Ob⟩

/-- `case` of the same scrutinee with owned-equal branches: only one branch runs. -/
theorem LogEqO.case {Δ Γ i u b₁ b₁' b₂ b₂' A₁ A₂ B} : Ctx.Closed Γ → Γ ⊢[Δ] u ⦂ A₁ ⨁ A₂ →
    LogEqO Δ (A₁ :: Γ) i b₁ b₁' B → LogEqO Δ (A₂ :: Γ) i b₂ b₂' B →
    LogEqO Δ Γ i (Term.case u b₁ b₂) (Term.case u b₁' b₂') B := by
  intro hΓ Tu hb₁ hb₂
  intro j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨u₁, u₂, W₁, R₁, R₂, X₁, Vu⟩ := run_refl Tu hΓ hW hΔ C
  have C₁ := C.mono X₁.toLe
  rcases VRel.sum_def.mp Vu with ⟨a₁, a₂, rfl, rfl, Va⟩ | ⟨a₁, a₂, rfl, rfl, Va⟩
  · obtain ⟨r₁, r₂, W₂, o₁, o₂, S₁, S₂, X₂, Ow, Or⟩ := hb₁ j hj _ X₁.wf (hΔ.mono X₁.toLe) _ _
      (.cons (p₁ := a₁.property) (p₂ := a₂.property) Va C₁)
    refine ⟨r₁, r₂, W₂, o₁, o₂, .case1 R₁ ?_, .case1 R₂ ?_, X₁.trans X₂, Ow.of_le X₁.toLe, Or⟩
    · rwa [Term.sub, Term.subs_subs_closed C.closedL]
    · rwa [Term.sub, Term.subs_subs_closed C.closedR]
  · obtain ⟨r₁, r₂, W₂, o₁, o₂, S₁, S₂, X₂, Ow, Or⟩ := hb₂ j hj _ X₁.wf (hΔ.mono X₁.toLe) _ _
      (.cons (p₁ := a₁.property) (p₂ := a₂.property) Va C₁)
    refine ⟨r₁, r₂, W₂, o₁, o₂, .case2 R₁ ?_, .case2 R₂ ?_, X₁.trans X₂, Ow.of_le X₁.toLe, Or⟩
    · rwa [Term.sub, Term.subs_subs_closed C.closedL]
    · rwa [Term.sub, Term.subs_subs_closed C.closedR]

/-- `delay`: bodies owned-equal in every tick world below the index give delayed
computations owning nothing. The only congruence that raises the index. -/
theorem LogEqO.delay {Δ Γ i s₁ s₂ A} : Ctx.Closed Γ → Typed₂ Δ Γ s₁ s₂ A →
    LogEqO Δ Γ i s₁ s₂ A → LogEqO Δ Γ (i + 1) (Term.delay s₁) (Term.delay s₂) (Ⓐ A) := by
  intro hΓ ts hs
  suffices H : ∀ j, j ≤ i + 1 → ∀ W, W.Wf j → W.Over Δ → ∀ γ₁ γ₂, CRel j Γ W γ₁ γ₂ →
      Own (Ⓐ A) j W [] [] (MVal.delay (s₁.subs γ₁ 0)) (MVal.delay (s₂.subs γ₂ 0)) from
    fun j hj W hW hΔ γ₁ γ₂ C => ⟨_, _, W, [], [], .value IsMValue.delay,
      .value IsMValue.delay, World.ExtW.refl hW, Owned.nil, H j hj W hW hΔ γ₁ γ₂ C⟩
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj W hW hΔ γ₁ γ₂ C
  refine .delay rfl rfl (C.subsL hΓ hΔ ts.left) (C.subsR hΓ hΔ ts.right)
    (fun k hk τ W' T => ?_) (fun k hk τ W' T => ?_)
  · exact hs k (by omega) W' T.wf (T.over hΔ) γ₁ γ₂ ((C.down hk).tick T)
  · exact ih k hk (by omega) W' T.wf (T.over hΔ) γ₁ γ₂ ((C.down hk).tick T)

/-- `delay s ⊛ delay t`, i.e. `delay (s t)`, of an owned delayed function and a related
delayed argument: at every tick the application is owned, as under `app`. -/
lemma Own.appA {A B} : ∀ {i W} {s₁ s₂ t₁ t₂ : Term},
    Own (Ⓐ (A ⟶ B)) i W [] [] (MVal.delay s₁) (MVal.delay s₂) →
    VRel i (Ⓐ A) W (MVal.delay t₁) (MVal.delay t₂) →
    Own (Ⓐ B) i W [] [] (MVal.delay (s₁.app t₁)) (MVal.delay (s₂.app t₂)) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
      intro W s₁ s₂ t₁ t₂ Os Vt
      obtain ⟨-, -, _, _, e₁, e₂, Ts₁, Ts₂, hres, htick⟩ := Own.delayA_def.mp Os
      cases e₁; cases e₂
      obtain ⟨Tt₁, Tt₂⟩ := Vt.delayA_typed
      refine .delay rfl rfl (.app Ts₁ Tt₁) (.app Ts₂ Tt₂) (fun j hj τ W' T => ?_)
        (fun j hj τ W' T => ih j hj (htick j hj τ W' T) (Vt.delayA_obl hj τ W' T).2)
      obtain ⟨f₁, f₂, W₁, o₁, o₂, R₁, R₂, X₁, -, Of⟩ := hres j hj τ W' T
      obtain ⟨rfl, rfl, b₁, b₂, rfl, rfl, -, -, happ, -⟩ := Own.arr_trelO.mp Of
      have T₁ : Tick j W τ W₁ := T.ext X₁ R₁.extend R₂.extend
      obtain ⟨ht, -⟩ := Vt.delayA_obl hj τ _ T₁
      obtain ⟨u₁, u₂, W₂, R₁', R₂', X₂, Vu⟩ := ht.elim
      obtain ⟨r₁, r₂, W₃, o₁, o₂, S₁, S₂, X₃, Ow, Or⟩ := happ j le_rfl _ X₂.toLe X₂.wf u₁ u₂ Vu
      exact ⟨r₁, r₂, W₃, o₁, o₂, .app R₁ R₁' S₁, .app R₂ R₂' S₂, X₁.trans (X₂.trans X₃),
        Ow.of_le (X₁.trans X₂).toLe, Or⟩

/-- `⊛`: the same delayed argument to owned-equal delayed functions. -/
theorem LogEqO.appA {Δ Γ i s₁ s₂ u A B} : Ctx.Closed Γ → LogEqO Δ Γ i s₁ s₂ (Ⓐ (A ⟶ B)) →
    Γ ⊢[Δ] u ⦂ Ⓐ A → LogEqO Δ Γ i (Term.appA s₁ u) (Term.appA s₂ u) (Ⓐ B) := by
  intro hΓ hs Tu
  intro j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨f₁, f₂, W₁, o₁, o₂, R₁, R₂, X₁, -, Of⟩ := hs j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨rfl, rfl, _, _, rfl, rfl, -⟩ := Own.delayA_def.mp Of
  obtain ⟨u₁, u₂, W₂, R₁', R₂', X₂, Vu⟩ :=
    run_refl Tu hΓ X₁.wf (hΔ.mono X₁.toLe) (C.mono X₁.toLe)
  obtain ⟨_, _, rfl, rfl, -⟩ := Vu.delayA_wf
  exact ⟨_, _, W₂, [], [], .appA R₁ R₁', .appA R₂ R₂', X₁.trans X₂, Owned.nil,
    Own.appA (Of.mono X₂.toLe) Vu⟩

-----------------------------------
-- The rules at `Ⓔ`              --
-----------------------------------

/-- **`tail (s :: t) ≗ t`**, owning the signal the left allocates. -/
theorem LogEqO.tail_sig {Δ Γ i A s t} : Ctx.Closed Γ → Γ ⊢[Δ] s ⦂ A → Γ ⊢[Δ] t ⦂ Ⓔ (.sig A) →
    LogEqO Δ Γ i (tail (Term.sig A s t)) t (Ⓔ (.sig A)) := by
  intro hΓ Ts Tt
  intro j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨a₁, _, Wa, R₁, -, -, -⟩ := run_refl Ts hΓ hW hΔ C
  have Ts₁ := C.subsL hΓ hΔ Ts
  have X₁ := World.Ext.onlyL hW Ts₁ R₁
  obtain ⟨d₁, d₂, W₂, R₁', R₂', X₂, Vd⟩ :=
    run_refl Tt hΓ X₁.wf (hΔ.mono X₁.toLe) (C.mono X₁.toLe)
  have Ta₁ : ⊢{W₂.ε₁} a₁.val ⦂ A :=
    hasTypeL_mono (W := W.onlyL Wa.ε₁) X₂.toLe (Eval.preserve ⟨Ts₁, hW.nowL⟩ R₁).term
  have Rs : (Term.sig A a₁.val d₁.val, W₂.ε₁) ⇓ (MVal.loc W₂.σ₁.alloc,
      W₂.σ₁.insert W₂.σ₁.alloc ⟨A, a₁, false, d₁⟩ W₂.σ₁.alloc_fresh ⧸ W₂.Δ₁) :=
    .sig (.value a₁.property) (.value d₁.property)
  have X₃ := World.Ext.onlyL X₂.wf (.sig Ta₁ Vd.delayE_wf.1) Rs
  have fr : W₂.σ₁.alloc ∉ W₂.ε₁.now := Store.alloc_not_mem_now _
  have lk : (W₂.onlyL (W₂.σ₁.insert W₂.σ₁.alloc ⟨A, a₁, false, d₁⟩ W₂.σ₁.alloc_fresh ⧸
      W₂.Δ₁)).ε₁.now.lookup W₂.σ₁.alloc = some ⟨A, a₁, false, d₁⟩ :=
    Store.lookup_insert _ _ _ (Store.alloc_fresh _)
  refine ⟨MVal.tail W₂.σ₁.alloc, d₂,
    W₂.onlyL (W₂.σ₁.insert W₂.σ₁.alloc ⟨A, a₁, false, d₁⟩ W₂.σ₁.alloc_fresh ⧸ W₂.Δ₁),
    [W₂.σ₁.alloc], [], .tail (.sig R₁ R₁'), R₂', X₁.trans (X₂.trans X₃), ?_, ?_⟩
  · exact Owned.ofOption (o₁ := some W₂.σ₁.alloc) (o₂ := none) (by simpa using mem_now_of_lookup lk)
      (by simp) (by simpa using fun m => fr (AList.le.mem (X₁.trans X₂).now₁ m)) (by simp)
      (by simpa using fun κ hκ hx => fr (X₂.wf.mem_locs₁ κ hκ _ hx)) (by simp)
  · refine .delayE (OwnRel.tail_own X₂.wf X₃.toLe ?_ Vd lk)
    simp only [World.onlyL_ε₁, Env.now, Store.insert_now_below]; rfl

/-- The same delayed function applied to owned-equal arguments. -/
theorem LogEqO.appE {Δ Γ i A B d t₁ t₂} : Ctx.Closed Γ → Γ ⊢[Δ] d ⦂ Ⓐ (A ⟶ B) →
    LogEqO Δ Γ i t₁ t₂ (Ⓔ A) → LogEqO Δ Γ i (appE d t₁) (appE d t₂) (Ⓔ B) := by
  intro hΓ Td ht
  intro j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨f₁, f₂, W₁, R₁, R₂, X₁, Vf⟩ := run_refl Td hΓ hW hΔ C
  obtain ⟨u₁, u₂, W₂, o₁, o₂, R₁', R₂', X₂, Ow, Ou⟩ :=
    ht j hj W₁ X₁.wf (hΔ.mono X₁.toLe) _ _ (C.mono X₁.toLe)
  obtain ⟨_, _, rfl, rfl, -⟩ := Vf.delayA_wf
  obtain ⟨o₁, o₂, rfl, rfl, Ou'⟩ := Own.delayE_def.mp Ou
  exact ⟨_, _, W₂, _, _, .appE R₁ R₁', .appE R₂ R₂', X₁.trans X₂, Ow.of_le X₁.toLe,
    .delayE (OwnRel.appE (Vf.mono X₂.toLe) Ou')⟩

/-- `select` with owned-equal first arguments and the same second. -/
theorem LogEqO.selectL {Δ Γ i A B t₁ t₂ u} : A.Closed → B.Closed → Ctx.Closed Γ →
    LogEqO Δ Γ i t₁ t₂ (Ⓔ A) → Γ ⊢[Δ] u ⦂ Ⓔ B →
    LogEqO Δ Γ i (select t₁ u) (select t₂ u) (Ⓔ ((A ⨁ B) ⨁ (A ⨂ B))) := by
  intro hA hB hΓ ht Tu
  intro j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨v₁, v₂, W₁, o₁, o₂, R₁, R₂, X₁, Ow, Ot⟩ := ht j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨w₁, w₂, W₂, R₁', R₂', X₂, Vu⟩ :=
    run_refl Tu hΓ X₁.wf (hΔ.mono X₁.toLe) (C.mono X₁.toLe)
  obtain ⟨o₁, o₂, rfl, rfl, Ot'⟩ := Own.delayE_def.mp (Ot.mono X₂.toLe)
  exact ⟨_, _, W₂, _, _, .select R₁ R₁', .select R₂ R₂', X₁.trans X₂, Ow.ext X₂,
    .delayE (OwnRel.selectL hA hB Ot' Vu)⟩

/-- `select` with the same first argument and owned-equal second ones. -/
theorem LogEqO.selectR {Δ Γ i A B u t₁ t₂} : A.Closed → B.Closed → Ctx.Closed Γ →
    Γ ⊢[Δ] u ⦂ Ⓔ A → LogEqO Δ Γ i t₁ t₂ (Ⓔ B) →
    LogEqO Δ Γ i (select u t₁) (select u t₂) (Ⓔ ((A ⨁ B) ⨁ (A ⨂ B))) := by
  intro hA hB hΓ Tu ht
  intro j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨w₁, w₂, W₁, R₁, R₂, X₁, Vu⟩ := run_refl Tu hΓ hW hΔ C
  obtain ⟨v₁, v₂, W₂, o₁, o₂, R₁', R₂', X₂, Ow, Ot⟩ :=
    ht j hj W₁ X₁.wf (hΔ.mono X₁.toLe) _ _ (C.mono X₁.toLe)
  obtain ⟨o₁, o₂, rfl, rfl, Ot'⟩ := Own.delayE_def.mp Ot
  exact ⟨_, _, W₂, _, _, .select R₁ R₁', .select R₂ R₂', X₁.trans X₂, Ow.of_le X₁.toLe,
    .delayE (OwnRel.selectR hA hB (Vu.mono X₂.toLe) Ot')⟩

/-- `c ▹ t` evaluates `c`, then `t`, to `delay c' ⧁ t'`. -/
lemma _root_.Eval.fmapE_app {c t ε ε' ε''} {c' t' : MVal} : c'.val.Closed →
    (c, ε) ⇓ (c', ε') → (t, ε') ⇓ (t', ε'') →
    (app (app fmapE c) t, ε) ⇓ ((MVal.delay c'.val).appE t', ε'') := by
  intro hc Rc Rt
  refine .app (.app (.value IsMValue.lam) Rc (.value IsMValue.lam)) Rt ?_
  show (Term.appE (Term.delay (c'.val.subs [t'.val] 0)) ((Term.var 0).subs [t'.val] 0), ε'') ⇓ _
  rw [Term.Closed.subs hc]
  exact .value (IsMValue.appE IsMValue.delay t'.property)

/-- `c ▹ t` with the same function and owned-equal `Ⓔ`-values. -/
theorem LogEqO.fmapE {Δ Γ i A B c t₁ t₂} : A.Closed → B.Closed → Ctx.Closed Γ →
    Γ ⊢[Δ] c ⦂ A ⟶ B → LogEqO Δ Γ i t₁ t₂ (Ⓔ A) →
    LogEqO Δ Γ i (Term.app (Term.app fmapE c) t₁) (Term.app (Term.app fmapE c) t₂) (Ⓔ B) := by
  intro hA hB hΓ Tc ht
  intro j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨c₁, c₂, W₁, R₁, R₂, X₁, Vc⟩ := run_refl Tc hΓ hW hΔ C
  obtain ⟨u₁, u₂, W₂, o₁, o₂, R₁', R₂', X₂, Ow, Ou⟩ :=
    ht j hj W₁ X₁.wf (hΔ.mono X₁.toLe) _ _ (C.mono X₁.toLe)
  obtain ⟨p₁, p₂, Vd⟩ := delay_rel (Γ := (A ⟶ B) :: Γ) (t := x₀) (.delay (.var rfl))
    (hΓ.cons (.arr hA hB)) X₁.wf (hΔ.mono X₁.toLe)
    (.cons (p₁ := c₁.property) (p₂ := c₂.property) Vc (C.mono X₁.toLe))
  have e₁ : (⟨(Term.delay x₀).subs (c₁.val :: γ₁) 0, p₁⟩ : MVal) = MVal.delay c₁.val :=
    Subtype.ext (by simp [MVal.delay])
  have e₂ : (⟨(Term.delay x₀).subs (c₂.val :: γ₂) 0, p₂⟩ : MVal) = MVal.delay c₂.val :=
    Subtype.ext (by simp [MVal.delay])
  rw [e₁, e₂] at Vd
  have hf : Term.Closed Term.fmapE := Term.fmapE_closed
  obtain ⟨o₁, o₂, rfl, rfl, Ou'⟩ := Own.delayE_def.mp Ou
  refine ⟨_, _, W₂, _, _, ?_, ?_, X₁.trans X₂, Ow.of_le X₁.toLe,
    .delayE (OwnRel.appE (Vd.mono X₂.toLe) Ou')⟩
  · simp only [Term.subs, Term.Closed.subs hf]
    exact Eval.fmapE_app Vc.closedL R₁ R₁'
  · simp only [Term.subs, Term.Closed.subs hf]
    exact Eval.fmapE_app Vc.closedR R₂ R₂'

/-- **`sig` with related heads and owned-equal tails**: the new signals form a new
island, which owns what the tails own. -/
theorem LogEq.sig_own {Δ Γ i s₁ s₂ t₁ t₂ A} : Ctx.Closed Γ → Typed₂ Δ Γ s₁ s₂ A →
    Typed₂ Δ Γ t₁ t₂ (Ⓔ (.sig A)) → LogEq Δ Γ i s₁ s₂ A → LogEqO Δ Γ i t₁ t₂ (Ⓔ (.sig A)) →
    LogEq Δ Γ i (Term.sig A s₁ t₁) (Term.sig A s₂ t₂) (.sig A) := by
  intro hΓ ts tt hs ht
  intro j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨u₁, u₂, W₁, R₁, R₂, X₁, Vu⟩ := LogEqR.run hs hj hW hΔ C
  obtain ⟨w₁, w₂, W₂, os₁, os₂, R₁', R₂', X₂, Ow, Od⟩ :=
    ht j hj W₁ X₁.wf (hΔ.mono X₁.toLe) _ _ (C.mono X₁.toLe)
  obtain ⟨o₁, o₂, rfl, rfl, Od'⟩ := Own.delayE_def.mp Od
  have E₁ : ((Term.sig A s₁ t₁).subs γ₁ 0, W.ε₁) ⇓ (MVal.loc W₂.σ₁.alloc,
      (W₂.allocO A u₁ u₂ w₁ w₂ o₁ o₂).ε₁) := .sig R₁ R₁'
  have E₂ : ((Term.sig A s₂ t₂).subs γ₂ 0, W.ε₂) ⇓ (MVal.loc W₂.σ₂.alloc,
      (W₂.allocO A u₁ u₂ w₁ w₂ o₁ o₂).ε₂) := .sig R₂ R₂'
  obtain ⟨hwf, V⟩ := Rel.sig_allocO (RB := VRelE A []) (VRelE.mono SemEnv.All.nil) X₂.wf
    (Vu.mono X₂.toLe) Od' (fun r hr => ⟨Ow.mem₁ r (Option.mem_toList.mpr hr), Ow.free₁ r (Option.mem_toList.mpr hr)⟩)
    (fun r hr => ⟨Ow.mem₂ r (Option.mem_toList.mpr hr), Ow.free₂ r (Option.mem_toList.mpr hr)⟩)
    (IsEnv.eval hW.env₁ (C.subsL hΓ hΔ (.sig ts.left tt.left)) E₁)
    (IsEnv.eval hW.env₂ (C.subsR hΓ hΔ (.sig ts.right tt.right)) E₂)
  have X := X₁.trans X₂
  refine TRel.intro E₁ E₂ ⟨X.toLe.trans World.le_allocO,
    ⟨fun κ₁ κ₂ hb => X.fresh.chan hb, fun ι hι => ?_⟩, hwf⟩
    (by rw [VRel, VRelE.nil_sig]; exact V)
  rcases List.mem_cons.mp hι with rfl | h
  · refine .inr ⟨fun x hx m => ?_, fun x hx m => ?_⟩
    · rcases IslandOf.mem_locs₁.mp hx with rfl | ho
      · exact Store.alloc_not_mem_now _ (AList.le.mem X.now₁ m)
      · exact Ow.new₁ x (Option.mem_toList.mpr ho) (AList.le.mem X₁.now₁ m)
    · rcases IslandOf.mem_locs₂.mp hx with rfl | ho
      · exact Store.alloc_not_mem_now _ (AList.le.mem X.now₂ m)
      · exact Ow.new₂ x (Option.mem_toList.mpr ho) (AList.le.mem X₁.now₂ m)
  · exact X.fresh.isl ι h

-----------------------------------
-- `::` with owned heads         --
-----------------------------------

/-- **`sig` with owned-equal heads and the same tail**: the new signals are the holders
of a new island, and the pair owns what the heads own. -/
theorem LogEqO.sig_head {Δ Γ i s₁ s₂ t A} : Ctx.Closed Γ → Typed₂ Δ Γ s₁ s₂ A →
    Γ ⊢[Δ] t ⦂ Ⓔ (.sig A) → LogEqO Δ Γ i s₁ s₂ A →
    LogEqO Δ Γ i (Term.sig A s₁ t) (Term.sig A s₂ t) (.sig A) := by
  intro hΓ ts tt hs
  intro j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨u₁, u₂, W₁, os₁, os₂, R₁, R₂, X₁, Ow, Ou⟩ := hs j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨w₁, w₂, W₂, R₁', R₂', X₂, Vd⟩ :=
    run_refl tt hΓ X₁.wf (hΔ.mono X₁.toLe) (C.mono X₁.toLe)
  have E₁ : ((Term.sig A s₁ t).subs γ₁ 0, W.ε₁) ⇓ (MVal.loc W₂.σ₁.alloc,
      (W₂.alloc A u₁ u₂ w₁ w₂).ε₁) := .sig R₁ R₁'
  have E₂ : ((Term.sig A s₂ t).subs γ₂ 0, W.ε₂) ⇓ (MVal.loc W₂.σ₂.alloc,
      (W₂.alloc A u₁ u₂ w₁ w₂).ε₂) := .sig R₂ R₂'
  have T₁ := IsEnv.eval hW.env₁ (C.subsL hΓ hΔ (.sig ts.left tt)) E₁
  have T₂ := IsEnv.eval hW.env₂ (C.subsR hΓ hΔ (.sig ts.right tt)) E₂
  obtain ⟨-, hι, lk₁, lk₂⟩ := World.allocO_wf X₂.wf Vd.once (fun _ h => by simp at h)
    (fun _ h => by simp at h) T₁ T₂
  have X₃ := World.Ext.alloc X₂.wf Vd.once T₁ T₂
  exact ⟨_, _, _, os₁, os₂, E₁, E₂, X₁.trans (X₂.trans X₃), (Ow.ext X₂).ext X₃,
    .sig hι rfl rfl rfl lk₁ lk₂ rfl rfl (Ou.mono (X₂.trans X₃).toLe)⟩

/-- `head` of owned-equal signals: the heads, with what they own. -/
theorem LogEqO.head {Δ Γ i s t A} : LogEqO Δ Γ i s t (.sig A) →
    LogEqO Δ Γ i (Term.head s) (Term.head t) A := by
  intro h j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨v₁, v₂, W₁, os₁, os₂, R₁, R₂, X₁, Ow, O⟩ := h j hj W hW hΔ γ₁ γ₂ C
  rcases Own.sig_def.mp O with ⟨rfl, rfl, V⟩ | ⟨ι, s₁, s₂, -, -, rfl, rfl, lk₁, lk₂, -, -, Oh⟩
  · obtain ⟨l₁, l₂, s₁, s₂, rfl, rfl, hl₁, hl₂, -, -, Vhd, -⟩ := VRel.sig_def.mp V
    exact ⟨_, _, W₁, [], [], .head R₁ hl₁, .head R₂ hl₂, X₁, Owned.nil, .vrel Vhd⟩
  · exact ⟨_, _, W₁, os₁, os₂, .head R₁ lk₁, .head R₂ lk₂, X₁, Ow, Oh⟩

/-- `tail` of owned-equal signals: related tails, owning nothing. -/
theorem LogEqO.tail {Δ Γ i s t A} : LogEqO Δ Γ i s t (.sig A) →
    LogEqO Δ Γ i (Term.tail s) (Term.tail t) (Ⓔ (.sig A)) := by
  intro h j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨v₁, v₂, W₁, os₁, os₂, R₁, R₂, X₁, -, O⟩ := h j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨l₁, l₂, rfl, rfl, V⟩ : ∃ l₁ l₂, v₁ = .loc l₁ ∧ v₂ = .loc l₂ ∧
      VRel j (Ⓔ (.sig A)) W₁ (MVal.tail l₁) (MVal.tail l₂) := by
    rcases Own.sig_def.mp O with ⟨-, -, V⟩ | ⟨ι, s₁, s₂, hι, rfl, rfl, rfl, lk₁, lk₂, ty₁, ty₂, -⟩
    · obtain ⟨l₁, l₂, -, -, rfl, rfl, -⟩ := VRel.sig_def.mp V
      exact ⟨_, _, rfl, rfl, VRel.tail_loc V⟩
    · exact ⟨_, _, rfl, rfl, VRel.tail_of_linked lk₁ lk₂ ty₁ ty₂
        (World.Linked.of_island hι (mem_now_of_lookup lk₁) (mem_now_of_lookup lk₂))⟩
  exact ⟨_, _, W₁, [], [], .tail R₁, .tail R₂, X₁, Owned.nil, .vrel V⟩

/-- `watch` of owned-equal signals: related computations, owning nothing. -/
theorem LogEqO.watch {Δ Γ i s t A} : LogEqO Δ Γ i s t (.sig (A ⨁ 𝟭)) →
    LogEqO Δ Γ i (Term.watch s) (Term.watch t) (Ⓔ A) := by
  intro h j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨v₁, v₂, W₁, os₁, os₂, R₁, R₂, X₁, -, O⟩ := h j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨l₁, l₂, rfl, rfl, V⟩ : ∃ l₁ l₂, v₁ = .loc l₁ ∧ v₂ = .loc l₂ ∧
      VRel j (Ⓔ A) W₁ (MVal.watch l₁) (MVal.watch l₂) := by
    rcases Own.sig_def.mp O with ⟨-, -, V⟩ | ⟨ι, s₁, s₂, hι, hB, rfl, rfl, lk₁, lk₂, ty₁, ty₂, -⟩
    · obtain ⟨l₁, l₂, -, -, rfl, rfl, -⟩ := VRel.sig_def.mp V
      exact ⟨_, _, rfl, rfl, VRel.watch_loc V⟩
    · have L := World.Linked.of_island hι (mem_now_of_lookup lk₁) (mem_now_of_lookup lk₂)
      rw [hB] at L
      exact ⟨_, _, rfl, rfl, VRel.watch_of_linked lk₁ lk₂ ty₁ ty₂ L⟩
  exact ⟨_, _, W₁, [], [], .watch R₁, .watch R₂, X₁, Owned.nil, .vrel V⟩

end Equality
