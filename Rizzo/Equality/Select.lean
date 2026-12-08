import Rizzo.Equality.Laws

/-!
The rules about `select` on its own: `select` of an `Ⓔ`-value with itself under a
continuation reading the first component, and `select` with its arguments exchanged.
Each side runs in its own order; runs are related in worlds where one machine has
moved on and the other not yet, and determinism identifies the runs.
-/

open Typ Term

------------------------
-- `swap`, applied    --
------------------------

/-- `swap` on `left a`; `right` and `both` below. -/
lemma Eval.swap_left {a : MVal} {ε} :
    (Term.app Term.swap (Term.in1 (Term.in1 a.val)), ε) ⇓ (MVal.in1 (MVal.in2 a), ε) := by
  eval_elim

lemma Eval.swap_right {b : MVal} {ε} :
    (Term.app Term.swap (Term.in1 (Term.in2 b.val)), ε) ⇓ (MVal.in1 (MVal.in1 b), ε) := by
  eval_elim

lemma Eval.swap_both {a b : MVal} {ε} :
    (Term.app Term.swap (Term.in2 (Term.pair b.val a.val)), ε) ⇓
      (MVal.in2 (MVal.pair a b), ε) := by
  eval_elim

---------------------------------------------
-- The continuation that reads `both`'s    --
-- first component                         --
---------------------------------------------

/-- `selFst` of closed functions, with the weakenings gone. -/
lemma Term.selFst_closed {f g : Term} : f.Closed → g.Closed →
    Term.selFst f g = Term.lam (Term.case x₀ (Term.app f x₀) (Term.app g (Term.pr1 x₀))) := by
  intro hf hg
  simp [Term.selFst, hf.shift, hg.shift]

/-- Closing `selFst f g` closes `f` and `g`. -/
lemma Term.selFst_subs {f g : Term} {γ : List Term} : (∀ v ∈ γ, v.Closed) →
    (Term.selFst f g).subs γ 0 = Term.selFst (f.subs γ 0) (g.subs γ 0) := by
  intro hγ
  simp [Term.selFst, Term.subs_shift_le hγ (Nat.zero_le _)]

/-- `selFst f g` on `both a b`: `g a`. -/
lemma Eval.selFst_both {f g : Term} {a b c : MVal} {ε ε'} : f.Closed → g.Closed →
    (Term.app g a.val, ε) ⇓ (c, ε') →
    (Term.app (Term.selFst f g) (Term.in2 (Term.pair a.val b.val)), ε) ⇓ (c, ε') := by
  intro hf hg R
  have := a.property
  have := b.property
  rw [Term.selFst_closed hf hg]
  refine Eval.app_lam_val (by is_value) ?_
  simp only [Term.sub, Term.subs, hf.subs, hg.subs]
  refine Eval.case_in2_val (by is_value) ?_
  simp only [Term.sub, Term.subs, hg.subs]
  obtain ⟨g', ε₁, Rg₁, Rg₂⟩ := Eval.app_val_inv R
  exact .app Rg₁ (Eval.pr1_val a.property b.property) Rg₂

namespace Equality

---------------------------------------------
-- `select d d` under a continuation that  --
-- reads the first component               --
---------------------------------------------

/-- `delay (selFst f₁ g₁) ⧁ select d₁ d₁` against `delay g₂ ⧁ d₂`. The left advances
`d₁` twice: the first advance is paired with the right's, the second is the left's
own, its allocation paired with nothing. -/
lemma VRel.select_diag_fst {A C : Typ} : A.Closed →
    ∀ {j W} {f₁ g₁ g₂ : Term} {d₁ d₂ : MVal},
      (⊢[W.Δ₁, W.ε₁.now.type] f₁ ⦂ (A ⨁ A) ⟶ C) →
      VRel j (Ⓐ (A ⟶ C)) W (MVal.delay g₁) (MVal.delay g₂) →
      VRel j (Ⓔ A) W d₁ d₂ →
      VRel j (Ⓔ C) W ((MVal.delay (Term.selFst f₁ g₁)).appE (d₁.select d₁))
        ((MVal.delay g₂).appE d₂) := by
  intro hA
  intro j
  induction j using Nat.strong_induction_on with
  | _ n ih =>
      intro W f₁ g₁ g₂ d₁ d₂ Tf₁ Vg Vd
      obtain ⟨Tg₁, Tg₂⟩ := Vg.delayA_typed
      obtain ⟨Td₁, Td₂⟩ := Vd.delayE_wf
      refine VRel.delayE_def.mpr ⟨.appE (.delay (HasType.selFst hA Tf₁ Tg₁)) (.select hA hA Td₁ Td₁),
        .appE (.delay Tg₂) Td₂, fun j hj τ W' T => ?_⟩
      obtain ⟨ag, -, pers⟩ := Vd.delayE_obl hj τ W' T
      refine ⟨by rw [MVal.tickedOn_appE, MVal.tickedOn_select, MVal.tickedOn_appE, ag, Bool.or_self],
        fun e₁ e₂ hτ htk => ?_, ih j hj (T.typedL Tf₁) (Vg.delayA_obl hj τ W' T).2 pers⟩
      subst hτ
      have tk₁ : ((MVal.delay (Term.selFst f₁ g₁)).appE (d₁.select d₁)).ticked W'.ε₁.now e₁.chan =
          d₁.ticked W'.ε₁.now e₁.chan := by
        simp
      rw [tk₁] at htk
      obtain ⟨Td₁', -⟩ := pers.delayE_wf
      obtain ⟨w₁, w₂, W₁, A₁, A₂, Vw, T₁, X₁⟩ := Vd.delayE_adv hj T htk
      -- the second advance: the relation supplies it where only the left has advanced
      have XP : World.Ext j W' (W'.onlyL W₁.ε₁) :=
        World.Ext.advL T.wf (T.wf₁ rfl) Td₁' A₁
      have TP : Tick j W (.both e₁ e₂) (W'.onlyL W₁.ε₁) := T.ext XP A₁.extend .done
      obtain ⟨-, advP, persP⟩ := Vd.delayE_obl hj _ _ TP
      obtain ⟨Td₁'', -⟩ := persP.delayE_wf
      have htk₂ : d₁.ticked (W'.onlyL W₁.ε₁).ε₁.now e₁.chan = true :=
        (HasType.ticked_Sub Td₁' XP.now₁).symm.trans htk
      obtain ⟨w₁', -, Wz, -, A₁', -, -⟩ := advP e₁ e₂ rfl htk₂
      have XL : World.Ext j W₁ (W₁.onlyL Wz.ε₁) :=
        World.Ext.advL X₁.wf (T₁.wf₁ rfl) Td₁'' A₁'
      have T₂ : Tick j W (.both e₁ e₂) (W₁.onlyL Wz.ε₁) := T₁.ext XL A₁'.extend .done
      obtain ⟨hg, Vg'⟩ := Vg.delayA_obl hj _ _ T₂
      obtain ⟨c₁, c₂, W₄, RG₁, RG₂, X₄, Vc⟩ := VRel.app_delayed hg (Vw.mono XL.toLe)
      have hf₁ : f₁.Closed := Tf₁.closedAt
      have hg₁ : g₁.Closed := Tg₁.closedAt
      exact ⟨c₁, c₂, W₄, X₁.trans (XL.trans X₄),
        .appE (.select3 htk htk A₁ A₁') (Eval.selFst_both hf₁ hg₁ RG₁), .appE A₂ RG₂, Vc⟩

/-- **`(λ y . case y of in1 e . f e | in2 p . g (pr1 p)) ▹ select d d = g ▹ d`**, for
a variable `d`. -/
theorem LogEq.select_diag_fst {Δ Γ i A C f g x} : A.Closed → Ctx.Closed Γ → Γ ⊢[Δ] f ⦂ (A ⨁ A) ⟶ C →
    Γ ⊢[Δ] g ⦂ A ⟶ C → Γ ⊢[Δ] Term.var x ⦂ Ⓔ A →
    LogEq Δ Γ i (Term.appE (Term.delay (Term.selFst f g)) (Term.select (Term.var x) (Term.var x)))
      (Term.appE (Term.delay g) (Term.var x)) (Ⓔ C) := by
  intro hA hΓ Tf Tg Td
  intro j hj W hW hΔ γ₁ γ₂ Cr
  obtain ⟨_, _, Vg⟩ := delay_rel (.delay Tg) hΓ hW hΔ Cr
  obtain ⟨p₁, p₂, Vd⟩ := var_rel Td hΓ hW hΔ Cr
  generalize Term.var x = d at Td p₁ p₂ Vd ⊢
  simp only [Term.subs, Term.selFst_subs Cr.closedL]
  exact TRel.intro (W' := W)
    (.appE (.value IsMValue.delay) (.select (.value p₁) (.value p₁)))
    (.appE (.value IsMValue.delay) (.value p₂)) (World.ExtW.refl hW)
    (VRel.select_diag_fst hA (Cr.subsL hΓ hΔ Tf) Vg Vd)

-----------------------------------
-- `select` is commutative       --
-----------------------------------

/-- `select a₁ b₁` against `delay swap ⧁ select b₂ a₂`. When both tick, the `a` runs
are related where only the right has advanced `b₂`, the `b` runs where only the left
has advanced `a₁`; by determinism the right's `b₂` advance is the one it makes. -/
lemma VRel.select_comm {A B : Typ} : A.Closed → B.Closed →
    ∀ {j W} {a₁ a₂ b₁ b₂ : MVal}, VRel j (Ⓔ A) W a₁ a₂ → VRel j (Ⓔ B) W b₁ b₂ →
      VRel j (Ⓔ ((A ⨁ B) ⨁ (A ⨂ B))) W (a₁.select b₁)
        ((MVal.delay Term.swap).appE (b₂.select a₂)) := by
  intro hA hB
  intro j
  induction j using Nat.strong_induction_on with
  | _ n ih =>
      intro W a₁ a₂ b₁ b₂ Va Vb
      obtain ⟨Ta₁, Ta₂⟩ := Va.delayE_wf
      obtain ⟨Tb₁, Tb₂⟩ := Vb.delayE_wf
      refine VRel.delayE_def.mpr ⟨.select hA hB Ta₁ Tb₁,
        .appE (.delay (HasType.swap hA hB)) (.select hB hA Tb₂ Ta₂), fun j hj τ W' T => ?_⟩
      obtain ⟨aga, adva, persa⟩ := Va.delayE_obl hj τ W' T
      obtain ⟨agb, advb, persb⟩ := Vb.delayE_obl hj τ W' T
      refine ⟨by rw [MVal.tickedOn_select, MVal.tickedOn_appE, MVal.tickedOn_select, aga, agb,
        Bool.or_comm], fun e₁ e₂ hτ htk => ?_, ih j hj persa persb⟩
      subst hτ
      simp only [TickEv.ev₁, TickEv.ev₂, MVal.tickedOn_some] at aga agb
      have tk₁ : (a₁.select b₁).ticked W'.ε₁.now e₁.chan =
          (a₁.ticked W'.ε₁.now e₁.chan || b₁.ticked W'.ε₁.now e₁.chan) := by
        simp
      rw [tk₁] at htk
      obtain ⟨Ta₁', Ta₂'⟩ := persa.delayE_wf
      obtain ⟨Tb₁', Tb₂'⟩ := persb.delayE_wf
      cases hta : a₁.ticked W'.ε₁.now e₁.chan <;> cases htb : b₁.ticked W'.ε₁.now e₁.chan
      · simp [hta, htb] at htk
      · -- only `b` ticks
        obtain ⟨b₁', b₂', W₁, hle₁, B₁, B₂, Vb'⟩ := advb e₁ e₂ rfl htb
        refine ⟨_, _, W₁, hle₁, .select2 htb (by simp [hta]) B₁,
          .appE (.select1 (by simpa [← agb] using htb) (by simp [← aga, hta]) B₂)
            Eval.swap_left, ?_⟩
        exact VRel.in1 (VRel.in2 Vb')
      · -- only `a` ticks
        obtain ⟨a₁', a₂', W₁, hle₁, A₁, A₂, Va'⟩ := adva e₁ e₂ rfl hta
        refine ⟨_, _, W₁, hle₁, .select1 hta (by simp [htb]) A₁,
          .appE (.select2 (by simpa [← aga] using hta) (by simp [← agb, htb]) A₂)
            Eval.swap_right, ?_⟩
        exact VRel.in1 (VRel.in1 Va')
      · -- both tick
        obtain ⟨-, b₂z, Wbz, -, -, B₂z, -⟩ := advb e₁ e₂ rfl htb
        have XP₁ : World.Ext j W' (W'.onlyR Wbz.ε₂) :=
          World.Ext.advR T.wf (T.wf₂ rfl) Tb₂' B₂z
        have TP : Tick j W (.both e₁ e₂) (W'.onlyR Wbz.ε₂) := T.ext XP₁ .done B₂z.extend
        obtain ⟨-, adva', -⟩ := Va.delayE_obl hj _ _ TP
        obtain ⟨a₁', a₂', Wa, Xa, A₁, A₂, Va'⟩ := adva' e₁ e₂ rfl hta
        have XP₂ : World.Ext j W' (W'.onlyL Wa.ε₁) :=
          World.Ext.advL T.wf (T.wf₁ rfl) Ta₁' A₁
        have T₂ : Tick j W (.both e₁ e₂) (W'.onlyL Wa.ε₁) := T.ext XP₂ A₁.extend .done
        obtain ⟨-, advb', -⟩ := Vb.delayE_obl hj _ _ T₂
        have htb' : b₁.ticked (W'.onlyL Wa.ε₁).ε₁.now e₁.chan = true :=
          (HasType.ticked_Sub Tb₁' XP₂.now₁).symm.trans htb
        obtain ⟨b₁', b₂', Wb, Xb, B₁, B₂, Vb'⟩ := advb' e₁ e₂ rfl htb'
        have d := Adv.determ B₂z B₂
        simp only [Prod.mk.injEq] at d
        obtain ⟨rfl, hε⟩ := d
        obtain ⟨J, eJ₁, eJ₂, haJ, hbJ, XJ⟩ :=
          World.Ext.cross (P := W') (A := Wa) (B := Wb) (by rw [← hε]; exact Xa) Xb
        have A₂' : (a₂, Wb.ε₂) [e₂]⇘ (a₂', J.ε₂) := by
          have h : (a₂, Wbz.ε₂) [e₂]⇘ (a₂', Wa.ε₂) := A₂
          rwa [hε, ← eJ₂] at h
        have B₁' : (b₁, Wa.ε₁) [e₁]⇘ (b₁', J.ε₁) := by
          have h : (b₁, Wa.ε₁) [e₁]⇘ (b₁', Wb.ε₁) := B₁
          rwa [← eJ₁] at h
        have advL : (a₁.select b₁, W'.ε₁) [e₁]⇘ (MVal.in2 (MVal.pair a₁' b₁'), J.ε₁) :=
          .select3 hta htb A₁ B₁'
        have advR : ((MVal.delay Term.swap).appE (b₂.select a₂), W'.ε₂) [e₂]⇘
            (MVal.in2 (MVal.pair a₂' b₂z), J.ε₂) :=
          .appE (.select3 (by simpa [← agb] using htb) (by simpa [← aga] using hta) B₂ A₂')
            Eval.swap_both
        exact ⟨_, _, J, XJ, advL, advR,
          VRel.in2 (VRel.pair (Va'.mono haJ) (Vb'.mono hbJ))⟩

/-- **`select a b = delay swap ⧁ select b a`.** As `VRel.select_comm`, for evaluation. -/
theorem LogEq.select_comm {Δ Γ i A B a b} : A.Closed → B.Closed → Ctx.Closed Γ → Γ ⊢[Δ] a ⦂ Ⓔ A →
    Γ ⊢[Δ] b ⦂ Ⓔ B →
    LogEq Δ Γ i (Term.select a b) (Term.appE (Term.delay Term.swap) (Term.select b a))
      (Ⓔ ((A ⨁ B) ⨁ (A ⨂ B))) := by
  intro hA hB hΓ Ta Tb
  intro j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨-, b₂z, Wbz, -, Rb₂z, -, -⟩ := run_refl Tb hΓ hW hΔ C
  have XP₁ : World.Ext j W (W.onlyR Wbz.ε₂) := World.Ext.onlyR hW (C.subsR hΓ hΔ Tb) Rb₂z
  obtain ⟨a₁, a₂, Wa, Ra₁, Ra₂, Xa, Va⟩ :=
    run_refl Ta hΓ XP₁.wf (hΔ.mono XP₁.toLe) (C.mono XP₁.toLe)
  have XP₂ : World.Ext j W (W.onlyL Wa.ε₁) := World.Ext.onlyL hW (C.subsL hΓ hΔ Ta) Ra₁
  obtain ⟨b₁, b₂, Wb, Rb₁, Rb₂, Xb, Vb⟩ :=
    run_refl Tb hΓ XP₂.wf (hΔ.mono XP₂.toLe) (C.mono XP₂.toLe)
  obtain ⟨rfl, hε⟩ := Prod.mk.inj (Eval.determ Rb₂z Rb₂)
  obtain ⟨J, eJ₁, eJ₂, haJ, hbJ, XJ⟩ :=
    World.Ext.cross (P := W) (A := Wa) (B := Wb) (by rw [← hε]; exact Xa) Xb
  have Ra₂' : (a.subs γ₂ 0, Wb.ε₂) ⇓ (a₂, J.ε₂) := by
    have h : (a.subs γ₂ 0, Wbz.ε₂) ⇓ (a₂, Wa.ε₂) := Ra₂
    rwa [hε, ← eJ₂] at h
  have Rb₁' : (b.subs γ₁ 0, Wa.ε₁) ⇓ (b₁, J.ε₁) := by
    have h : (b.subs γ₁ 0, Wa.ε₁) ⇓ (b₁, Wb.ε₁) := Rb₁
    rwa [← eJ₁] at h
  simp only [Term.subs, Term.swap]
  exact TRel.intro (.select Ra₁ Rb₁') (.appE (.value IsMValue.delay) (.select Rb₂ Ra₂')) XJ
    (VRel.select_comm hA hB (Va.mono haJ) (Vb.mono hbJ))

end Equality
