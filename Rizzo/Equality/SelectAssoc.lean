import Rizzo.Equality.Laws

/-!
Associativity of `select`: `select (select a b) c = delay reassoc ⧁ select a (select b c)`.
Both sides advance `a`, then `b`, then `c`, so the runs line up one for one, chained
through the tick worlds they reach.
-/

open Typ Term

-------------------------------------
-- `reassoc`, applied             --
-------------------------------------

/-- `reassoc` maps `left a` to `left (left a)` (`left = in1 ∘ in1`, `right = in1 ∘ in2`,
`both = in2 ∘ pair`). -/
lemma Eval.reassoc_left {a : MVal} {ε} :
    (Term.app Term.reassoc (Term.in1 (Term.in1 a.val)), ε) ⇓
      (MVal.in1 (MVal.in1 (MVal.in1 (MVal.in1 a))), ε) := by
  eval_elim

/-- `right (left b)` becomes `left (right b)`. -/
lemma Eval.reassoc_right_left {b : MVal} {ε} :
    (Term.app Term.reassoc (Term.in1 (Term.in2 (Term.in1 (Term.in1 b.val)))), ε) ⇓
      (MVal.in1 (MVal.in1 (MVal.in1 (MVal.in2 b))), ε) := by
  eval_elim

/-- `right (right c)` stays `right c`. -/
lemma Eval.reassoc_right_right {c : MVal} {ε} :
    (Term.app Term.reassoc (Term.in1 (Term.in2 (Term.in1 (Term.in2 c.val)))), ε) ⇓
      (MVal.in1 (MVal.in2 c), ε) := by
  eval_elim

/-- `right (both b c)` becomes `both (right b) c`. -/
lemma Eval.reassoc_right_both {b c : MVal} {ε} :
    (Term.app Term.reassoc (Term.in1 (Term.in2 (Term.in2 (Term.pair b.val c.val)))), ε) ⇓
      (MVal.in2 (MVal.pair (MVal.in1 (MVal.in2 b)) c), ε) := by
  eval_elim

/-- `both a (left b)` becomes `left (both a b)`; `a`, `b` closed, as they pass under a
`case` binder. -/
lemma Eval.reassoc_both_left {a b : MVal} {ε} : a.val.Closed → b.val.Closed →
    (Term.app Term.reassoc (Term.in2 (Term.pair a.val (Term.in1 (Term.in1 b.val)))), ε) ⇓
      (MVal.in1 (MVal.in1 (MVal.in2 (MVal.pair a b))), ε) := by
  intro ha hb
  refine Eval.app_lam_val (by is_value) ?_
  simp [Term.sub]
  refine Eval.case_in2_val (by is_value) ?_
  simp [Term.sub]
  refine .case1 (u := MVal.in1 b) (Eval.pr2_val a.property (by is_value)) ?_
  simp [Term.sub, MVal.in1, ha.subs, hb.subs]
  refine Eval.case_in1_val (by is_value) ?_
  simp [Term.sub, ha.subs, hb.subs]
  exact .in1 (.in1 (.in2 (.pair (Eval.pr1_val a.property (by is_value)) (.value b.property))))

/-- `both a (right c)` becomes `both (left a) c`; `a`, `c` closed. -/
lemma Eval.reassoc_both_right {a c : MVal} {ε} : a.val.Closed → c.val.Closed →
    (Term.app Term.reassoc (Term.in2 (Term.pair a.val (Term.in1 (Term.in2 c.val)))), ε) ⇓
      (MVal.in2 (MVal.pair (MVal.in1 (MVal.in1 a)) c), ε) := by
  intro ha hc
  refine Eval.app_lam_val (by is_value) ?_
  simp [Term.sub]
  refine Eval.case_in2_val (by is_value) ?_
  simp [Term.sub]
  refine .case1 (u := MVal.in2 c) (Eval.pr2_val a.property (by is_value)) ?_
  simp [Term.sub, MVal.in2, ha.subs, hc.subs]
  refine Eval.case_in2_val (by is_value) ?_
  simp [Term.sub, ha.subs, hc.subs]
  exact .in2 (.pair (.in1 (.in1 (Eval.pr1_val a.property (by is_value)))) (.value c.property))

/-- `both a (both b c)` becomes `both (both a b) c`; `a`, `b`, `c` closed. -/
lemma Eval.reassoc_both_both {a b c : MVal} {ε} : a.val.Closed → b.val.Closed → c.val.Closed →
    (Term.app Term.reassoc (Term.in2 (Term.pair a.val (Term.in2 (Term.pair b.val c.val)))), ε) ⇓
      (MVal.in2 (MVal.pair (MVal.in2 (MVal.pair a b)) c), ε) := by
  intro ha hb hc
  refine Eval.app_lam_val (by is_value) ?_
  simp [Term.sub]
  refine Eval.case_in2_val (by is_value) ?_
  simp [Term.sub]
  refine .case2 (u := MVal.pair b c) (Eval.pr2_val a.property (by is_value)) ?_
  simp [Term.sub, MVal.pair, ha.subs, hb.subs, hc.subs]
  exact .in2 (.pair (.in2 (.pair (Eval.pr1_val a.property (by is_value))
    (Eval.pr1_val b.property c.property))) (Eval.pr2_val b.property c.property))

lemma Term.reassoc_closed : Term.reassoc.Closed := by
  simp [Term.reassoc, Term.ClosedAt]

namespace Equality

---------------------------------
-- Associativity of `select`   --
---------------------------------

/-- The values `select (select a b) c` and `delay reassoc ⧁ select a (select b c)` are
related. -/
lemma VRel.select_assoc {A B C : Typ} : A.Closed → B.Closed → C.Closed →
    ∀ {j W} {a₁ a₂ b₁ b₂ c₁ c₂ : MVal},
      VRel j (Ⓔ A) W a₁ a₂ → VRel j (Ⓔ B) W b₁ b₂ → VRel j (Ⓔ C) W c₁ c₂ →
      VRel j (Ⓔ ((((A ⨁ B) ⨁ (A ⨂ B)) ⨁ C) ⨁ (((A ⨁ B) ⨁ (A ⨂ B)) ⨂ C))) W
        ((a₁.select b₁).select c₁)
        ((MVal.delay Term.reassoc).appE (a₂.select (b₂.select c₂))) := by
  intro hA hB hC
  have hAB : ((A ⨁ B) ⨁ (A ⨂ B)).Closed := .sum (.sum hA hB) (.prod hA hB)
  have hBC : ((B ⨁ C) ⨁ (B ⨂ C)).Closed := .sum (.sum hB hC) (.prod hB hC)
  intro j
  induction j using Nat.strong_induction_on with
  | _ n ih =>
      intro W a₁ a₂ b₁ b₂ c₁ c₂ Va Vb Vc
      obtain ⟨Ta₁, Ta₂⟩ := Va.delayE_wf
      obtain ⟨Tb₁, Tb₂⟩ := Vb.delayE_wf
      obtain ⟨Tc₁, Tc₂⟩ := Vc.delayE_wf
      refine VRel.delayE_def.mpr ⟨.select hAB hC (.select hA hB Ta₁ Tb₁) Tc₁,
        .appE (.delay (HasType.reassoc hA hB hC)) (.select hA hBC Ta₂ (.select hB hC Tb₂ Tc₂)),
        fun j hj τ W' T => ?_⟩
      obtain ⟨aga, -, persa⟩ := Va.delayE_obl hj τ W' T
      obtain ⟨agb, -, persb⟩ := Vb.delayE_obl hj τ W' T
      obtain ⟨agc, -, persc⟩ := Vc.delayE_obl hj τ W' T
      have tk₁ : ∀ {η κ}, ((a₁.select b₁).select c₁).ticked η κ =
          ((a₁.val.ticked η κ || b₁.val.ticked η κ) || c₁.val.ticked η κ) := by
        intro η κ; simp
      have tk₂ : ∀ {η κ},
          ((MVal.delay Term.reassoc).appE (a₂.select (b₂.select c₂))).ticked η κ =
            (a₂.val.ticked η κ || (b₂.val.ticked η κ || c₂.val.ticked η κ)) := by
        intro η κ; simp
      refine ⟨by simp only [MVal.tickedOn_select, MVal.tickedOn_appE, aga, agb, agc, Bool.or_assoc],
        fun e₁ e₂ hτ htk => ?_, ih j hj persa persb persc⟩
      subst hτ
      simp only [TickEv.ev₁, TickEv.ev₂, MVal.tickedOn_some, MVal.ticked] at aga agb agc
      rw [tk₁] at htk
      -- the right's `b` and `c` tick where the left's do, also after `a` advanced
      have rb : ∀ {W''}, W'.le W'' →
          b₂.val.ticked W''.ε₂.now e₂.chan = b₁.val.ticked W'.ε₁.now e₁.chan :=
        fun h => (persb.ticked_le h e₁.chan e₂.chan).2.trans agb.symm
      have rc : ∀ {W''}, W'.le W'' →
          c₂.val.ticked W''.ε₂.now e₂.chan = c₁.val.ticked W'.ε₁.now e₁.chan :=
        fun h => (persc.ticked_le h e₁.chan e₂.chan).2.trans agc.symm
      cases hta : a₁.val.ticked W'.ε₁.now e₁.chan <;>
        cases htb : b₁.val.ticked W'.ε₁.now e₁.chan <;>
        cases htc : c₁.val.ticked W'.ε₁.now e₁.chan
      · simp [hta, htb, htc] at htk
      · -- only `c` ticks
        obtain ⟨c₁', c₂', W₁, C₁, C₂, Vc', -, hle₁⟩ := Vc.delayE_adv hj T htc
        refine ⟨_, _, W₁, hle₁,
          .select2 htc (by simp [hta, htb]) C₁,
          .appE (.select2 (by simp [← agb, ← agc, htb, htc])
              (by simp [← aga, hta])
            (.select2 (agc.symm.trans htc) (by simp [← agb, htb]) C₂))
            Eval.reassoc_right_right, ?_⟩
        exact VRel.in1 (VRel.in2 Vc')
      · -- only `b` ticks
        obtain ⟨b₁', b₂', W₁, B₁, B₂, Vb', -, hle₁⟩ := Vb.delayE_adv hj T htb
        refine ⟨_, _, W₁, hle₁,
          .select1 (by simp [htb]) (by simp [htc])
            (.select2 htb (by simp [hta]) B₁),
          .appE (.select2 (by simp [← agb, htb])
              (by simp [← aga, hta])
            (.select1 (agb.symm.trans htb) (by simp [← agc, htc]) B₂))
            Eval.reassoc_right_left, ?_⟩
        exact VRel.in1 (VRel.in1 (VRel.in1 (VRel.in2 Vb')))
      · -- `b` and `c` tick
        obtain ⟨b₁', b₂', W₁, B₁, B₂, Vb', T₁, hle₁⟩ := Vb.delayE_adv hj T htb
        obtain ⟨c₁', c₂', W₂, C₁, C₂, Vc', -, hle₂⟩ :=
          Vc.delayE_adv hj T₁ ((persc.ticked_le hle₁.toLe e₁.chan e₂.chan).1.trans htc)
        refine ⟨_, _, W₂, hle₁.trans hle₂,
          .select3 (by simp [htb]) htc
            (.select2 htb (by simp [hta]) B₁) C₁,
          .appE (.select2 (by simp [← agb, htb])
              (by simp [← aga, hta])
            (.select3 (agb.symm.trans htb) (agc.symm.trans htc) B₂ C₂))
            Eval.reassoc_right_both, ?_⟩
        exact VRel.in2 (VRel.pair (VRel.in1 (VRel.in2 (Vb'.mono hle₂.toLe))) Vc')
      · -- only `a` ticks
        obtain ⟨a₁', a₂', W₁, A₁, A₂, Va', -, hle₁⟩ := Va.delayE_adv hj T hta
        refine ⟨_, _, W₁, hle₁,
          .select1 (by simp [hta]) (by simp [htc])
            (.select1 hta (by simp [htb]) A₁),
          .appE (.select1 (aga.symm.trans hta)
              (by simp [← agb, ← agc, htb, htc]) A₂)
            Eval.reassoc_left, ?_⟩
        exact VRel.in1 (VRel.in1 (VRel.in1 (VRel.in1 Va')))
      · -- `a` and `c` tick
        obtain ⟨a₁', a₂', W₁, A₁, A₂, Va', T₁, hle₁⟩ := Va.delayE_adv hj T hta
        obtain ⟨c₁', c₂', W₂, C₁, C₂, Vc', -, hle₂⟩ :=
          Vc.delayE_adv hj T₁ ((persc.ticked_le hle₁.toLe e₁.chan e₂.chan).1.trans htc)
        refine ⟨_, _, W₂, hle₁.trans hle₂,
          .select3 (by simp [hta]) htc
            (.select1 hta (by simp [htb]) A₁) C₁,
          .appE (.select3 (aga.symm.trans hta)
              (by simp [← agc, htc]) A₂
            (.select2 ((rc hle₁.toLe).trans htc) (by simp [rb hle₁.toLe, htb]) C₂))
            (Eval.reassoc_both_right Va'.closedR Vc'.closedR), ?_⟩
        exact VRel.in2 (VRel.pair (VRel.in1 (VRel.in1 (Va'.mono hle₂.toLe))) Vc')
      · -- `a` and `b` tick
        obtain ⟨a₁', a₂', W₁, A₁, A₂, Va', T₁, hle₁⟩ := Va.delayE_adv hj T hta
        obtain ⟨b₁', b₂', W₂, B₁, B₂, Vb', -, hle₂⟩ :=
          Vb.delayE_adv hj T₁ ((persb.ticked_le hle₁.toLe e₁.chan e₂.chan).1.trans htb)
        refine ⟨_, _, W₂, hle₁.trans hle₂,
          .select1 (by simp [hta]) (by simp [htc])
            (.select3 hta htb A₁ B₁),
          .appE (.select3 (aga.symm.trans hta)
              (by simp [← agb, htb]) A₂
            (.select1 ((rb hle₁.toLe).trans htb) (by simp [rc hle₁.toLe, htc]) B₂))
            (Eval.reassoc_both_left Va'.closedR Vb'.closedR), ?_⟩
        exact VRel.in1 (VRel.in1 (VRel.in2 (VRel.pair (Va'.mono hle₂.toLe) Vb')))
      · -- all three tick
        obtain ⟨a₁', a₂', W₁, A₁, A₂, Va', T₁, hle₁⟩ := Va.delayE_adv hj T hta
        obtain ⟨b₁', b₂', W₂, B₁, B₂, Vb', T₂, hle₂⟩ :=
          Vb.delayE_adv hj T₁ ((persb.ticked_le hle₁.toLe e₁.chan e₂.chan).1.trans htb)
        obtain ⟨c₁', c₂', W₃, C₁, C₂, Vc', -, hle₃⟩ :=
          Vc.delayE_adv hj T₂ ((persc.ticked_le (hle₁.trans hle₂).toLe e₁.chan e₂.chan).1.trans htc)
        refine ⟨_, _, W₃, hle₁.trans (hle₂.trans hle₃),
          .select3 (by simp [hta]) htc
            (.select3 hta htb A₁ B₁) C₁,
          .appE (.select3 (aga.symm.trans hta)
              (by simp [← agb, htb]) A₂
            (.select3 ((rb hle₁.toLe).trans htb) ((rc hle₁.toLe).trans htc) B₂ C₂))
            (Eval.reassoc_both_both Va'.closedR Vb'.closedR Vc'.closedR), ?_⟩
        exact VRel.in2 (VRel.pair
          (VRel.in2 (VRel.pair (Va'.mono (hle₂.trans hle₃).toLe) (Vb'.mono hle₃.toLe))) Vc')

/-- **`select (select a b) c = delay reassoc ⧁ select a (select b c)`.** -/
theorem LogEq.select_assoc {Δ Γ i A B C a b c} (hA : A.Closed) (hB : B.Closed) (hC : C.Closed)
    (hΓ : Ctx.Closed Γ) (Ta : Γ ⊢[Δ] a ⦂ Ⓔ A) (Tb : Γ ⊢[Δ] b ⦂ Ⓔ B) (Tc : Γ ⊢[Δ] c ⦂ Ⓔ C) :
    LogEq Δ Γ i (Term.select (Term.select a b) c)
      (Term.appE (Term.delay Term.reassoc) (Term.select a (Term.select b c)))
      (Ⓔ ((((A ⨁ B) ⨁ (A ⨂ B)) ⨁ C) ⨁ (((A ⨁ B) ⨁ (A ⨂ B)) ⨂ C))) := by
  intro j hj W hW hΔ γ₁ γ₂ Cr
  obtain ⟨a₁, a₂, W₁, Ra₁, Ra₂, X₁, Va⟩ := run_refl Ta hΓ hW hΔ Cr
  obtain ⟨b₁, b₂, W₂, Rb₁, Rb₂, X₂, Vb⟩ :=
    run_refl Tb hΓ X₁.wf (hΔ.mono X₁.toLe) (Cr.mono X₁.toLe)
  have X₁₂ := X₁.trans X₂
  obtain ⟨c₁, c₂, W₃, Rc₁, Rc₂, X₃, Vc⟩ :=
    run_refl Tc hΓ X₁₂.wf (hΔ.mono X₁₂.toLe) (Cr.mono X₁₂.toLe)
  have hs : (Term.appE (Term.delay Term.reassoc) (Term.select a (Term.select b c))).subs γ₂ 0 =
      Term.appE (Term.delay Term.reassoc)
        (Term.select (a.subs γ₂ 0) (Term.select (b.subs γ₂ 0) (c.subs γ₂ 0))) := by
    simp only [Term.subs, Term.reassoc_closed.subs]
  rw [hs]
  exact TRel.intro (.select (.select Ra₁ Rb₁) Rc₁)
    (.appE (.value IsMValue.delay) (.select Ra₂ (.select Rb₂ Rc₂))) (X₁₂.trans X₃)
    (VRel.select_assoc hA hB hC (Va.mono (X₂.toLe.trans X₃.toLe)) (Vb.mono X₃.toLe) Vc)

end Equality
