import Rizzo.Inversion


------------------------------
-- Two local helper tactics --
------------------------------

set_option hygiene false in
/-- Determinism dispatch for a unary congruence constructor `c`. -/
local macro "det_unary " c:ident : tactic =>
  `(tactic|
    cases R2 with
    | value V => (cases V with | $c:ident V => (apply Eval.value at V; apply IH at V; cases V; rfl))
    | $c:ident R2' => (apply IH at R2'; cases R2'; rfl))

set_option hygiene false in
/-- Determinism dispatch for a binary congruence constructor `c`. -/
local macro "det_binary " c:ident : tactic =>
  `(tactic|
    cases R2 with
    | value V => (cases V with | $c:ident V1 V2 =>
        (apply Eval.value at V1; apply IH1 at V1;
         apply Eval.value at V2; apply IH2 at V2;
         cases V1; cases V2; rfl))
    | $c:ident R21 R22 =>
        (apply IH1 at R21; cases R21; apply IH2 at R22; cases R22; rfl))

theorem Eval.determ : e ⇓ e1 → e ⇓ e2 → e1 = e2 := by
  intro R1
  revert e2
  induction R1 <;> intros e2 R2
  case value V =>
    apply Eval.IsValue_rfl V at R2;
    cases R2; subst_eqs; rfl
  case pair IH1 IH2 => det_binary pair
  case appE IH1 IH2 => det_binary appE
  case select IH1 IH2 => det_binary select
  case in1 IH => det_unary in1
  case in2 IH => det_unary in2
  case wait IH =>
    cases R2 with
    | value V =>
        cases V
        have H := IH (Eval.value IsMValue.chan)
        cases H; rfl
    | wait R2' => apply IH at R2'; cases R2'; rfl
  case watch IH =>
    cases R2 with
    | value V =>
        cases V
        have H := IH (Eval.value IsMValue.loc)
        cases H; rfl
    | watch R2' => apply IH at R2'; cases R2'; rfl
  case tail IH =>
    cases R2 with
    | value V =>
        cases V
        have H := IH (Eval.value IsMValue.loc)
        cases H; rfl
    | tail R2' => apply IH at R2'; cases R2'; rfl
  case pr1 IH =>
    cases R2 with
    | value V => cases V
    | pr1 R2' => apply IH at R2'; injections;simp[Subtype.ext_iff, *]
  case pr2 IH =>
    cases R2 with
    | value V => cases V
    | pr2 R2' => apply IH at R2'; injections;simp[Subtype.ext_iff, *]
  case cons IH =>
    cases R2 with
    | value V =>
      cases V with | cons V
      apply Eval.value at V; apply IH at V
      cases V; rfl
    | cons R2' => apply IH at R2'; injections;simp[*]
  case recur IH1 IH2 IH3 =>
    cases R2 with
    | value V => cases V
    | recur R21 R22 R23 =>
      apply IH1 at R21; injections R21;subst_eqs;simp[*] at *
      apply IH2 at R22; rcases R22 with ⟨rfl,rfl⟩
      apply IH3 at R23; cases R23
      grind
  case app IH1 IH2 IH3 =>
    cases R2 with
    | value V => cases V
    | app R21 R22 R23 =>
      apply IH1 at R21; cases R21
      apply IH2 at R22; cases R22
      apply IH3 at R23; cases R23
      rfl
  case appA IH1 IH2 =>
    cases R2 with
    | value V => cases V
    | appA R21 R22 =>
      apply IH1 at R21; cases R21
      apply IH2 at R22; cases R22
      rfl
  case case1 IH1 IH2 =>
    cases R2 with
    | value V => cases V
    | case1 R21 R22 =>
      apply IH1 at R21;
      injections;simp[Subtype.ext_iff, *] at *
      apply IH2 at R22; cases R22
      split_ands<;>assumption
    | case2 R21 R22 => apply IH1 at R21; injections
  case case2 IH1 IH2 =>
    cases R2 with
    | value V => cases V
    | case2 R21 R22 =>
      apply IH1 at R21;
      injections;simp[Subtype.ext_iff, *] at *
      apply IH2 at R22; cases R22
      split_ands<;>assumption
    | case1 R21 R22 => apply IH1 at R21; injections
  case newchan =>
    cases R2 with
    | value V => cases V
    | newchan => rfl
  case sig IH1 IH2 =>
    cases R2 with
    | value V => cases V
    | sig R21 R22 =>
      apply IH1 at R21; cases R21
      apply IH2 at R22; cases R22
      rfl
  case head L1 IH =>
    cases R2 with
    | value V => cases V
    | head R2' L2 =>
      apply IH at R2'; injections; subst_eqs
      simp at L1 L2
      rw[L1] at L2;cases L2; rfl
  case fix IH =>
    cases R2 with
    | value V => cases V
    | fix R2' =>
      apply IH at R2'; cases R2'
      rfl

open MVal


theorem Adv.determ : s [e]⇘ s1 → s [e]⇘ s2 → s1 = s2 := by
  intro R1
  revert s2
  induction R1 <;> intros e2 R2
  case wait =>
    apply Adv.wait_inv at R2
    exact Eval.determ (by assumption) R2.2
  case appE R1' IH =>
    apply Adv.appE_inv at R2
    rcases R2 with ⟨v', ε', R21,R22⟩
    apply IH at R21
    injections;subst_eqs
    have E := Eval.determ R1' R22
    injections;subst_eqs
    rfl
  case select1 M1 M2 R IH =>
    rcases Adv.select_inv R2 with ⟨_, _, w', ε'', rfl, R'⟩ | ⟨M', _, _⟩ | ⟨_, M', _⟩
    · have := IH R'; injections; subst_eqs; rfl
    all_goals exact absurd M' M2
  case select2 M1 M2 R IH =>
    rcases Adv.select_inv R2 with ⟨M', _, _⟩ | ⟨_, _, w', ε'', rfl, R'⟩ | ⟨M', _, _⟩
    · exact absurd M' M2
    · have := IH R'; injections; subst_eqs; rfl
    · exact absurd M' M2
  case select3 M1 M2 R11 R12 IH1 IH2 =>
    rcases Adv.select_inv R2 with ⟨_, M', _⟩ | ⟨_, M', _⟩ | ⟨_, _, w1, w2, ε', ε'', rfl, R21, R22⟩
    · exact absurd M2 M'
    · exact absurd M1 M'
    · have := IH1 R21; injections; subst_eqs
      have := IH2 R22; injections; subst_eqs; rfl
  case tail =>
    obtain ⟨a, b⟩ := e2
    apply Adv.tail_inv at R2
    obtain ⟨rfl, rfl⟩ := R2
    rfl
  case watch L1 Td1 Hd1 =>
    cases R2 with | watch L2 Td2 Hd2
    rw[L1] at L2
    injection L2; subst_eqs
    rw[Hd1] at Hd2
    apply MVal.in1_inj at Hd2; subst Hd2
    rfl



theorem Update.determ : ε [e]⇒ ε1 → ε [e]⇒ ε2 → ε1 = ε2 := by
  intros R1 R2
  cases R1
  case skip Ch =>
    have E := Update.skip_inv R2 Ch
    grind
  case adv L Ch R =>
    have E := Update.adv_inv R2 Ch
    rcases E with ⟨ηN', l', Δ', s', p', D', D'', R', L' ,E⟩
    have E' := Adv.determ R R'
    injection E' with F1 F2
    cases F1
    apply Env.eq_inv at F2
    rcases F2 with ⟨rfl, E', rfl⟩
    apply AList.concat_inj at E'
    rcases E' with ⟨F1, F2, F3⟩
    subst_eqs
    simp at L L'
    rw[L'] at L
    cases L
    rfl

theorem Updates.determ : ε [e]⇒* ε1 → ε [e]⇒* ε2 → ε1.earlier = ∅ → ε2.earlier = ∅ → ε1 = ε2 := by
  intros R1 R2 E1 E2
  induction R1
  case nil ε0 ε1 =>
    cases R2
    case cons R Rs =>
      have D := Update.decrease R
      rw[E1] at D
      simp! at D
    case nil => rfl
  case cons ε5 i ε4 ε3 R1 Rs1 IH =>
    cases R2
    case nil =>
      have D := Update.decrease R1
      rw[E2] at D
      simp! at D
    case cons R2 Rs2 =>
      have E := Update.determ R1 R2
      subst_eqs
      solve_by_elim


---------------------------------------------------
-- Lemma A.1 (ii):                               --
-- The reactive step semantics is deterministic  --
---------------------------------------------------

theorem ReactStep.determ : s [e]⟹ s1 → s [e]⟹ s2 → s1 = s2 := by
  intros R1 R2
  cases R1 with | react R1
  cases R2 with | react R2
  have E := Updates.determ R1 R2 (by simp) (by simp)
  grind


--------------------------------------------------------
-- Lemma A.1 (i):                                     --
-- The initialisation step semantics is deterministic --
--------------------------------------------------------

theorem InitStep.determ : e init⟹ e1 → e init⟹ e2 → e1 = e2 := by
  intros R1 R2
  cases R1 with | init R1
  cases R2 with | init R2
  have E := Eval.determ R1 R2
  grind

/-- The step semantics is deterministic. -/
theorem Steps.determ {c : Term × ChanCtx} {τ : Events} :
    ∀ {x y}, Steps c τ x → Steps c τ y → x = y := by
  intro x y R
  induction R generalizing y with
  | init I =>
    intro R'
    cases R' with
    | init I' => exact InitStep.determ I I'
  | react Rs I R ih =>
    intro R'
    cases R' with
    | react Rs' I' R' =>
      have h := ih Rs'
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ReactStep.determ R R'

/-- The reactive evaluation semantics is deterministic. -/
theorem Reacts.determ {c : Term × ChanCtx} {τ : Events} :
    ∀ {r₁ r₂}, Reacts c τ r₁ → Reacts c τ r₂ → r₁ = r₂ := by
  intro r₁ r₂ R₁ R₂
  cases R₁ with
  | reacts S₁ =>
    cases R₂ with
    | reacts S₂ =>
      have h := Steps.determ S₁ S₂
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rfl
