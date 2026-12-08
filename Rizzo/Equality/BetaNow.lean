import Rizzo.Equality.BetaAffine
import Rizzo.Equality.MuModes
import Rizzo.Equality.Join

/-!
β at an argument used now, any number of times: a repeatable argument
(`LogEq.beta_repeatable`) or one of a value type (`LogEq.beta_value`). The right evaluates
the argument afresh at each use, alone; its allocations are its own (garbage for data,
never-updated signals linked without an island for repeatable terms). A `let` body and
the step of a strongly polynomial `recur` count as "now".
-/

open Typ Term

namespace Equality

---------------------------------------------------
-- A substitution with an entry evaluated afresh --
---------------------------------------------------

/-- Requirements on `L j A W v₁ u₂`, relating the left's value `v₁` to the term `u₂` the
right evaluates afresh at each use: monotone, well typed, and related as terms at a use. -/
structure LazyEntry (L : Nat → Typ → World → MVal → Term → Prop) : Prop where
  mono : ∀ {j A W W' v₁ u₂}, L j A W v₁ u₂ → W.le W' → L j A W' v₁ u₂
  typedL : ∀ {j A W v₁ u₂}, L j A W v₁ u₂ → ⊢[W.Δ₁, W.ε₁.now.type] v₁.val ⦂ A
  typedR : ∀ {j A W v₁ u₂}, L j A W v₁ u₂ → ⊢[W.Δ₂, W.ε₂.now.type] u₂ ⦂ A
  use : ∀ {j A W v₁ u₂}, L j A W v₁ u₂ → W.Wf j → TRel j A W v₁.val u₂

/-- The entries of `EntryRel`: a value on the left, a term on the right, related by `L`. -/
def LEntry (L : Nat → Typ → World → MVal → Term → Prop) (A : Typ) (j : Nat) (W : World)
    (_ _ : List Term) (e₁ e₂ : Term) : Prop :=
  ∃ v₁ : MVal, e₁ = v₁.val ∧ L j A W v₁ e₂

/-- Closing substitutions for `Γ₁ ++ A :: Γ₂` whose entry `|Γ₁|` is evaluated afresh on the
right. -/
abbrev EntryRel (L : Nat → Typ → World → MVal → Term → Prop) (Γ₁ : Ctx) (A : Typ) (Γ₂ : Ctx) :
    Nat → World → List Term → List Term → Prop :=
  MidRel (LEntry L A) Γ₁ Γ₂

lemma LazyEntry.mid {L : Nat → Typ → World → MVal → Term → Prop} {A : Typ} (hL : LazyEntry L) :
    MidEntry A (LEntry L A) where
  mono := fun ⟨v₁, e, E⟩ h => ⟨v₁, e, hL.mono E h⟩
  typedL := fun ⟨_, e, E⟩ => e ▸ hL.typedL E
  typedR := fun ⟨_, _, E⟩ => hL.typedR E

namespace EntryRel

variable {L : Nat → Typ → World → MVal → Term → Prop} {Γ₁ A Γ₂}

lemma substRel : LazyEntry L → Ctx.Closed (Γ₁ ++ A :: Γ₂) →
    SubstRel (Γ₁ ++ A :: Γ₂) (EntryRel L Γ₁ A Γ₂) :=
  fun hL hΓ => MidRel.substRel hL.mid hΓ

lemma var (hL : LazyEntry L) {Δ i x B} : (Γ₁ ++ A :: Γ₂)[x]? = some B →
    LogEqR Δ (EntryRel L Γ₁ A Γ₂) i (Term.var x) (Term.var x) B :=
  fun h => MidRel.var (fun _ hW _ _ ⟨_, e, E⟩ => e ▸ hL.use E hW) h

/-- A term not mentioning the entry's variable is related to itself (covers `lam`, `delay`,
`fix`, under which `NowOnly` forbids it). -/
lemma of_noVar (hL : LazyEntry L) {Δ i t B} : (Γ₁ ++ A :: Γ₂) ⊢[Δ] t ⦂ B → t.NoVar Γ₁.length →
    Ctx.Closed (Γ₁ ++ A :: Γ₂) → LogEqR Δ (EntryRel L Γ₁ A Γ₂) i t t B := by
  intro T hV hΓ
  intro j _ W hW hΔ γ₁ γ₂ C
  obtain ⟨δ₁, δ₂, η₁, η₂, _, u₂, rfl, rfl, Cδ, Cη, v₁, rfl, E⟩ := C
  exact TRel.of_noVar T hV hΓ hW hΔ Cδ Cη (hL.typedL E).closedAt (hL.typedR E).closedAt

end EntryRel

/-- **The fundamental property with an entry evaluated afresh**, for terms using variable
`|Γ₁|` only now. By `Term.letInduction`, so `let` bodies count as now. -/
theorem EntryRel.fund {L : Nat → Typ → World → MVal → Term → Prop} (hL : LazyEntry L) {Δ A Γ₂}
    (i : Nat) :
    ∀ {Γ₁ t B}, ((Γ₁ ++ A :: Γ₂) ⊢[Δ] t ⦂ B) → t.NowOnly Γ₁.length →
      Ctx.Closed (Γ₁ ++ A :: Γ₂) → LogEqR Δ (EntryRel L Γ₁ A Γ₂) i t t B := by
  have hrefl := reflBelow i
  intro Γ₁ t B T hN hc
  induction t using Term.letInduction generalizing Γ₁ B with
  | unit => cases T; exact LogEqR.unit
  | var => cases T with | var h => exact EntryRel.var hL h
  | loc => cases T with | loc h => simp at h
  | chan => cases T with | chan h => exact LogEqR.chan h
  | newchan => cases T with | newchan hA' => exact LogEqR.newchan hA'
  | never => cases T with | never hA' => exact LogEqR.never hA'
  | cons _ _ ih => cases T with | cons hA' Tt => exact LogEqR.cons hA' (ih Tt hN hc)
  | lam => exact EntryRel.of_noVar hL T (Usage.later_le_zero_of_le_many hN) hc
  | fix => exact EntryRel.of_noVar hL T (Usage.later_le_zero_of_le_many hN) hc
  | delay => exact EntryRel.of_noVar hL T (Usage.later_le_zero_of_le_many hN) hc
  | app _ _ hs ihs iht =>
      cases T with | app Ts Tt =>
      have hN := (Term.nowOnly_app hs).mp hN
      exact LogEqR.app (EntryRel.substRel hL hc) (ihs Ts hN.1 hc) (iht Tt hN.2 hc)
  | letIn _ _ ihb iht =>
      cases T with | app Tf Tt =>
      cases Tf with | lam hA' Tb =>
      replace hN := Usage.add_le_many.mp hN
      exact LogEqR.letIn (EntryRel.substRel hL hc) (fun C V => MidRel.cons C V) (iht Tt hN.2 hc)
        (ihb (Γ₁ := _ :: Γ₁) Tb hN.1 (hc.cons hA'))
  | sig _ _ _ ihs iht =>
      cases T with | sig Ts Tt =>
      replace hN := Usage.add_le_many.mp hN
      exact LogEqR.sig (EntryRel.substRel hL hc) (.refl Ts) (.refl Tt) (ihs Ts hN.1 hc)
        (iht Tt hN.2 hc)
  | appA _ _ ihs iht =>
      cases T with | appA Ts Tt =>
      replace hN := Usage.add_le_many.mp hN
      exact LogEqR.appA (EntryRel.substRel hL hc) (ihs Ts hN.1 hc) (iht Tt hN.2 hc)
  | appE _ _ ihs iht =>
      cases T with | appE Ts Tt =>
      replace hN := Usage.add_le_many.mp hN
      exact LogEqR.appE (EntryRel.substRel hL hc) (ihs Ts hN.1 hc) (iht Tt hN.2 hc)
  | pair _ _ ihs iht =>
      cases T with | pair Ts Tt =>
      replace hN := Usage.add_le_many.mp hN
      exact LogEqR.pair (EntryRel.substRel hL hc) (ihs Ts hN.1 hc) (iht Tt hN.2 hc)
  | select _ _ ihs iht =>
      cases T with | select hA₁ hB₁ Ts Tt =>
      replace hN := Usage.add_le_many.mp hN
      exact LogEqR.select (EntryRel.substRel hL hc) hA₁ hB₁ (ihs Ts hN.1 hc) (iht Tt hN.2 hc)
  | in1 _ ih => cases T with | in1 _ Tt => exact LogEqR.in1 (ih Tt hN hc)
  | in2 _ ih => cases T with | in2 _ Tt => exact LogEqR.in2 (ih Tt hN hc)
  | pr1 _ ih => cases T with | pr1 Tt => exact LogEqR.pr1 (ih Tt hN hc)
  | pr2 _ ih => cases T with | pr2 Tt => exact LogEqR.pr2 (ih Tt hN hc)
  | head _ ih => cases T with | head Tt => exact LogEqR.head (ih Tt hN hc)
  | tail _ ih => cases T with | tail Tt => exact LogEqR.tail (ih Tt hN hc)
  | watch _ ih => cases T with | watch Tt => exact LogEqR.watch (ih Tt hN hc)
  | wait _ ih => cases T with | wait Tt => exact LogEqR.wait (ih Tt hN hc) hrefl
  | case _ _ _ iht ih₁ ih₂ =>
      cases T with | case hA₁ hA₂ Tt Tb₁ Tb₂ =>
      replace hN := Usage.add_max_le_many.mp hN
      exact LogEqR.case (EntryRel.substRel hL hc) (fun C V => MidRel.cons C V)
        (fun C V => MidRel.cons C V)
        (iht Tt hN.1 hc) (ih₁ (Γ₁ := _ :: Γ₁) Tb₁ hN.2.1 (hc.cons hA₁))
        (ih₂ (Γ₁ := _ :: Γ₁) Tb₂ hN.2.2 (hc.cons hA₂))
  | recur F _ _ _ ihs iht =>
      cases T with | recur hA' hB Ts Tt =>
      by_cases hM : F.StronglyPolynomial
      · -- the step runs now
        simp only [Term.NowOnly, Term.usage, Usage.steps_pos hM] at hN
        obtain ⟨hs, ht⟩ := Usage.add_le_many.mp hN
        have hX := Typ.Wf.sub (hA'.mu_body.mono (by omega)) (Typ.Wf.prod hA' hB)
        exact LogEqR.recur_now (EntryRel.substRel hL hc) (fun C V => MidRel.cons C V) hM hA' hB
          (.refl Ts) (iht Tt ht hc)
          (ihs (Γ₁ := _ :: Γ₁) Ts (Usage.add_self_le_many.mp hs) (hc.cons hX))
      · -- the step may run later, so does not mention the variable
        simp only [Term.NowOnly, Term.usage, Usage.steps_neg hM] at hN
        replace hN := Usage.later_add_le_many.mp hN
        refine LogEqR.recur hB (iht Tt hN.2 hc) ?_
        rintro j - W γ₁ γ₂ - hΔ ⟨δ₁, δ₂, η₁, η₂, _, u₂, rfl, rfl, Cδ, Cη, v₁, rfl, E⟩
        exact LogEq.recur_steps_noVar hA' hB hc Ts hN.1 hΔ Cδ Cη (hL.typedL E).closedAt
          (hL.typedR E).closedAt

/-- β at an argument the right evaluates afresh at each use, given an entry in the world
`W₁` where the left has evaluated it to `v₁`. -/
theorem LogEq.beta_entry {L : Nat → Typ → World → MVal → Term → Prop} (hL : LazyEntry L)
    {Δ Γ j A B b u W W₁ γ₁ γ₂} {v₁ : MVal} (hA : A.Closed) (hΓ : Ctx.Closed Γ)
    (Tb : (A :: Γ) ⊢[Δ] b ⦂ B) (Tu : Γ ⊢[Δ] u ⦂ A) (hN : b.NowOnly 0) (hΔ : W.Over Δ)
    (C : CRel j Γ W γ₁ γ₂) (R₁ : (u.subs γ₁ 0, W.ε₁) ⇓ (v₁, W₁.ε₁)) (h₂ : W₁.ε₂ = W.ε₂)
    (X₁ : World.Ext j W W₁) (E : L j A W₁ v₁ (u.subs γ₂ 0)) :
    TRel j B W ((Term.app (Term.lam b) u).subs γ₁ 0) ((b.inst 0 u).subs γ₂ 0) := by
  obtain ⟨r₁, r₂, W', S₁, S₂, X, Vr⟩ :=
    (EntryRel.fund hL j (Γ₁ := []) Tb hN (hΓ.cons hA) j le_rfl W₁ X₁.wf (hΔ.mono X₁.toLe) _ _
      ⟨[], [], γ₁, γ₂, v₁.val, _, rfl, rfl, .nil, C.mono X₁.toLe, v₁, rfl, E⟩).elim
  rw [h₂] at S₂
  rw [C.inst_subsR hΓ hΔ Tb Tu]
  exact TRel.intro (Eval.beta_subs C.closedL R₁ S₁) S₂ (X₁.trans X) Vr

-----------------------------------------------
-- A repeatable term, run by each machine    --
-----------------------------------------------

/-- **A `recur` run by each machine alone**, over a polynomial functor (`FmapMode.alone`). -/
theorem recur_alone_closed {A B : Typ} {i} (hPoly : A.Polynomial) (hA : (μ A).Closed)
    (hB : B.Closed) {s₁ s₂ : Term} (Q P : Nat → World → Prop) : RecurSteps Q A B s₁ s₂ →
    (∀ {j W W'}, W.le W' → P j W → P j W') →
    (∀ {j W} {w₁ w₂ : MVal}, j ≤ i → Q j W → P j W → W.Wf j →
      VRelE A [SemTy.canon (μ A ⨂ B)] j W w₁ w₂ →
      Rel.alone (VRelE B []) j W (s₁.sub w₁.val) (s₂.sub w₂.val)) →
    ∀ {W} {c₁ c₂ : MVal}, Q i W → P i W → W.Wf i → VRel i (μ A) W c₁ c₂ →
      Rel.alone (VRelE B []) i W (Term.recur A B s₁ c₁.val) (Term.recur A B s₂ c₂.val) :=
  fun hS hPm HS =>
    fun hQ hP hW V => Rel.alone_iff.mpr (recur_mode_closed FmapMode.alone hPoly hA hB Q P
      (fun X h => hPm X.toLe h) (fun hQ _ => hS.typed (hQ trivial)) (fun _ => hS)
      (fun hj hQ hP hW Vw => Rel.alone_iff.mp (HS hj (hQ trivial) hP hW Vw)) (fun _ => hQ) hP hW V)

/-- What two evaluations of a repeatable term give as the function of `n` arguments: related
values at `0`; at `n + 1`, `λ`s whose bodies run alone to `RepeatableRel n`. -/
def RepeatableRel : Nat → Nat → Typ → World → MVal → MVal → Prop
  | 0, j, A, W, v₁, v₂ => VRel j A W v₁ v₂
  | n + 1, j, A, W, v₁, v₂ => ∃ A' B b₁ b₂, A = A' ⟶ B ∧ v₁ = MVal.lam b₁ ∧ v₂ = MVal.lam b₂ ∧
      ∀ W', W.le W' → W'.Wf j → ∀ a₁ a₂, VRel j A' W' a₁ a₂ →
        Rel.alone (RepeatableRel n · B) j W' (b₁.sub a₁.val) (b₂.sub a₂.val)

/-- **A repeatable term, run by each machine alone**, gives related values in a world that
pairs nothing new: its never-updated signals are linked without an island (`Heap.Static`). -/
theorem _root_.Term.Repeatable.rel {Δ t n} : t.Repeatable n →
    ∀ {Γ A}, (Γ ⊢[Δ] t ⦂ A) → Ctx.Closed Γ → ∀ {j W γ₁ γ₂}, W.Wf j → W.Over Δ →
      CRel j Γ W γ₁ γ₂ → Rel.alone (RepeatableRel n · A) j W (t.subs γ₁ 0) (t.subs γ₂ 0) := by
  intro h Γ A T hΓ j W γ₁ γ₂ hW hΔ C
  induction h generalizing Γ A j W γ₁ γ₂ with
  | var =>
      obtain ⟨_, _, V⟩ := value_rel (Term.var_subs_isMValue T) T hΓ hW hΔ C; exact .value hW V
  | unit =>
      obtain ⟨_, _, V⟩ := value_rel (fun _ _ => by exact .unit) T hΓ hW hΔ C; exact .value hW V
  | chan =>
      obtain ⟨_, _, V⟩ := value_rel (fun _ _ => by exact .chan) T hΓ hW hΔ C; exact .value hW V
  | never =>
      obtain ⟨_, _, V⟩ := value_rel (fun _ _ => by exact .never) T hΓ hW hΔ C; exact .value hW V
  | delay =>
      obtain ⟨_, _, V⟩ := value_rel (fun _ _ => by exact .delay) T hΓ hW hΔ C; exact .value hW V
  | lam0 =>
      obtain ⟨_, _, V⟩ := value_rel (fun _ _ => by exact .lam) T hΓ hW hΔ C; exact .value hW V
  | lam _ ih =>
      cases T with | lam hA' Tb =>
      refine .value (v₁ := MVal.lam _) (v₂ := MVal.lam _) hW
        ⟨_, _, _, _, rfl, rfl, rfl, fun W' hle hW' a₁ a₂ Va => ?_⟩
      obtain ⟨r₁, E₁, r₂, E₂, R₁, R₂, X, Vr⟩ :=
        ih Tb (hΓ.cons hA') hW' (hΔ.mono hle) (.cons Va (C.mono hle))
      refine ⟨r₁, E₁, r₂, E₂, ?_, ?_, X, Vr⟩
      · rwa [Term.sub, Term.subs_subs_closed C.closedL]
      · rwa [Term.sub, Term.subs_subs_closed C.closedR]
  | app _ _ ihs iht =>
      cases T with | app Ts Tt =>
      obtain ⟨f₁, F₁, f₂, F₂, Rf₁, Rf₂, X₁, Vf⟩ := ihs Ts hΓ hW hΔ C
      obtain ⟨A', B', b₁, b₂, hAB, rfl, rfl, Hf⟩ := Vf
      cases hAB
      obtain ⟨a₁, G₁, a₂, G₂, Ra₁, Ra₂, X₂, Va⟩ :=
        iht Tt hΓ X₁.wf (hΔ.mono X₁.toLe) (C.mono X₁.toLe)
      obtain ⟨r₁, H₁, r₂, H₂, Rr₁, Rr₂, X₃, Vr⟩ := Hf _ X₂.toLe X₂.wf a₁ a₂ Va
      exact ⟨r₁, H₁, r₂, H₂, .app Rf₁ Ra₁ Rr₁, .app Rf₂ Ra₂ Rr₂, X₁.trans (X₂.trans X₃), Vr⟩
  | case _ _ _ iht ih₁ ih₂ =>
      cases T with | case hA₁ hA₂ Tt Tb₁ Tb₂ =>
      obtain ⟨c₁, F₁, c₂, F₂, Rc₁, Rc₂, X₁, Vc⟩ := iht Tt hΓ hW hΔ C
      simp only [RepeatableRel] at Vc
      rcases VRel.sum_def.mp Vc with ⟨a₁, a₂, rfl, rfl, Va⟩ | ⟨a₁, a₂, rfl, rfl, Va⟩
      · obtain ⟨r₁, G₁, r₂, G₂, Rr₁, Rr₂, X₂, Vr⟩ :=
          ih₁ Tb₁ (hΓ.cons hA₁) X₁.wf (hΔ.mono X₁.toLe) (.cons Va (C.mono X₁.toLe))
        refine ⟨r₁, G₁, r₂, G₂, .case1 Rc₁ ?_, .case1 Rc₂ ?_, X₁.trans X₂, Vr⟩
        · rwa [Term.sub, Term.subs_subs_closed C.closedL]
        · rwa [Term.sub, Term.subs_subs_closed C.closedR]
      · obtain ⟨r₁, G₁, r₂, G₂, Rr₁, Rr₂, X₂, Vr⟩ :=
          ih₂ Tb₂ (hΓ.cons hA₂) X₁.wf (hΔ.mono X₁.toLe) (.cons Va (C.mono X₁.toLe))
        refine ⟨r₁, G₁, r₂, G₂, .case2 Rc₁ ?_, .case2 Rc₂ ?_, X₁.trans X₂, Vr⟩
        · rwa [Term.sub, Term.subs_subs_closed C.closedL]
        · rwa [Term.sub, Term.subs_subs_closed C.closedR]
  | fix _ ih =>
      cases T with | fix hA' Tb =>
      obtain ⟨p₁, p₂, Vd⟩ := delay_rel (.delay (.fix hA' Tb)) hΓ hW hΔ C
      obtain ⟨r₁, E₁, r₂, E₂, R₁, R₂, X, Vr⟩ := ih Tb (hΓ.cons (.delayA hA')) hW hΔ (.cons Vd C)
      simp only [Term.subs] at R₁ R₂
      refine ⟨r₁, E₁, r₂, E₂, .fix ?_, .fix ?_, X, Vr⟩
      · rwa [Term.sub, Term.subs_subs_closed C.closedL]
      · rwa [Term.sub, Term.subs_subs_closed C.closedR]
  | in1 _ ih =>
      cases T with | in1 _ Tt =>
      obtain ⟨a₁, F₁, a₂, F₂, R₁, R₂, X, V⟩ := ih Tt hΓ hW hΔ C
      simp only [RepeatableRel] at V
      exact ⟨_, F₁, _, F₂, .in1 R₁, .in1 R₂, X, VRel.in1 V⟩
  | in2 _ ih =>
      cases T with | in2 _ Tt =>
      obtain ⟨a₁, F₁, a₂, F₂, R₁, R₂, X, V⟩ := ih Tt hΓ hW hΔ C
      simp only [RepeatableRel] at V
      exact ⟨_, F₁, _, F₂, .in2 R₁, .in2 R₂, X, VRel.in2 V⟩
  | cons _ ih =>
      cases T with | cons hF Tt =>
      obtain ⟨a₁, F₁, a₂, F₂, R₁, R₂, X, V⟩ := ih Tt hΓ hW hΔ C
      simp only [RepeatableRel] at V
      exact ⟨_, F₁, _, F₂, .cons R₁, .cons R₂, X, VRel.cons hF V⟩
  | pair _ _ ihs iht =>
      cases T with | pair Ts Tt =>
      obtain ⟨a₁, F₁, a₂, F₂, Ra₁, Ra₂, X₁, Va⟩ := ihs Ts hΓ hW hΔ C
      obtain ⟨b₁, G₁, b₂, G₂, Rb₁, Rb₂, X₂, Vb⟩ :=
        iht Tt hΓ X₁.wf (hΔ.mono X₁.toLe) (C.mono X₁.toLe)
      simp only [RepeatableRel] at Va Vb
      exact ⟨_, G₁, _, G₂, .pair Ra₁ Rb₁, .pair Ra₂ Rb₂, X₁.trans X₂,
        VRel.pair (Va.mono X₂.toLe) Vb⟩
  | select _ _ ihs iht =>
      cases T with | select hA₁ hB₁ Ts Tt =>
      obtain ⟨a₁, F₁, a₂, F₂, Ra₁, Ra₂, X₁, Va⟩ := ihs Ts hΓ hW hΔ C
      obtain ⟨b₁, G₁, b₂, G₂, Rb₁, Rb₂, X₂, Vb⟩ :=
        iht Tt hΓ X₁.wf (hΔ.mono X₁.toLe) (C.mono X₁.toLe)
      simp only [RepeatableRel] at Va Vb
      exact ⟨_, G₁, _, G₂, .select Ra₁ Rb₁, .select Ra₂ Rb₂, X₁.trans X₂,
        VRel.select hA₁ hB₁ (Va.mono X₂.toLe) Vb⟩
  | appE _ _ ihs iht =>
      cases T with | appE Ts Tt =>
      obtain ⟨f₁, F₁, f₂, F₂, Rf₁, Rf₂, X₁, Vf⟩ := ihs Ts hΓ hW hΔ C
      obtain ⟨a₁, G₁, a₂, G₂, Ra₁, Ra₂, X₂, Va⟩ :=
        iht Tt hΓ X₁.wf (hΔ.mono X₁.toLe) (C.mono X₁.toLe)
      simp only [RepeatableRel] at Vf Va
      replace Vf := Vf.mono X₂.toLe
      obtain ⟨_, _, rfl, rfl, -⟩ := Vf.delayA_wf
      exact ⟨_, G₁, _, G₂, .appE Rf₁ Ra₁, .appE Rf₂ Ra₂, X₁.trans X₂, VRel.appE Vf Va⟩
  | appA _ _ ihs iht =>
      cases T with | appA Ts Tt =>
      obtain ⟨f₁, F₁, f₂, F₂, Rf₁, Rf₂, X₁, Vf⟩ := ihs Ts hΓ hW hΔ C
      obtain ⟨a₁, G₁, a₂, G₂, Ra₁, Ra₂, X₂, Va⟩ :=
        iht Tt hΓ X₁.wf (hΔ.mono X₁.toLe) (C.mono X₁.toLe)
      simp only [RepeatableRel] at Vf Va
      replace Vf := Vf.mono X₂.toLe
      obtain ⟨_, _, rfl, rfl, -⟩ := Vf.delayA_wf
      obtain ⟨_, _, rfl, rfl, -⟩ := Va.delayA_wf
      exact ⟨_, G₁, _, G₂, .appA Rf₁ Ra₁, .appA Rf₂ Ra₂, X₁.trans X₂, VRel.appA Vf Va⟩
  | wait _ ih =>
      cases T with | wait Tt =>
      obtain ⟨r₁, F₁, r₂, F₂, R₁, R₂, X, V⟩ := ih Tt hΓ hW hΔ C
      simp only [RepeatableRel] at V
      obtain ⟨κ₁, κ₂, h₁, h₂, hb, hκ₁, hκ₂⟩ := VRel.chan_def.mp V
      obtain rfl : r₁ = MVal.chan κ₁ := Subtype.ext h₁
      obtain rfl : r₂ = MVal.chan κ₂ := Subtype.ext h₂
      exact ⟨_, F₁, _, F₂, .wait R₁, .wait R₂, X,
        VRel.wait (reflBelow _) hb hκ₁ hκ₂⟩
  | tail _ ih =>
      cases T with | tail Tt =>
      obtain ⟨r₁, F₁, r₂, F₂, R₁, R₂, X, V⟩ := ih Tt hΓ hW hΔ C
      simp only [RepeatableRel] at V
      obtain ⟨l₁, l₂, -, -, rfl, rfl, -⟩ := VRel.sig_def.mp V
      exact ⟨_, F₁, _, F₂, .tail R₁, .tail R₂, X, VRel.tail_loc V⟩
  | watch _ ih =>
      cases T with | watch Tt =>
      obtain ⟨r₁, F₁, r₂, F₂, R₁, R₂, X, V⟩ := ih Tt hΓ hW hΔ C
      simp only [RepeatableRel] at V
      obtain ⟨l₁, l₂, -, -, rfl, rfl, -⟩ := VRel.sig_def.mp V
      exact ⟨_, F₁, _, F₂, .watch R₁, .watch R₂, X, VRel.watch_loc V⟩
  | head _ ih =>
      cases T with | head Tt =>
      obtain ⟨r₁, F₁, r₂, F₂, R₁, R₂, X, V⟩ := ih Tt hΓ hW hΔ C
      simp only [RepeatableRel] at V
      obtain ⟨l₁, l₂, s₁, s₂, rfl, rfl, hl₁, hl₂, -, -, Vhd, -⟩ := VRel.sig_def.mp V
      exact ⟨_, F₁, _, F₂, .head R₁ hl₁, .head R₂ hl₂, X, Vhd⟩
  | pr1 _ ih =>
      cases T with | pr1 Tt =>
      obtain ⟨r₁, F₁, r₂, F₂, R₁, R₂, X, V⟩ := ih Tt hΓ hW hΔ C
      simp only [RepeatableRel] at V
      obtain ⟨a₁, a₂, b₁, b₂, rfl, rfl, Va, -⟩ := VRel.prod_def.mp V
      exact ⟨_, F₁, _, F₂, .pr1 R₁, .pr1 R₂, X, Va⟩
  | pr2 _ ih =>
      cases T with | pr2 Tt =>
      obtain ⟨r₁, F₁, r₂, F₂, R₁, R₂, X, V⟩ := ih Tt hΓ hW hΔ C
      simp only [RepeatableRel] at V
      obtain ⟨a₁, a₂, b₁, b₂, rfl, rfl, -, Vb⟩ := VRel.prod_def.mp V
      exact ⟨_, F₁, _, F₂, .pr2 R₁, .pr2 R₂, X, Vb⟩
  | @sig s A' _ ih =>
      -- the two `s :: never` are linked without an island
      cases T with | sig Ts Tn =>
      cases Tn with | never hS =>
      cases hS with | sig hA' =>
      obtain ⟨h₁, F₁, h₂, F₂, R₁, R₂, X₁, V⟩ := ih Ts hΓ hW hΔ C
      simp only [RepeatableRel] at V
      have S₁ : (Term.sig A' h₁.val Term.never, F₁) ⇓ (MVal.loc F₁.store.alloc,
          F₁.store.insert F₁.store.alloc ⟨A', h₁, false, MVal.never⟩ F₁.store.alloc_fresh ⧸
            F₁.chans) :=
        .sig (.value h₁.property) (.value IsMValue.never)
      have S₂ : (Term.sig A' h₂.val Term.never, F₂) ⇓ (MVal.loc F₂.store.alloc,
          F₂.store.insert F₂.store.alloc ⟨A', h₂, false, MVal.never⟩ F₂.store.alloc_fresh ⧸
            F₂.chans) :=
        .sig (.value h₂.property) (.value IsMValue.never)
      have Y₁ := World.Ext.onlyL X₁.wf (.sig (V.typed hA').1 (.never (.sig hA'))) S₁
      have Y₂ := World.Ext.onlyR Y₁.wf (.sig (V.typed hA').2 (.never (.sig hA'))) S₂
      have lk₁ := Store.lookup_insert F₁.store.alloc (⟨A', h₁, false, MVal.never⟩ : Sig) F₁.store
        F₁.store.alloc_fresh
      have lk₂ := Store.lookup_insert F₂.store.alloc (⟨A', h₂, false, MVal.never⟩ : Sig) F₂.store
        F₂.store.alloc_fresh
      refine ⟨_, _, _, _, .sig R₁ (.value IsMValue.never), .sig R₂ (.value IsMValue.never),
        X₁.trans (Y₁.trans Y₂), ?_⟩
      exact VRel.sig_def.mpr ⟨_, _, _, _, rfl, rfl, lk₁, lk₂, rfl, rfl,
        V.mono (Y₁.toLe.trans Y₂.toLe),
        .inr ⟨⟨_, _, .refl _, lk₁, rfl⟩, ⟨_, _, .refl _, lk₂, rfl⟩⟩⟩
  | @recur s t F B hPoly _ _ ihs iht =>
      cases T with | recur hF hB Ts Tt =>
      obtain ⟨c₁, F₁, c₂, F₂, Rc₁, Rc₂, X₁, Vc⟩ := iht Tt hΓ hW hΔ C
      simp only [RepeatableRel] at Vc
      have hΓ' : Ctx.Closed (F.sub (μ F ⨂ B) :: Γ) :=
        hΓ.cons (Typ.Wf.sub (hF.mu_body.mono (by omega)) (Typ.Wf.prod hF hB))
      obtain ⟨r₁, G₁, r₂, G₂, S₁, S₂, X₂, Vr⟩ :=
        recur_alone_closed (i := j) hPoly hF hB _ (fun j' W' => CRel j' Γ W' γ₁ γ₂ ∧ W'.Over Δ)
          (LogEq.recur_steps hF hB hΓ (.refl Ts) (reflexivity j Ts hΓ'))
          (fun h ⟨C', hΔ'⟩ => ⟨C'.mono h, hΔ'.mono h⟩)
          (fun {j' W' w₁ w₂} _ _ ⟨C', hΔ'⟩ hW' Vw => by
            have Vw' : VRel j' (F.sub (μ F ⨂ B)) W' w₁ w₂ :=
              VRelE.sub_le (ρ := []) hF.mu_body (Typ.Wf.prod hF hB) Vw
            obtain ⟨r₁, E₁, r₂, E₂, R₁, R₂, X, V⟩ := ihs Ts hΓ' hW' hΔ' (.cons Vw' C')
            refine ⟨r₁, E₁, r₂, E₂, ?_, ?_, X, V⟩
            · rwa [Term.sub, Term.subs_subs_closed C'.closedL]
            · rwa [Term.sub, Term.subs_subs_closed C'.closedR])
          ⟨le_rfl, C.mono X₁.toLe, hΔ.mono X₁.toLe⟩ ⟨C.mono X₁.toLe, hΔ.mono X₁.toLe⟩ X₁.wf Vc
      exact ⟨r₁, G₁, r₂, G₂, Eval.recur_of_value Rc₁ S₁, Eval.recur_of_value Rc₂ S₂,
        X₁.trans X₂, Vr⟩

----------------------------------------
-- β at an argument run alone         --
----------------------------------------

/-- The entry for a data or repeatable argument: `u₂` evaluates on the right alone, in every
future world, to a value related to `v₁`. -/
def LazyD (j : Nat) (A : Typ) (W : World) (v₁ : MVal) (u₂ : Term) : Prop :=
  (⊢[W.Δ₁, W.ε₁.now.type] v₁.val ⦂ A) ∧ (⊢[W.Δ₂, W.ε₂.now.type] u₂ ⦂ A) ∧
  ∀ W', W.le W' → W'.Wf j → Rel.runR (VRel · A) j W' v₁ u₂

lemma LazyD.entry : LazyEntry LazyD where
  mono L h := ⟨hasTypeL_mono h L.1, hasTypeR_mono h L.2.1,
    fun W'' h' hW'' => L.2.2 W'' (h.trans h') hW''⟩
  typedL L := L.1
  typedR L := L.2.1
  use L hW := (L.2.2 _ (World.le.refl _) hW).toTRel

/-- **β at an argument each machine runs alone** to related values, its variable used now,
any number of times. -/
theorem LogEq.beta_alone {Δ Γ i A B b u} (hA : A.Closed) (hΓ : Ctx.Closed Γ)
    (Tb : (A :: Γ) ⊢[Δ] b ⦂ B) (Tu : Γ ⊢[Δ] u ⦂ A) (hN : b.NowOnly 0)
    (run : ∀ {j W γ₁ γ₂}, W.Wf j → W.Over Δ → CRel j Γ W γ₁ γ₂ →
      Rel.alone (VRel · A) j W (u.subs γ₁ 0) (u.subs γ₂ 0)) :
    LogEq Δ Γ i (Term.app (Term.lam b) u) (b.inst 0 u) B := by
  intro j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨v₁, E₁, v₀, E₀, R₁, -, -, V₀⟩ := run hW hΔ C
  have X₁ := World.Ext.onlyL hW (C.subsL hΓ hΔ Tu) R₁
  have L : LazyD j A (W.onlyL E₁) v₁ (u.subs γ₂ 0) := by
    refine ⟨(V₀.typed hA).1, hasTypeR_mono X₁.toLe (C.subsR hΓ hΔ Tu), fun W' hle hW' => ?_⟩
    -- the left before evaluating the argument, against the right at the use
    have XH : World.Ext j W (W.onlyR W'.ε₂) :=
      World.Ext.onlyR_of' hW hle.now₂ hle.chans₂ hW'.env₂
    obtain ⟨v₁', E₁', v₂, E₂, R₁', R₂, -, V⟩ := run XH.wf (hΔ.mono XH.toLe) (C.mono XH.toLe)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Eval.determ R₁ R₁')
    have hle' : (((W.onlyR W'.ε₂).onlyL E₁).onlyR E₂).le (W'.onlyR E₂) :=
      ⟨hle.now₁, AList.refl _, hle.chans₁, AList.refl _, hle.bij, hle.isl⟩
    exact ⟨v₂, E₂, R₂, World.Ext.onlyR hW' (hasTypeR_mono hle (hasTypeR_mono X₁.toLe
      (C.subsR hΓ hΔ Tu))) R₂, V.mono hle'⟩
  exact LogEq.beta_entry LazyD.entry (W₁ := W.onlyL E₁) hA hΓ Tb Tu hN hΔ C R₁ rfl X₁ L

/-- **β at an argument of a value type**, its variable used now, any number of times. -/
theorem LogEq.beta_value {Δ Γ i A B b u} : A.Closed → Ctx.Closed Γ → (A :: Γ) ⊢[Δ] b ⦂ B →
    Γ ⊢[Δ] u ⦂ A → A.IsValueType → b.NowOnly 0 → LogEq Δ Γ i (Term.app (Term.lam b) u) (b.inst 0 u) B := by
  intro hA hΓ Tb Tu hD hN
  refine LogEq.beta_alone hA hΓ Tb Tu hN fun hW hΔ C => ?_
  obtain ⟨v₁, v₂, W₁, R₁, R₂, -, V⟩ := run_refl Tu hΓ hW hΔ C
  have X₁ := World.Ext.onlyL hW (C.subsL hΓ hΔ Tu) R₁
  exact ⟨v₁, W₁.ε₁, v₂, W₁.ε₂, R₁, R₂, X₁.trans (World.Ext.onlyR X₁.wf
    (hasTypeR_mono X₁.toLe (C.subsR hΓ hΔ Tu)) R₂), VRel.data_any hD V⟩

/-- **β at a repeatable argument**, its variable used now, any number of times. -/
theorem LogEq.beta_repeatable {Δ Γ i A B b u} : A.Closed → Ctx.Closed Γ → (A :: Γ) ⊢[Δ] b ⦂ B →
    Γ ⊢[Δ] u ⦂ A → u.Repeatable 0 → b.NowOnly 0 →
    LogEq Δ Γ i (Term.app (Term.lam b) u) (b.inst 0 u) B :=
  fun hA hΓ Tb Tu hR hN => LogEq.beta_alone hA hΓ Tb Tu hN (fun hW hΔ C => hR.rel Tu hΓ hW hΔ C)

end Equality
