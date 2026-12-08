import Rizzo.Equality.Laws

/-!
β at an argument used at most once (`Term.Affine`), and recomputing the input of a
test of a value type. The left evaluates the argument first and stays ahead (`Ahead`)
until the right evaluates it at the use of the variable, where the two allocations are
joined (`World.Ext.cross`); so the fundamental property is reproved (`Ahead.fund`).
-/

open Typ Term

namespace Equality

------------------------------------------
-- Terms that do not mention a variable --
------------------------------------------

/-- A term not mentioning the variable `|Γ₁|` is related to itself whatever closed
terms stand for that variable. -/
lemma TRel.of_noVar {Δ Γ₁ A Γ₂ t B} (T : (Γ₁ ++ A :: Γ₂) ⊢[Δ] t ⦂ B) (hV : t.NoVar Γ₁.length)
    (hΓ : Ctx.Closed (Γ₁ ++ A :: Γ₂)) {j W δ₁ δ₂ η₁ η₂} {w₁ w₂ : Term} : W.Wf j → W.Over Δ →
    CRel j Γ₁ W δ₁ δ₂ → CRel j Γ₂ W η₁ η₂ → w₁.Closed → w₂.Closed →
    TRel j B W (t.subs (δ₁ ++ w₁ :: η₁) 0) (t.subs (δ₂ ++ w₂ :: η₂) 0) := by
  intro hW hΔ Cδ Cη hw₁ hw₂
  have hC : t.ClosedAt (Γ₁.length + Γ₂.length + 1) := by
    have := T.closedAt
    simp only [List.length_append, List.length_cons] at this
    exact this.mono (by omega)
  have e₁ : t.subs (δ₁ ++ w₁ :: η₁) 0 = (t.inst Γ₁.length Term.unit).subs (δ₁ ++ η₁) 0 := by
    rw [← Cδ.length] at hV hC ⊢
    rw [← Cη.length] at hC
    exact Term.NoVar.subs_strengthen Cη.closedL hw₁ hC hV
  have e₂ : t.subs (δ₂ ++ w₂ :: η₂) 0 = (t.inst Γ₁.length Term.unit).subs (δ₂ ++ η₂) 0 := by
    rw [← Cδ.lengthR] at hV hC ⊢
    rw [← Cη.lengthR] at hC
    exact Term.NoVar.subs_strengthen Cη.closedR hw₂ hC hV
  rw [e₁, e₂]
  exact reflexivity j (HasType.strengthen (u := Term.unit) T hV) (Ctx.Closed.drop_mid hΓ) j
    le_rfl W hW hΔ _ _ (Cδ.append Cη)

/-- `LogEq.recur_steps` for a `recur` step not mentioning the variable `|Γ₁|`. -/
lemma LogEq.recur_steps_noVar {Δ Γ₁ A Γ₂ s F B} (hF : (μ F).Closed) (hB : B.Closed)
    (hΓ : Ctx.Closed (Γ₁ ++ A :: Γ₂)) (Ts : (F.sub (μ F ⨂ B) :: (Γ₁ ++ A :: Γ₂)) ⊢[Δ] s ⦂ B)
    (hV : s.NoVar (Γ₁.length + 1)) {j W δ₁ δ₂ η₁ η₂} {w₁ w₂ : Term} : W.Over Δ → CRel j Γ₁ W δ₁ δ₂ →
    CRel j Γ₂ W η₁ η₂ → w₁.Closed → w₂.Closed →
    ∃ Q : Nat → World → Prop, Q j W ∧
      RecurSteps Q F B (s.subs (δ₁ ++ w₁ :: η₁) 1) (s.subs (δ₂ ++ w₂ :: η₂) 1) := by
  intro hΔ Cδ Cη hw₁ hw₂
  have hX := Typ.Wf.sub (hF.mu_body.mono (by omega)) (Typ.Wf.prod hF hB)
  have Ts' := HasType.strengthen (Γ₁ := _ :: Γ₁) (u := Term.unit) Ts hV
  have hc' : Ctx.Closed ((_ :: Γ₁) ++ Γ₂) := Ctx.Closed.cons hX (Ctx.Closed.drop_mid hΓ)
  have hCs := Ts.closedAt
  simp only [List.length_cons, List.length_append] at hCs
  have e₁ := Term.NoVar.subs_strengthen_at (j := 1) (δ := δ₁) (η := η₁) (w := w₁)
    Cη.closedL hw₁
    (by rw [Cδ.length, Cη.length]; exact hCs.mono (by omega))
    (by rw [Cδ.length, show 1 + Γ₁.length = Γ₁.length + 1 by omega]; exact hV)
  have e₂ := Term.NoVar.subs_strengthen_at (j := 1) (δ := δ₂) (η := η₂) (w := w₂)
    Cη.closedR hw₂
    (by rw [Cδ.lengthR, Cη.lengthR]; exact hCs.mono (by omega))
    (by rw [Cδ.lengthR, show 1 + Γ₁.length = Γ₁.length + 1 by omega]; exact hV)
  rw [Cδ.length, show 1 + Γ₁.length = Γ₁.length + 1 by omega] at e₁
  rw [Cδ.lengthR, show 1 + Γ₁.length = Γ₁.length + 1 by omega] at e₂
  rw [e₁, e₂]
  exact ⟨_, ⟨le_rfl, Cδ.append Cη, hΔ⟩,
    LogEq.recur_steps hF hB (Ctx.Closed.drop_mid hΓ) (.refl Ts') (reflexivity j Ts' hc')⟩

-------------------------------
-- The left machine is ahead --
-------------------------------

/-- The two terms run from `W` to related values, in a future world of `W` that is a
result of `P₀`. -/
def RunsFrom (j : Nat) (B : Typ) (P₀ W : World) (s₁ s₂ : Term) : Prop :=
  ∃ (r₁ r₂ : MVal) (J : World),
    (s₁, W.ε₁) ⇓ (r₁, J.ε₁) ∧ (s₂, W.ε₂) ⇓ (r₂, J.ε₂) ∧
    W.le J ∧ World.Ext j P₀ J ∧ VRel j B J r₁ r₂

lemma TRel.runsFrom {j B P₀ W s₁ s₂} : TRel j B W s₁ s₂ → World.Ext j P₀ W →
    RunsFrom j B P₀ W s₁ s₂ := by
  intro h X
  obtain ⟨r₁, r₂, J, R₁, R₂, X', V⟩ := h.elim
  exact ⟨r₁, r₂, J, R₁, R₂, X'.toLe, X.trans X', V⟩

/-- **The left machine is ahead by the argument.** In `P₀` the left alone evaluated
`u` to `v₁`; since then both moved on together to `W`, a result of `P₀.onlyL`, so
the left's allocations for `u` are unpaired. The right reached `W` by allocation
alone (`right`). -/
structure Ahead (Δ : ChanCtx) (Γ₂ : Ctx) (A : Typ) (u : Term) (j : Nat) (P₀ : World)
    (η₁ η₂ : List Term) (v₁ : MVal) (W : World) : Prop where
  closed : Ctx.Closed Γ₂
  typed : Γ₂ ⊢[Δ] u ⦂ A
  wf : P₀.Wf j
  over : P₀.Over Δ
  rel : CRel j Γ₂ P₀ η₁ η₂
  run : ∃ E₁ : Env, (u.subs η₁ 0, P₀.ε₁) ⇓ (v₁, E₁) ∧ World.Ext j (P₀.onlyL E₁) W
  right : P₀.ε₂.le W.ε₂

namespace Ahead

variable {Δ Γ₂ A u j P₀ η₁ η₂} {v₁ : MVal} {W}

lemma ext : Ahead Δ Γ₂ A u j P₀ η₁ η₂ v₁ W → World.Ext j P₀ W := by
  intro S
  obtain ⟨E₁, Ru, X⟩ := S.run
  exact (World.Ext.onlyL S.wf (S.rel.subsL S.closed S.over S.typed) Ru).trans X

lemma wfW : Ahead Δ Γ₂ A u j P₀ η₁ η₂ v₁ W → W.Wf j := fun S => S.ext.wf

lemma overW : Ahead Δ Γ₂ A u j P₀ η₁ η₂ v₁ W → W.Over Δ := fun S => S.over.mono S.ext.toLe

lemma relW : Ahead Δ Γ₂ A u j P₀ η₁ η₂ v₁ W → CRel j Γ₂ W η₁ η₂ := fun S => S.rel.mono S.ext.toLe

lemma typedL : Ahead Δ Γ₂ A u j P₀ η₁ η₂ v₁ W → ⊢[W.Δ₁, W.ε₁.now.type] v₁.val ⦂ A := by
  intro S
  obtain ⟨E₁, Ru, X⟩ := S.run
  exact hasTypeL_mono (W := P₀.onlyL E₁) X.toLe
    (Eval.preserve ⟨S.rel.subsL S.closed S.over S.typed, S.wf.nowL⟩ Ru).term

lemma typedR : Ahead Δ Γ₂ A u j P₀ η₁ η₂ v₁ W → ⊢[W.Δ₂, W.ε₂.now.type] u.subs η₂ 0 ⦂ A :=
  fun S => S.relW.subsR S.closed S.overW S.typed

lemma closedL : Ahead Δ Γ₂ A u j P₀ η₁ η₂ v₁ W → v₁.val.Closed := fun S => S.typedL.closedAt

lemma closedR : Ahead Δ Γ₂ A u j P₀ η₁ η₂ v₁ W → (u.subs η₂ 0).Closed := fun S => S.typedR.closedAt

lemma substL {Γ₁ δ₁ δ₂} : Ahead Δ Γ₂ A u j P₀ η₁ η₂ v₁ W → Ctx.Closed (Γ₁ ++ A :: Γ₂) →
    CRel j Γ₁ W δ₁ δ₂ → ⊢C[W.Δ₁, W.ε₁.now.type] (δ₁ ++ v₁.val :: η₁) ⦂ (Γ₁ ++ A :: Γ₂) :=
  fun S hc Cδ => (Cδ.typedL (Ctx.Closed.left hc)).append (.cons S.typedL (S.relW.typedL S.closed))

lemma substR {Γ₁ δ₁ δ₂} : Ahead Δ Γ₂ A u j P₀ η₁ η₂ v₁ W → Ctx.Closed (Γ₁ ++ A :: Γ₂) →
    CRel j Γ₁ W δ₁ δ₂ → ⊢C[W.Δ₂, W.ε₂.now.type] (δ₂ ++ u.subs η₂ 0 :: η₂) ⦂ (Γ₁ ++ A :: Γ₂) :=
  fun S hc Cδ => (Cδ.typedR (Ctx.Closed.left hc)).append (.cons S.typedR (S.relW.typedR S.closed))

lemma step {J : World} : Ahead Δ Γ₂ A u j P₀ η₁ η₂ v₁ W → World.Ext j W J → W.ε₂.le J.ε₂ →
    Ahead Δ Γ₂ A u j P₀ η₁ η₂ v₁ J := by
  intro S X h
  obtain ⟨E₁, Ru, X₀⟩ := S.run
  exact ⟨S.closed, S.typed, S.wf, S.over, S.rel, ⟨E₁, Ru, X₀.trans X⟩, S.right.trans h⟩

/-- **The variable is used**: the right evaluates the argument now. Reflexivity in
`P₀.onlyR W.ε₂` (the left's run being the one made, by determinism) joined with `W`
(`World.Ext.cross`) relates the values, in a result of `P₀` but not of `W`. -/
lemma use : Ahead Δ Γ₂ A u j P₀ η₁ η₂ v₁ W → RunsFrom j A P₀ W v₁.val (u.subs η₂ 0) := by
  intro S
  obtain ⟨E₁, Ru, X⟩ := S.run
  have XH : World.Ext j P₀ (P₀.onlyR W.ε₂) := World.Ext.onlyR_of S.wf S.right S.wfW.env₂
  obtain ⟨v₁', v₂, Wu, R₁, R₂, Xu, V⟩ :=
    run_refl S.typed S.closed XH.wf (S.over.mono XH.toLe) (S.rel.mono XH.toLe)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Eval.determ Ru R₁)
  obtain ⟨J, eJ₁, eJ₂, hAJ, hWJ, XJ⟩ := World.Ext.cross (P := P₀) (A := Wu) (B := W) Xu X
  refine ⟨v₁, v₂, J, ?_, ?_, hWJ, XJ, V.mono hAJ⟩
  · rw [eJ₁]; exact .value v₁.property
  · rw [eJ₂]; exact R₂

lemma of_noVar {Γ₁ t B δ₁ δ₂} : Ahead Δ Γ₂ A u j P₀ η₁ η₂ v₁ W → (Γ₁ ++ A :: Γ₂) ⊢[Δ] t ⦂ B →
    t.NoVar Γ₁.length → Ctx.Closed (Γ₁ ++ A :: Γ₂) → CRel j Γ₁ W δ₁ δ₂ →
    RunsFrom j B P₀ W (t.subs (δ₁ ++ v₁.val :: η₁) 0) (t.subs (δ₂ ++ u.subs η₂ 0 :: η₂) 0) :=
  fun S T hV hc Cδ =>
    (TRel.of_noVar T hV hc S.wfW S.overW Cδ S.relW S.closedL S.closedR).runsFrom S.ext

/-- **Two subterms evaluated in sequence**, only one of which may use the variable. -/
lemma seq {Γ₁ s t B₁ B₂ δ₁ δ₂} (S : Ahead Δ Γ₂ A u j P₀ η₁ η₂ v₁ W)
    (hc : Ctx.Closed (Γ₁ ++ A :: Γ₂)) (Ts : (Γ₁ ++ A :: Γ₂) ⊢[Δ] s ⦂ B₁)
    (Tt : (Γ₁ ++ A :: Γ₂) ⊢[Δ] t ⦂ B₂)
    (hN : (s.Affine Γ₁.length ∧ t.NoVar Γ₁.length) ∨ (s.NoVar Γ₁.length ∧ t.Affine Γ₁.length))
    (ihs : s.Affine Γ₁.length → ∀ W δ₁ δ₂, Ahead Δ Γ₂ A u j P₀ η₁ η₂ v₁ W →
      CRel j Γ₁ W δ₁ δ₂ →
      RunsFrom j B₁ P₀ W (s.subs (δ₁ ++ v₁.val :: η₁) 0) (s.subs (δ₂ ++ u.subs η₂ 0 :: η₂) 0))
    (iht : t.Affine Γ₁.length → ∀ W δ₁ δ₂, Ahead Δ Γ₂ A u j P₀ η₁ η₂ v₁ W →
      CRel j Γ₁ W δ₁ δ₂ →
      RunsFrom j B₂ P₀ W (t.subs (δ₁ ++ v₁.val :: η₁) 0) (t.subs (δ₂ ++ u.subs η₂ 0 :: η₂) 0))
    (Cδ : CRel j Γ₁ W δ₁ δ₂) :
    ∃ (a₁ a₂ b₁ b₂ : MVal) (J₁ J₂ : World),
      (s.subs (δ₁ ++ v₁.val :: η₁) 0, W.ε₁) ⇓ (a₁, J₁.ε₁) ∧
      (t.subs (δ₁ ++ v₁.val :: η₁) 0, J₁.ε₁) ⇓ (b₁, J₂.ε₁) ∧
      (s.subs (δ₂ ++ u.subs η₂ 0 :: η₂) 0, W.ε₂) ⇓ (a₂, J₁.ε₂) ∧
      (t.subs (δ₂ ++ u.subs η₂ 0 :: η₂) 0, J₁.ε₂) ⇓ (b₂, J₂.ε₂) ∧
      W.le J₂ ∧ World.Ext j P₀ J₂ ∧ VRel j B₁ J₂ a₁ a₂ ∧ VRel j B₂ J₂ b₁ b₂ := by
  rcases hN with ⟨hs, ht⟩ | ⟨hs, ht⟩
  · obtain ⟨a₁, a₂, J₁, Ra₁, Ra₂, hle₁, X₁, Va⟩ := ihs hs W δ₁ δ₂ S Cδ
    obtain ⟨b₁, b₂, J₂, Rb₁, Rb₂, X₂, Vb⟩ :=
      (TRel.of_noVar Tt ht hc X₁.wf (S.over.mono X₁.toLe) (Cδ.mono hle₁) (S.rel.mono X₁.toLe)
        S.closedL S.closedR).elim
    exact ⟨a₁, a₂, b₁, b₂, J₁, J₂, Ra₁, Rb₁, Ra₂, Rb₂, hle₁.trans X₂.toLe, X₁.trans X₂,
      Va.mono X₂.toLe, Vb⟩
  · obtain ⟨a₁, a₂, J₁, Ra₁, Ra₂, X₁, Va⟩ :=
      (TRel.of_noVar Ts hs hc S.wfW S.overW Cδ S.relW S.closedL S.closedR).elim
    obtain ⟨b₁, b₂, J₂, Rb₁, Rb₂, hle₂, X₂, Vb⟩ :=
      iht ht J₁ δ₁ δ₂ (S.step X₁ Ra₂.incr) (Cδ.mono X₁.toLe)
    exact ⟨a₁, a₂, b₁, b₂, J₁, J₂, Ra₁, Rb₁, Ra₂, Rb₂, X₁.toLe.trans hle₂, X₂,
      Va.mono hle₂, Vb⟩

/-- **The fundamental property with the left ahead**, for a term using the variable
`|Γ₁|` at most once, now: the left substitutes the argument's value, the right the
argument. By `Term.letInduction`, since a `let` body is evaluated now. -/
theorem fund :
    ∀ {Γ₁ t B}, ((Γ₁ ++ A :: Γ₂) ⊢[Δ] t ⦂ B) → t.Affine Γ₁.length →
      Ctx.Closed (Γ₁ ++ A :: Γ₂) → ∀ {W δ₁ δ₂}, Ahead Δ Γ₂ A u j P₀ η₁ η₂ v₁ W →
        CRel j Γ₁ W δ₁ δ₂ →
        RunsFrom j B P₀ W (t.subs (δ₁ ++ v₁.val :: η₁) 0)
          (t.subs (δ₂ ++ u.subs η₂ 0 :: η₂) 0) := by
  have hrefl := reflBelow j
  intro Γ₁ t B T hN hc W δ₁ δ₂ S Cδ
  induction t using Term.letInduction generalizing Γ₁ B W δ₁ δ₂ with
  | unit => exact S.of_noVar T (Usage.le_refl _) hc Cδ
  | var x =>
      cases T with | var h =>
      by_cases hx : x = Γ₁.length
      · subst hx
        rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero] at h
        cases h
        rw [Term.subs_var_zero (t := v₁.val) (by simp [Cδ.length]),
          Term.subs_var_zero (t := u.subs η₂ 0) (by simp [Cδ.lengthR])]
        exact S.use
      · exact S.of_noVar (.var h) (Term.noVar_var.mpr hx) hc Cδ
  | loc => cases T with | loc h => simp at h
  | chan => exact S.of_noVar T (Usage.le_refl _) hc Cδ
  | newchan => exact S.of_noVar T (Usage.le_refl _) hc Cδ
  | never => exact S.of_noVar T (Usage.le_refl _) hc Cδ
  -- what may run later does not use the variable
  | lam => exact S.of_noVar T (Usage.later_le_zero_of_le_one hN) hc Cδ
  | fix => exact S.of_noVar T (Usage.later_le_zero_of_le_one hN) hc Cδ
  | delay => exact S.of_noVar T (Usage.later_le_zero_of_le_one hN) hc Cδ
  | cons _ _ ih =>
      cases T with | cons hA' Tt =>
      obtain ⟨r₁, r₂, J, R₁, R₂, hle, X, V⟩ := ih Tt hN hc S Cδ
      exact ⟨MVal.cons _ r₁, MVal.cons _ r₂, J, .cons R₁, .cons R₂, hle, X, VRel.cons hA' V⟩
  | in1 _ ih =>
      cases T with | in1 _ Tt =>
      obtain ⟨r₁, r₂, J, R₁, R₂, hle, X, V⟩ := ih Tt hN hc S Cδ
      exact ⟨MVal.in1 r₁, MVal.in1 r₂, J, .in1 R₁, .in1 R₂, hle, X, V.in1⟩
  | in2 _ ih =>
      cases T with | in2 _ Tt =>
      obtain ⟨r₁, r₂, J, R₁, R₂, hle, X, V⟩ := ih Tt hN hc S Cδ
      exact ⟨MVal.in2 r₁, MVal.in2 r₂, J, .in2 R₁, .in2 R₂, hle, X, V.in2⟩
  | pr1 _ ih =>
      cases T with | pr1 Tt =>
      obtain ⟨r₁, r₂, J, R₁, R₂, hle, X, V⟩ := ih Tt hN hc S Cδ
      obtain ⟨a₁, a₂, b₁, b₂, rfl, rfl, Va, -⟩ := VRel.prod_def.mp V
      exact ⟨a₁, a₂, J, .pr1 R₁, .pr1 R₂, hle, X, Va⟩
  | pr2 _ ih =>
      cases T with | pr2 Tt =>
      obtain ⟨r₁, r₂, J, R₁, R₂, hle, X, V⟩ := ih Tt hN hc S Cδ
      obtain ⟨a₁, a₂, b₁, b₂, rfl, rfl, -, Vb⟩ := VRel.prod_def.mp V
      exact ⟨b₁, b₂, J, .pr2 R₁, .pr2 R₂, hle, X, Vb⟩
  | head _ ih =>
      cases T with | head Tt =>
      obtain ⟨r₁, r₂, J, R₁, R₂, hle, X, V⟩ := ih Tt hN hc S Cδ
      obtain ⟨l₁, l₂, s₁, s₂, rfl, rfl, hl₁, hl₂, -, -, Vhd, -⟩ := VRel.sig_def.mp V
      exact ⟨s₁.head, s₂.head, J, .head R₁ hl₁, .head R₂ hl₂, hle, X, Vhd⟩
  | tail _ ih =>
      cases T with | tail Tt =>
      obtain ⟨r₁, r₂, J, R₁, R₂, hle, X, V⟩ := ih Tt hN hc S Cδ
      obtain ⟨l₁, l₂, -, -, rfl, rfl, -⟩ := VRel.sig_def.mp V
      exact ⟨MVal.tail l₁, MVal.tail l₂, J, .tail R₁, .tail R₂, hle, X, VRel.tail_loc V⟩
  | watch _ ih =>
      cases T with | watch Tt =>
      obtain ⟨r₁, r₂, J, R₁, R₂, hle, X, V⟩ := ih Tt hN hc S Cδ
      obtain ⟨l₁, l₂, -, -, rfl, rfl, -⟩ := VRel.sig_def.mp V
      exact ⟨MVal.watch l₁, MVal.watch l₂, J, .watch R₁, .watch R₂, hle, X, VRel.watch_loc V⟩
  | wait _ ih =>
      cases T with | wait Tt =>
      obtain ⟨r₁, r₂, J, R₁, R₂, hle, X, V⟩ := ih Tt hN hc S Cδ
      obtain ⟨κ₁, κ₂, h₁, h₂, hb, hκ₁, hκ₂⟩ := VRel.chan_def.mp V
      obtain rfl : r₁ = MVal.chan κ₁ := Subtype.ext h₁
      obtain rfl : r₂ = MVal.chan κ₂ := Subtype.ext h₂
      exact ⟨MVal.wait κ₁, MVal.wait κ₂, J, .wait R₁, .wait R₂, hle, X,
        VRel.wait hrefl hb hκ₁ hκ₂⟩
  | pair _ _ ihs iht =>
      cases T with | pair Ts Tt =>
      obtain ⟨a₁, a₂, b₁, b₂, J₁, J₂, Ra₁, Rb₁, Ra₂, Rb₂, hle, X, Va, Vb⟩ :=
        S.seq hc Ts Tt (Usage.add_le_one.mp hN) (fun h _ _ _ => ihs Ts h hc)
          (fun h _ _ _ => iht Tt h hc) Cδ
      exact ⟨MVal.pair a₁ b₁, MVal.pair a₂ b₂, J₂, .pair Ra₁ Rb₁, .pair Ra₂ Rb₂, hle, X,
        VRel.pair Va Vb⟩
  | app _ _ hs ihs iht =>
      cases T with | app Ts Tt =>
      obtain ⟨f₁, f₂, a₁, a₂, J₁, J₂, Rf₁, Ra₁, Rf₂, Ra₂, hle, X, Vf, Va⟩ :=
        S.seq hc Ts Tt ((Term.affine_app hs).mp hN) (fun h _ _ _ => ihs Ts h hc)
          (fun h _ _ _ => iht Tt h hc) Cδ
      obtain ⟨b₁, b₂, rfl, rfl, -, -, happ, -⟩ := VRel.arr_def.mp Vf
      obtain ⟨r₁, r₂, J₃, Rr₁, Rr₂, X₃, Vr⟩ :=
        (happ j le_rfl J₂ (World.le.refl _) X.wf a₁ a₂ Va).elim
      exact ⟨r₁, r₂, J₃, .app Rf₁ Ra₁ Rr₁, .app Rf₂ Ra₂ Rr₂, hle.trans X₃.toLe, X.trans X₃, Vr⟩
  | letIn _ _ ihb iht =>
      cases T with | app Tf Tt =>
      cases Tf with | lam hA' Tb =>
      have cl₁ := (S.substL hc Cδ).closed_mem
      have cl₂ := (S.substR hc Cδ).closed_mem
      rcases Usage.add_le_one.mp hN with ⟨hb, ht⟩ | ⟨hb, ht⟩
      · -- the body may use the variable
        obtain ⟨a₁, a₂, J₁, Ra₁, Ra₂, X₁, Va⟩ :=
          (TRel.of_noVar Tt ht hc S.wfW S.overW Cδ S.relW S.closedL S.closedR).elim
        obtain ⟨r₁, r₂, J₂, Rr₁, Rr₂, hle₂, X₂, Vr⟩ :=
          ihb (Γ₁ := _ :: Γ₁) Tb hb (hc.cons hA') (S.step X₁ Ra₂.incr)
            (.cons Va (Cδ.mono X₁.toLe))
        refine ⟨r₁, r₂, J₂, .app (.value IsMValue.lam) Ra₁ ?_,
          .app (.value IsMValue.lam) Ra₂ ?_, X₁.toLe.trans hle₂, X₂, Vr⟩
        · rwa [Term.sub, Term.subs_subs_closed cl₁]
        · rwa [Term.sub, Term.subs_subs_closed cl₂]
      · -- the bound term may use the variable
        obtain ⟨a₁, a₂, J₁, Ra₁, Ra₂, hle₁, X₁, Va⟩ := iht Tt ht hc S Cδ
        obtain ⟨r₁, r₂, J₂, Rr₁, Rr₂, X₂, Vr⟩ :=
          (TRel.of_noVar (Γ₁ := _ :: Γ₁) Tb hb (hc.cons hA') X₁.wf (S.over.mono X₁.toLe)
            (.cons Va (Cδ.mono hle₁)) (S.rel.mono X₁.toLe) S.closedL S.closedR).elim
        refine ⟨r₁, r₂, J₂, .app (.value IsMValue.lam) Ra₁ ?_,
          .app (.value IsMValue.lam) Ra₂ ?_, hle₁.trans X₂.toLe, X₁.trans X₂, Vr⟩
        · rwa [Term.sub, Term.subs_subs_closed cl₁]
        · rwa [Term.sub, Term.subs_subs_closed cl₂]
  | select _ _ ihs iht =>
      cases T with | select hA₁ hB₁ Ts Tt =>
      obtain ⟨a₁, a₂, b₁, b₂, J₁, J₂, Ra₁, Rb₁, Ra₂, Rb₂, hle, X, Va, Vb⟩ :=
        S.seq hc Ts Tt (Usage.add_le_one.mp hN) (fun h _ _ _ => ihs Ts h hc)
          (fun h _ _ _ => iht Tt h hc) Cδ
      exact ⟨a₁.select b₁, a₂.select b₂, J₂, .select Ra₁ Rb₁, .select Ra₂ Rb₂, hle, X,
        VRel.select hA₁ hB₁ Va Vb⟩
  | appE _ _ ihs iht =>
      cases T with | appE Ts Tt =>
      obtain ⟨f₁, f₂, a₁, a₂, J₁, J₂, Rf₁, Ra₁, Rf₂, Ra₂, hle, X, Vf, Va⟩ :=
        S.seq hc Ts Tt (Usage.add_le_one.mp hN) (fun h _ _ _ => ihs Ts h hc)
          (fun h _ _ _ => iht Tt h hc) Cδ
      obtain ⟨_, _, rfl, rfl, -⟩ := Vf.delayA_wf
      exact ⟨_, _, J₂, .appE Rf₁ Ra₁, .appE Rf₂ Ra₂, hle, X, VRel.appE Vf Va⟩
  | appA _ _ ihs iht =>
      cases T with | appA Ts Tt =>
      obtain ⟨f₁, f₂, a₁, a₂, J₁, J₂, Rf₁, Ra₁, Rf₂, Ra₂, hle, X, Vf, Va⟩ :=
        S.seq hc Ts Tt (Usage.add_le_one.mp hN) (fun h _ _ _ => ihs Ts h hc)
          (fun h _ _ _ => iht Tt h hc) Cδ
      obtain ⟨_, _, rfl, rfl, -⟩ := Vf.delayA_wf
      obtain ⟨_, _, rfl, rfl, -⟩ := Va.delayA_wf
      exact ⟨_, _, J₂, .appA Rf₁ Ra₁, .appA Rf₂ Ra₂, hle, X, VRel.appA Vf Va⟩
  | sig A' s t ihs iht =>
      cases T with | sig Ts Tt =>
      obtain ⟨a₁, a₂, d₁, d₂, J₁, J₂, Ra₁, Rd₁, Ra₂, Rd₂, hle, X, Va, Vd⟩ :=
        S.seq hc Ts Tt (Usage.add_le_one.mp hN) (fun h _ _ _ => ihs Ts h hc)
          (fun h _ _ _ => iht Tt h hc) Cδ
      have E₁ : ((Term.sig A' s t).subs (δ₁ ++ v₁.val :: η₁) 0, W.ε₁) ⇓ (MVal.loc J₂.σ₁.alloc,
          (J₂.alloc A' a₁ a₂ d₁ d₂).ε₁) := .sig Ra₁ Rd₁
      have E₂ : ((Term.sig A' s t).subs (δ₂ ++ u.subs η₂ 0 :: η₂) 0, W.ε₂) ⇓
          (MVal.loc J₂.σ₂.alloc, (J₂.alloc A' a₁ a₂ d₁ d₂).ε₂) := .sig Ra₂ Rd₂
      obtain ⟨X₃, V⟩ := VRel.sig_alloc X.wf Va Vd.once
        (IsEnv.eval S.wfW.env₁ (HasType.subs_top (S.substL hc Cδ)
          ((HasType.sig Ts Tt).le (AList.le_empty _) S.overW.le₁)) E₁)
        (IsEnv.eval S.wfW.env₂ (HasType.subs_top (S.substR hc Cδ)
          ((HasType.sig Ts Tt).le (AList.le_empty _) S.overW.le₂)) E₂)
      exact ⟨_, _, _, E₁, E₂, hle.trans X₃.toLe, X.trans X₃, V⟩
  | case _ _ _ iht ih₁ ih₂ =>
      cases T with | case hA₁ hA₂ Tt Tb₁ Tb₂ =>
      have cl₁ := (S.substL hc Cδ).closed_mem
      have cl₂ := (S.substR hc Cδ).closed_mem
      rcases Usage.add_max_le_one.mp hN with ⟨h₀, h₁, h₂⟩ | ⟨h₀, h₁, h₂⟩
      · -- the scrutinee may use the variable
        obtain ⟨c₁, c₂, J₁, Rc₁, Rc₂, hle₁, X₁, Vc⟩ := iht Tt h₀ hc S Cδ
        have hΔ₁ := S.over.mono X₁.toLe
        have Cη₁ := S.rel.mono X₁.toLe
        rcases VRel.sum_def.mp Vc with ⟨a₁, a₂, rfl, rfl, Va⟩ | ⟨a₁, a₂, rfl, rfl, Va⟩
        · obtain ⟨r₁, r₂, J₂, Rr₁, Rr₂, X₂, Vr⟩ :=
            (TRel.of_noVar (Γ₁ := _ :: Γ₁) Tb₁ h₁ (hc.cons hA₁) X₁.wf hΔ₁
              (.cons Va (Cδ.mono hle₁)) Cη₁ S.closedL S.closedR).elim
          refine ⟨r₁, r₂, J₂, .case1 Rc₁ ?_, .case1 Rc₂ ?_, hle₁.trans X₂.toLe, X₁.trans X₂, Vr⟩
          · rwa [Term.sub, Term.subs_subs_closed cl₁]
          · rwa [Term.sub, Term.subs_subs_closed cl₂]
        · obtain ⟨r₁, r₂, J₂, Rr₁, Rr₂, X₂, Vr⟩ :=
            (TRel.of_noVar (Γ₁ := _ :: Γ₁) Tb₂ h₂ (hc.cons hA₂) X₁.wf hΔ₁
              (.cons Va (Cδ.mono hle₁)) Cη₁ S.closedL S.closedR).elim
          refine ⟨r₁, r₂, J₂, .case2 Rc₁ ?_, .case2 Rc₂ ?_, hle₁.trans X₂.toLe, X₁.trans X₂, Vr⟩
          · rwa [Term.sub, Term.subs_subs_closed cl₁]
          · rwa [Term.sub, Term.subs_subs_closed cl₂]
      · -- the branches may use the variable
        obtain ⟨c₁, c₂, J₁, Rc₁, Rc₂, X₁, Vc⟩ :=
          (TRel.of_noVar Tt h₀ hc S.wfW S.overW Cδ S.relW S.closedL S.closedR).elim
        have S₁ := S.step X₁ Rc₂.incr
        rcases VRel.sum_def.mp Vc with ⟨a₁, a₂, rfl, rfl, Va⟩ | ⟨a₁, a₂, rfl, rfl, Va⟩
        · obtain ⟨r₁, r₂, J₂, Rr₁, Rr₂, hle₂, X₂, Vr⟩ :=
            ih₁ (Γ₁ := _ :: Γ₁) Tb₁ h₁ (hc.cons hA₁) S₁ (.cons Va (Cδ.mono X₁.toLe))
          refine ⟨r₁, r₂, J₂, .case1 Rc₁ ?_, .case1 Rc₂ ?_, X₁.toLe.trans hle₂, X₂, Vr⟩
          · rwa [Term.sub, Term.subs_subs_closed cl₁]
          · rwa [Term.sub, Term.subs_subs_closed cl₂]
        · obtain ⟨r₁, r₂, J₂, Rr₁, Rr₂, hle₂, X₂, Vr⟩ :=
            ih₂ (Γ₁ := _ :: Γ₁) Tb₂ h₂ (hc.cons hA₂) S₁ (.cons Va (Cδ.mono X₁.toLe))
          refine ⟨r₁, r₂, J₂, .case2 Rc₁ ?_, .case2 Rc₂ ?_, X₁.toLe.trans hle₂, X₂, Vr⟩
          · rwa [Term.sub, Term.subs_subs_closed cl₁]
          · rwa [Term.sub, Term.subs_subs_closed cl₂]
  | recur _ _ _ _ _ iht =>
      cases T with | recur hA' hB Ts Tt =>
      -- the step runs at each node, so only the scrutinee may use the variable
      obtain ⟨hs, ht⟩ := Usage.steps_add_le_one.mp hN
      obtain ⟨c₁, c₂, J₁, Rc₁, Rc₂, hle₁, X₁, Vc⟩ := iht Tt ht hc S Cδ
      obtain ⟨Q, hQ, hS⟩ := LogEq.recur_steps_noVar hA' hB hc Ts hs (S.over.mono X₁.toLe)
        (Cδ.mono hle₁) (S.rel.mono X₁.toLe) S.closedL S.closedR
      obtain ⟨r₁, r₂, J₂, Rr₁, Rr₂, X₂, Vr⟩ := (TRel.recur_val hB hS hQ X₁.wf Vc).elim
      exact ⟨r₁, r₂, J₂, Eval.recur_of_value Rc₁ Rr₁, Eval.recur_of_value Rc₂ Rr₂,
        hle₁.trans X₂.toLe, X₁.trans X₂, Vr⟩

end Ahead

----------------------------------------
-- β at an argument used at most once --
----------------------------------------

/-- **β at an argument used at most once**, now. -/
theorem LogEq.beta_affine {Δ Γ i A B b u} : A.Closed → Ctx.Closed Γ → (A :: Γ) ⊢[Δ] b ⦂ B →
    Γ ⊢[Δ] u ⦂ A → b.Affine 0 → LogEq Δ Γ i (Term.app (Term.lam b) u) (b.inst 0 u) B := by
  intro hA hΓ Tb Tu hN
  intro j _ W hW hΔ γ₁ γ₂ C
  obtain ⟨v₁, _, W₁, R₁, -, -, -⟩ := run_refl Tu hΓ hW hΔ C
  have X₁ := World.Ext.onlyL hW (C.subsL hΓ hΔ Tu) R₁
  have S : Ahead Δ Γ A u j W γ₁ γ₂ v₁ (W.onlyL W₁.ε₁) :=
    ⟨hΓ, Tu, hW, hΔ, C, ⟨W₁.ε₁, R₁, World.ExtW.refl X₁.wf⟩, Env.refl _⟩
  obtain ⟨r₁, r₂, J, S₁, S₂, -, X, Vr⟩ := S.fund (Γ₁ := []) Tb hN (hΓ.cons hA) .nil
  rw [C.inst_subsR hΓ hΔ Tb Tu]
  exact TRel.intro (Eval.beta_subs C.closedL R₁ S₁) S₂ X Vr

/-- **A test of a value type may compute its input again**:
`let x = u in let z = t in b  =  let x = u in let z = (let x = u in t) in b`,
for `t` of a value type `D`. -/
theorem LogEq.let_value {Δ Γ i A D B b t u} (hA : A.Closed) (hD : D.Closed) (hDD : D.IsValueType)
    (hΓ : Ctx.Closed Γ) (Tt : (A :: Γ) ⊢[Δ] t ⦂ D) (Tb : (D :: A :: Γ) ⊢[Δ] b ⦂ B)
    (Tu : Γ ⊢[Δ] u ⦂ A) :
    LogEq Δ Γ i (Term.app (Term.lam (Term.app (Term.lam b) t)) u)
      (Term.app (Term.lam (Term.app (Term.lam b)
        (Term.app (Term.lam (t.shift 1)) (u.shift 0)))) u) B := by
  intro j _ W hW hΔ γ₁ γ₂ C
  obtain ⟨v₁, v₂, W₁, R₁, R₂, X₁, V₁⟩ := run_refl Tu hΓ hW hΔ C
  -- the tests: the left before the argument against the right after it
  have XR : World.Ext j W (W.onlyR W₁.ε₂) := World.Ext.onlyR_of hW R₂.incr X₁.wf.env₂
  have Tlet : Γ ⊢[Δ] Term.app (Term.lam t) u ⦂ D := .app (.lam hA Tt) Tu
  obtain ⟨d₁, d₂, J, Rd₁, Rd₂, XJ, Vd⟩ :=
    run_refl Tlet hΓ XR.wf (hΔ.mono XR.toLe) (C.mono XR.toLe)
  simp only [Term.subs, World.onlyR_ε₁, World.onlyR_ε₂] at Rd₁ Rd₂
  obtain ⟨w₁, E₁, Rb, Rc⟩ : ∃ (w₁ : MVal) (E₁ : Env), (u.subs γ₁ 0, W.ε₁) ⇓ (w₁, E₁) ∧
      ((t.subs γ₁ 1).sub w₁.val, E₁) ⇓ (d₁, J.ε₁) := by
    exact Eval.app_lam_inv Rd₁
  have hdet := Eval.determ Rb R₁
  simp only [Prod.mk.injEq] at hdet
  obtain ⟨rfl, rfl⟩ := hdet
  obtain ⟨w₂, E₂, Sb, Sc⟩ : ∃ (w₂ : MVal) (E₂ : Env), (u.subs γ₂ 0, W₁.ε₂) ⇓ (w₂, E₂) ∧
      ((t.subs γ₂ 1).sub w₂.val, E₂) ⇓ (d₂, J.ε₂) := by
    exact Eval.app_lam_inv Rd₂
  -- the body's world: `W₁`, with what the two tests allocated left unpaired
  have Y₁ : World.Ext j W₁ (W₁.onlyL J.ε₁) := World.Ext.onlyL_of X₁.wf Rc.incr XJ.wf.env₁
  have Y₂ : World.Ext j (W₁.onlyL J.ε₁) ((W₁.onlyL J.ε₁).onlyR J.ε₂) :=
    World.Ext.onlyR_of Y₁.wf (Sb.incr.trans Sc.incr) XJ.wf.env₂
  have Y := Y₁.trans Y₂
  have Cb : CRel j (D :: A :: Γ) ((W₁.onlyL J.ε₁).onlyR J.ε₂)
      (d₁.val :: w₁.val :: γ₁) (d₂.val :: v₂.val :: γ₂) :=
    .cons (p₁ := d₁.property) (p₂ := d₂.property) (VRel.data_any hDD Vd)
      (.cons (p₁ := w₁.property) (p₂ := v₂.property) (V₁.mono Y.toLe)
        (C.mono (X₁.toLe.trans Y.toLe)))
  obtain ⟨r₁, r₂, K, S₁, S₂, XK, Vr⟩ :=
    run_refl Tb (Ctx.Closed.cons hD (hΓ.cons hA)) Y.wf (hΔ.mono (X₁.toLe.trans Y.toLe)) Cb
  simp only [World.onlyR_ε₁, World.onlyR_ε₂, World.onlyL_ε₁] at S₁ S₂
  have cl₁ : ∀ w ∈ w₁.val :: γ₁, w.Closed :=
    List.forall_mem_cons.2 ⟨V₁.closedL, C.closedL⟩
  have cl₂ : ∀ w ∈ v₂.val :: γ₂, w.Closed :=
    List.forall_mem_cons.2 ⟨V₁.closedR, C.closedR⟩
  refine TRel.intro (W' := K) ?_ ?_ (X₁.trans (Y.trans XK)) Vr
  · refine .app (.value IsMValue.lam) R₁ ?_
    simp only [Term.subs, Term.sub]
    refine .app (.value IsMValue.lam) Rc ?_
    rw [Term.subs_subs_closed C.closedL, Term.sub, Term.subs_subs_closed cl₁]
    exact S₁
  · refine .app (.value IsMValue.lam) R₂ ?_
    simp only [Term.subs, Term.sub]
    have cu₂ : (u.subs γ₂ 0).Closed := (C.subsR hΓ hΔ Tu).closedAt
    have eu : ((u.shift 0).subs γ₂ (0 + 1)).subs [v₂.val] 0 = u.subs γ₂ 0 := by
      rw [Term.subs_shift C.closedR, cu₂.shift, cu₂.subs]
    have ct₂ : (t.subs γ₂ 1).ClosedAt 1 :=
      Term.ClosedAt.subs (t := t) C.closedR (i := 1) (by
        have := Tt.closedAt
        simp only [List.length_cons] at this
        rw [C.lengthR]; exact this.mono (by omega))
    have et : ((t.shift 1).subs γ₂ (0 + 1 + 1)).subs [v₂.val] (0 + 1) = t.subs γ₂ 1 := by
      rw [show (0 : Nat) + 1 + 1 = 1 + 1 from rfl, Term.subs_shift C.closedR,
        Term.shift_closedAt ct₂, Term.subs_closedAt ct₂]
    rw [eu, et]
    refine .app (.value IsMValue.lam) (.app (.value IsMValue.lam) Sb Sc) ?_
    rw [show (0 : Nat) + 1 + 1 = 1 + 1 from rfl, Term.subs_subs_closed C.closedR, Term.sub,
      Term.subs_subs_closed cl₂]
    exact S₂

end Equality
