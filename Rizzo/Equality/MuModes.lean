import Rizzo.Equality.Mu

/-!
The `fmap` and `recur` lemmas in a mode, for functions related at one index
only, and compatibility for `recur` with steps related now.
-/

open Typ Term

namespace Equality

-----------------------------------------
-- Modes: functions related at one index --
-----------------------------------------

/-- A **mode** of the `fmap` and `recur` lemmas, for functions related at
one index only: the functors it applies to (`Ok`), whether functions are
also related as `fmap_ok` asks (`arr`), and what holds between the given
world and the one results are related in (`Inv`). -/
structure FmapMode where
  Ok : Typ → Prop
  arr : Prop
  Inv : World → World → Prop
  inv_refl : ∀ W, Inv W W
  inv_trans : ∀ {W₁ W₂ W₃}, Inv W₁ W₂ → Inv W₂ W₃ → Inv W₁ W₃
  ok_prod : ∀ {X Y : Typ}, Ok (X ⨂ Y) → Ok X ∧ Ok Y
  ok_sum : ∀ {X Y : Typ}, Ok (X ⨁ Y) → Ok X ∧ Ok Y
  ok_arr : ∀ {X Y : Typ}, X.Closed → Ok (X ⟶ Y) → ¬ (X ⟶ Y).Closed → arr
  ok_sig : ∀ {X : Typ}, Ok (.sig X) → X.Closed
  ok_mu : ∀ {X : Typ}, Ok (μ X) → (μ X).Closed ∨ Ok X
  ok_substAll : ∀ {X : Typ}, Ok X → ∀ {L : List Typ}, (∀ T ∈ L, T.Closed ∨ ∃ n, T = .var n) →
    Ok (X.substAll L)

namespace FmapMode

/-- What a mode relates results by, from the world `W`: `R`, in a world
where `Inv` holds. -/
def Res (M : FmapMode) (W : World) (R : Rel) : Rel := fun i W' v₁ v₂ => M.Inv W W' ∧ R i W' v₁ v₂

/-- Functions related at the index `i` in the results of `W`: applied to
arguments related there, they give results related as the mode relates
them. -/
def Fn (M : FmapMode) (i : Nat) (W : World) (E E' : SemTy) (f₁ f₂ : MVal) : Prop :=
  ∀ ⦃W'⦄, World.Ext i W W' → ∀ ⦃a₁ a₂ : MVal⦄, E.rel i W' a₁ a₂ →
    Rel.term Frame.std (M.Res W' E'.rel) i W' (f₁.val.app a₁.val) (f₂.val.app a₂.val)

variable {M : FmapMode}

lemma Fn.mono {i W W'} {E E' : SemTy} {f₁ f₂ : MVal} : M.Fn i W E E' f₁ f₂ → World.Ext i W W' →
    M.Fn i W' E E' f₁ f₂ :=
  fun h X => fun _ X' _ _ ha => h (X.trans X') ha

/-- `pr2` takes the pairing of two entries to the second. -/
lemma pr2Fn_fn {i W} {E₁ E₂ : SemTy} : M.Fn i W (SemTy.pairE E₁ E₂) E₂ pr2Fn pr2Fn := by
  intro W' X x₁ x₂ hx
  obtain ⟨a₁, a₂, b₁, b₂, rfl, rfl, -, Vb⟩ := hx
  exact Rel.term.intro
    (.app (.value IsMValue.lam) (.value (MVal.pair a₁ b₁).2) (.pr2 (.value (MVal.pair a₁ b₁).2)))
    (.app (.value IsMValue.lam) (.value (MVal.pair a₂ b₂).2) (.pr2 (.value (MVal.pair a₂ b₂).2)))
    (World.ExtW.refl X.wf) ⟨M.inv_refl _, Vb⟩

end FmapMode

/-- **The `fmap` lemma in a mode**, with a precondition `Pre` on the frozen
functor: as `FmapOK`, with the mapped functions related as the mode asks
(`FmapMode.Fn`, and as `FmapFns` asks if `M.arr`) and the results related as
the mode relates them. -/
def FmapModeAt (M : FmapMode) (Pre : Typ → Prop) (C : Typ) : Prop :=
  ∀ ⦃i d : Nat⦄ ⦃σ σ' : SemEnv⦄ ⦃Ss Cs : List Typ⦄ ⦃body : Term⦄,
    FmapCtx i d σ σ' Ss Cs → C.Wf σ.length → Pre (C.freeze d (SemEnv.types (σ.drop d))) →
    Term.fmap (C.freeze d (SemEnv.types (σ.drop d))) Ss Cs = Term.nlam Cs.length (Term.lam body) →
    ∀ ⦃W⦄ ⦃fns₁ fns₂ : List MVal⦄ ⦃v₁ v₂ : MVal⦄, W.Wf i → FmapTyped Ss Cs W fns₁ fns₂ →
      (M.arr → FmapFns d σ σ' Ss Cs i W fns₁ fns₂) → MappedFns (M.Fn i W) d σ σ' fns₁ fns₂ →
      VRelE C σ i W v₁ v₂ →
      Rel.term Frame.std (M.Res W (VRelE C σ')) i W
        (body.subs (v₁.val :: fns₁.reverse.map Subtype.val) 0)
        (body.subs (v₂.val :: fns₂.reverse.map Subtype.val) 0)

/-- …at the functors of the mode. -/
abbrev FmapModeOK (M : FmapMode) (C : Typ) : Prop := FmapModeAt M M.Ok C

/-- **The `recur` lemma in a mode.** As `recur_ok`, at a functor of the
mode, with results related as the mode relates them, provided the steps are,
wherever `Q` and `P` hold. `P` survives the results of a world; `Q` survives
allocation, lowering the index and ticks and matters only if `M.arr`, in
which case the `recur` must also be related as `recur_ok` relates it (`HR`). -/
theorem recur_mode (M : FmapMode) {A B : Typ} {ρ : SemEnv} {i} (hfm : FmapModeOK M A)
    (hA : (μ A).Wf ρ.length) (hOk : M.Ok (A.muBody ρ.types)) (hρ : SemEnv.All SemTy.Good ρ)
    (hρc : SemEnv.All (SemTy.CanonBelow i) ρ) (hB : B.Closed) {eB : SemTy} (heB : eB.type = B)
    (heBg : eB.Good) (heBc : eB.CanonBelow i) {s₁ s₂ : Term} (Q P : Nat → World → Prop) :
    (M.arr → WorldPred.Later Q) → (∀ {j W W'}, World.Ext j W W' → P j W → P j W') →
    (∀ {j W}, (M.arr → Q j W) → P j W →
      ([(A.muBody ρ.types).sub ((μ A).substAll ρ.types ⨂ B)] ⊢[W.Δ₁, W.ε₁.now.type] s₁ ⦂ B) ∧
      ([(A.muBody ρ.types).sub ((μ A).substAll ρ.types ⨂ B)] ⊢[W.Δ₂, W.ε₂.now.type] s₂ ⦂ B)) →
    (M.arr → ∀ {j W}, Q j W →
      ([(A.muBody ρ.types).sub ((μ A).substAll ρ.types ⨂ B)] ⊢[W.Δ₁, W.ε₁.now.type] s₁ ⦂ B) ∧
      ([(A.muBody ρ.types).sub ((μ A).substAll ρ.types ⨂ B)] ⊢[W.Δ₂, W.ε₂.now.type] s₂ ⦂ B)) →
    (M.arr → ∀ {j W} {c₁ c₂ : MVal}, j ≤ i → Q j W → W.Wf j → VRelE (μ A) ρ j W c₁ c₂ →
      Rel.term Frame.std eB.rel j W (Term.recur (A.muBody ρ.types) B s₁ c₁.val)
        (Term.recur (A.muBody ρ.types) B s₂ c₂.val)) →
    (∀ {j W} {w₁ w₂ : MVal}, j ≤ i → (M.arr → Q j W) → P j W → W.Wf j →
      VRelE A (SemTy.pairE (SemTy.cap (μ A) ρ) eB :: ρ) j W w₁ w₂ →
      Rel.term Frame.std (M.Res W eB.rel) j W (s₁.sub w₁.val) (s₂.sub w₂.val)) →
    ∀ {W} {c₁ c₂ : MVal}, (M.arr → Q i W) → P i W → W.Wf i → VRelE (μ A) ρ i W c₁ c₂ →
      Rel.term Frame.std (M.Res W eB.rel) i W (Term.recur (A.muBody ρ.types) B s₁ c₁.val)
        (Term.recur (A.muBody ρ.types) B s₂ c₂.val) := by
  intro hQL hPm hTs hTsQ HR HS
  have hAc := hA.muBody_closed hρ
  let G : Rel := fun j W u₁ u₂ => (M.arr → Q j W) → P j W → W.Wf j →
    Rel.term Frame.std (M.Res W eB.rel) j W (Term.recur (A.muBody ρ.types) B s₁ u₁.val)
      (Term.recur (A.muBody ρ.types) B s₂ u₂.val)
  have hePg : (SemTy.park A ρ G).Good := SemTy.park_good hA hρ
  intro W c₁ c₂ hQ hP hW V
  refine recur_park hA hρ hρc hB heB heBg heBc G
    (fun j W' u₁ u₂ body hj c hfr hbody Hu hQ hP hW' => ?_) V hQ hP hW
  obtain ⟨Ts₁, Ts₂⟩ := hTs hQ hP
  -- `recur`'s function: as `FmapFns` asks by `HR`, as the mode asks by the Park-meet entry
  obtain ⟨w₁, w₂, W₁, R₁, R₂, X₁, hI₁, Vw⟩ :=
    hfm c hA.mu_body (by rw [hfr]; exact hOk) (by rw [hfr]; exact hbody) hW'
      (.single (HasType.recurFn hAc hB Ts₁) (HasType.recurFn hAc hB Ts₂))
      (fun ha => ⟨.single (HasType.recurFn hAc hB Ts₁) (HasType.recurFn hAc hB Ts₂),
        .single (recurFn_rel (i := i) (E := SemTy.park A ρ G) hAc hB hePg rfl heB Q (hQL ha)
          (hTsQ ha) (fun hj hQ hW hx => HR ha hj hQ hW (SemTy.park_mu hA hx)) j hj W' (hQ ha))⟩)
      (.single fun W'' X x₁ x₂ hx => by
        obtain ⟨r₁, r₂, W₂, S₁, S₂, X₂, hI, Vr⟩ :=
          SemTy.park_sub hx (fun ha => (hQL ha).mono X.toLe (hQ ha)) (hPm X hP) X.wf
        exact Rel.term.intro (Eval.recurFn_app Ts₁.closedAt S₁) (Eval.recurFn_app Ts₂.closedAt S₂)
          X₂ ⟨hI, x₁, x₂, r₁, r₂, rfl, rfl, hePg.mono X₂.toLe hx, Vr⟩)
      Hu
  obtain ⟨r₁, r₂, W₂, R₁', R₂', X₂, hI₂, Vr⟩ :=
    HS hj (fun ha => (hQL ha).mono X₁.toLe (hQ ha)) (hPm X₁ hP) X₁.wf (Vw.park_pairE hA)
  exact Rel.term.intro (Eval.recur_cons Ts₁.closedAt hbody R₁ R₁')
    (Eval.recur_cons Ts₂.closedAt hbody R₂ R₂') (X₁.trans X₂) ⟨M.inv_trans hI₁ hI₂, Vr⟩

namespace FmapMode

variable {M : FmapMode}

/-- The `fmap` lemma in a mode from its cases where the frozen functor
is open; where it is closed, `fmap` is the identity. -/
private lemma of_open {C} : FmapModeAt M (fun F => ¬ F.Closed ∧ M.Ok F) C → FmapModeOK M C := by
  intro h i d σ σ' Ss Cs body c hC hF hb W fns₁ fns₂ v₁ v₂ hW Ty F Fm V
  by_cases hcl : (C.freeze d (SemEnv.types (σ.drop d))).Closed
  · obtain rfl := Term.fmap_closed_body hcl hb
    simp only [Term.subs_var0]
    exact Rel.term.intro (.value v₁.property) (.value v₂.property) (World.ExtW.refl hW)
      ⟨M.inv_refl W, c.rel_closed hC hcl V⟩
  · exact h c hC ⟨hcl, hF⟩ hb hW Ty F Fm V

/-- A type that is closed wherever it is well formed, such as `𝟭`, `Ⓐ A`,
`Ⓔ A` and `Chan A`: its frozen functor is closed. -/
private lemma of_closed {C : Typ} : (∀ {n}, C.Wf n → C.Closed) → FmapModeOK M C :=
  fun hC => of_open fun _ _ _ _ _ _ _ _ hw ⟨hopen, _⟩ => by
    rw [Typ.freeze_closed (hC hw)] at hopen; exact absurd (hC hw) hopen

/-- A variable: at a mapped position the function is applied. -/
private lemma var_ok {n} : FmapModeOK M (.var n) :=
  of_open fun _ _ _ _ _ _ _ c _ ⟨hopen, _⟩ hb W _ _ _ _ hW Ty _ Fm V => by
    obtain ⟨E, hE, V⟩ := VRelE.var_def.mp V
    obtain ⟨hlt, E', f₁, f₂, hE', hf₁, hf₂, e₁, e₂⟩ := c.fmap_var hopen hb hE Ty.len₁ Ty.len₂
    rw [e₁, e₂]
    exact Rel.term_le (fun _ _ _ _ ⟨hI, h⟩ => ⟨hI, VRelE.var_def.mpr ⟨E', hE', h⟩⟩)
      (Fm n hlt E E' f₁ f₂ hE hE' hf₁ hf₂ (World.ExtW.refl hW) V)

/-- A product: the first component, then the second. -/
private lemma prod_ok {A1 A2} : FmapModeOK M A1 → FmapModeOK M A2 → FmapModeOK M (A1 ⨂ A2) :=
  fun ih1 ih2 => of_open fun _ d σ _ Ss Cs _ c hC ⟨_, hF⟩ hb W _ _ _ _ hW Ty F Fm V => by
    cases hC with | prod hA1 hA2 =>
    rw [Typ.freeze_prod] at hF
    rw [Typ.freeze_prod, Term.fmap_prod (by rwa [← Typ.freeze_prod])] at hb
    obtain rfl := (Term.nlam_lam_inj hb).symm
    obtain ⟨body₁, hb₁⟩ := Term.fmap_nlam (A1.freeze d (SemEnv.types (σ.drop d))) Ss Cs
    obtain ⟨body₂, hb₂⟩ := Term.fmap_nlam (A2.freeze d (SemEnv.types (σ.drop d))) Ss Cs
    rw [fmap_prod_subs Ty.len₁, fmap_prod_subs Ty.len₂]
    rw [VRelE.prod_eq] at V
    obtain ⟨a₁, a₂, b₁, b₂, rfl, rfl, Va, Vb⟩ := V
    obtain ⟨r₁, r₂, W₁, R₁, R₂, X₁, hI₁, Vr⟩ := ih1 c hA1 (M.ok_prod hF).1 hb₁ hW Ty F Fm Va
    obtain ⟨q₁, q₂, W₂, Q₁, Q₂, X₂, hI₂, Vq⟩ :=
      ih2 c hA2 (M.ok_prod hF).2 hb₂ X₁.wf (Ty.mono X₁.toLe) (fun a => (F a).mono X₁.toLe)
        (Fm.imp (·.mono X₁)) (VRelE.mono c.good.mono X₁.toLe Vb)
    refine Rel.term.intro (Eval.fmap_pair hb₁ hb₂ Ty.len₁ (Ty.closed₁ c.len) R₁ Q₁)
      (Eval.fmap_pair hb₁ hb₂ Ty.len₂ (Ty.closed₂ c.len) R₂ Q₂) (X₁.trans X₂)
      ⟨M.inv_trans hI₁ hI₂, ?_⟩
    rw [VRelE.prod_eq]
    exact ⟨r₁, r₂, q₁, q₂, rfl, rfl, VRelE.mono c.good'.mono X₂.toLe Vr, Vq⟩

/-- A sum: the summand the value is in. -/
private lemma sum_ok {A1 A2} : FmapModeOK M A1 → FmapModeOK M A2 → FmapModeOK M (A1 ⨁ A2) :=
  fun ih1 ih2 => of_open fun _ d σ _ Ss Cs _ c hC ⟨_, hF⟩ hb W _ _ _ _ hW Ty F Fm V => by
    cases hC with | sum hA1 hA2 =>
    rw [Typ.freeze_sum] at hF
    rw [Typ.freeze_sum, Term.fmap_sum (by rwa [← Typ.freeze_sum])] at hb
    obtain rfl := (Term.nlam_lam_inj hb).symm
    obtain ⟨body₁, hb₁⟩ := Term.fmap_nlam (A1.freeze d (SemEnv.types (σ.drop d))) Ss Cs
    obtain ⟨body₂, hb₂⟩ := Term.fmap_nlam (A2.freeze d (SemEnv.types (σ.drop d))) Ss Cs
    rw [fmap_sum_subs Ty.len₁, fmap_sum_subs Ty.len₂]
    rw [VRelE.sum_eq] at V
    rcases V with ⟨a₁, a₂, rfl, rfl, Va⟩ | ⟨b₁, b₂, rfl, rfl, Vb⟩
    · obtain ⟨r₁, r₂, W₁, R₁, R₂, X, hI, Vr⟩ := ih1 c hA1 (M.ok_sum hF).1 hb₁ hW Ty F Fm Va
      refine Rel.term.intro (v₁ := MVal.in1 r₁) (v₂ := MVal.in1 r₂)
        (Eval.fmap_case_in1 hb₁ Ty.len₁ (Ty.closed₁ c.len) R₁)
        (Eval.fmap_case_in1 hb₁ Ty.len₂ (Ty.closed₂ c.len) R₂) X ⟨hI, ?_⟩
      rw [VRelE.sum_eq]; exact .inl ⟨r₁, r₂, rfl, rfl, Vr⟩
    · obtain ⟨r₁, r₂, W₁, R₁, R₂, X, hI, Vr⟩ := ih2 c hA2 (M.ok_sum hF).2 hb₂ hW Ty F Fm Vb
      refine Rel.term.intro (v₁ := MVal.in2 r₁) (v₂ := MVal.in2 r₂)
        (Eval.fmap_case_in2 hb₂ Ty.len₁ (Ty.closed₁ c.len) R₁)
        (Eval.fmap_case_in2 hb₂ Ty.len₂ (Ty.closed₂ c.len) R₂) X ⟨hI, ?_⟩
      rw [VRelE.sum_eq]; exact .inr ⟨r₁, r₂, rfl, rfl, Vr⟩

/-- A function type: a mode at which its frozen functor is open relates
the functions as `fmap_ok` asks, and the closure of `fmap_arr_rel` is a
value. -/
private lemma arr_ok {T A2} : FmapModeOK M (T ⟶ A2) :=
  of_open fun _ _ _ _ _ _ _ c hC ⟨hopen, hF⟩ hb W _ _ _ _ hW _ F _ V => by
    have ha : M.arr := by
      cases hC with | arr hT _ =>
      rw [Typ.freeze_arr] at hF hopen
      exact M.ok_arr (by rw [Typ.freeze_closed hT]; exact hT) hF hopen
    obtain ⟨b₁, b₂, e₁, e₂, V'⟩ := fmap_arr_rel fmap_ok c hC hopen hb (F ha) V
    rw [e₁, e₂]
    exact Rel.term.intro (.value IsMValue.lam) (.value IsMValue.lam) (World.ExtW.refl hW)
      ⟨M.inv_refl W, V'⟩

/-- A signal type: a mode is stated at it only where it is closed. -/
private lemma sig_ok {A'} : FmapModeOK M (.sig A') :=
  of_open fun _ d σ _ _ _ _ _ _ ⟨hopen, hF⟩ _ =>
    absurd (Typ.Wf.sig (M.ok_sig (X := A'.freeze d (SemEnv.types (σ.drop d))) hF)) hopen

/-- **A μ-type**, as in `fmap_ok_mu`, by the `recur` lemma in the mode; its
`recur` is related as `recur_ok` relates it by `fmap_ok`. -/
private lemma mu_ok {A'} : FmapModeOK M A' → FmapModeOK M (μ A') :=
  fun ih => of_open fun _ d σ σ' Ss Cs _ c hC ⟨hopen, hF⟩ hb W fns₁ fns₂ _ _ hW Ty F Fm V => by
    have hC' : (μ A').Wf σ'.length := by rw [c.len']; exact hC
    have hS := hC.muBody_closed c.good
    have hT := hC'.muBody_closed c.good'
    -- the body and the functor of the `recur` are functors of the mode
    obtain ⟨hF', hF1⟩ := c.mu_class M.ok_mu M.ok_substAll hC hopen hF
    rw [c.fmap_mu_body hC hopen hb Ty.len₁, c.fmap_mu_body hC hopen hb Ty.len₂]
    refine recur_mode M ih hC hF1 c.good c.canon hT (eB := SemTy.cap (μ A') σ') rfl
      (SemTy.cap_good hC' c.good') (SemTy.cap_canonBelow hC' c.good'.closed c.canon')
      (fun j W' => FmapFns d σ σ' Ss Cs j W' fns₁ fns₂)
      (fun j W' => FmapTyped Ss Cs W' fns₁ fns₂ ∧ MappedFns (M.Fn j W') d σ σ' fns₁ fns₂)
      (fun _ => ⟨fun h F => F.mono h, fun h F => F.down h,
        fun F T => F.tick (Nat.lt_succ_self _) T⟩)
      (fun X ⟨Ty', Fm'⟩ => ⟨Ty'.mono X.toLe, Fm'.imp (·.mono X)⟩)
      (fun _ ⟨Ty', _⟩ => c.rebStep_typed₂ hC Ty')
      (fun _ {_ _} F' => c.rebStep_typed₂ hC F'.toFmapTyped)
      ?_ ?_ F ⟨Ty, Fm⟩ hW V
    · -- the `recur` is related as `fmap_ok` relates `fmap`
      intro _ j W' c₁ c₂ hj F' hW' Vc
      have R := fmap_ok (A := μ A') (c.down hj) hC hb hW' F' Vc
      rw [(c.down hj).fmap_mu_body hC hopen hb F'.len₁,
        (c.down hj).fmap_mu_body hC hopen hb F'.len₂] at R
      exact R
    · -- the step: `fmap` of the body with `pr2` at the μ's variable
      intro j W' w₁ w₂ hj F' ⟨Ty', Fm'⟩ hW' Vw
      obtain ⟨body', hb'⟩ := Term.fmap_nlam (A'.freeze (d + 1) (SemEnv.types (σ.drop d)))
        (((μ A').substAll σ.types ⨂ (μ A').substAll σ'.types) :: Ss)
        ((μ A').substAll σ'.types :: Cs)
      obtain ⟨r₁, r₂, W₁, R₁, R₂, X, hI, Vr⟩ :=
        ih (c.mu_step hC hj) hC.mu_body hF' hb' hW' (Ty'.mu_step hS hT)
          (fun a => (F' a).mu_step hS hT) (Fm'.cons pr2Fn_fn) Vw
      exact Rel.term.intro (Eval.rebStep hb' Ty'.len₁ (Ty'.closed₁ c.len) R₁)
        (Eval.rebStep hb' Ty'.len₂ (Ty'.closed₂ c.len) R₂) X
        ⟨hI, (VRelE.mu_unfold hC').mpr ⟨r₁, r₂, rfl, rfl, Vr⟩⟩

end FmapMode

/-- **The `fmap` lemma in a mode**, for every type. -/
theorem fmap_mode (M : FmapMode) : ∀ {A : Typ}, FmapModeOK M A := by
  intro A
  induction A with
  | unit => exact FmapMode.of_closed fun _ => Typ.Wf.unit
  | var k => exact FmapMode.var_ok
  | prod A1 A2 ih1 ih2 => exact FmapMode.prod_ok ih1 ih2
  | sum A1 A2 ih1 ih2 => exact FmapMode.sum_ok ih1 ih2
  | arr T A2 _ _ => exact FmapMode.arr_ok
  | delayA A' _ =>
      exact FmapMode.of_closed fun h => by cases h with | delayA h => exact Typ.Wf.delayA h
  | delayE A' _ =>
      exact FmapMode.of_closed fun h => by cases h with | delayE h => exact Typ.Wf.delayE h
  | chan A' _ =>
      exact FmapMode.of_closed fun h => by cases h with | chan h => exact Typ.Wf.chan h
  | sig A' _ => exact FmapMode.sig_ok
  | mu A' ih => exact FmapMode.mu_ok ih

/-- **A `recur` in a mode** over a closed μ-type at a functor of the mode:
steps related as the mode relates them (and, if `M.arr`, as `LogEqR.recur`
asks) give related results. The `recur` lemma over the empty environment. -/
theorem recur_mode_closed (M : FmapMode) {A B : Typ} {i} (hOk : M.Ok A) (hA : (μ A).Closed)
    (hB : B.Closed) {s₁ s₂ : Term} (Q P : Nat → World → Prop) :
    (∀ {j W W'}, World.Ext j W W' → P j W → P j W') →
    (∀ {j W}, (M.arr → Q j W) → P j W →
      ([A.sub (μ A ⨂ B)] ⊢[W.Δ₁, W.ε₁.now.type] s₁ ⦂ B) ∧
      ([A.sub (μ A ⨂ B)] ⊢[W.Δ₂, W.ε₂.now.type] s₂ ⦂ B)) → (M.arr → RecurSteps Q A B s₁ s₂) →
    (∀ {j W} {w₁ w₂ : MVal}, j ≤ i → (M.arr → Q j W) → P j W → W.Wf j →
      VRelE A [SemTy.canon (μ A ⨂ B)] j W w₁ w₂ →
      Rel.term Frame.std (M.Res W (VRelE B [])) j W (s₁.sub w₁.val) (s₂.sub w₂.val)) →
    ∀ {W} {c₁ c₂ : MVal}, (M.arr → Q i W) → P i W → W.Wf i → VRel i (μ A) W c₁ c₂ →
      Rel.term Frame.std (M.Res W (VRelE B [])) i W (Term.recur A B s₁ c₁.val)
        (Term.recur A B s₂ c₂.val) := by
  intro hPm hTs hS HS
  have hF : A.muBody (SemEnv.types ([] : SemEnv)) = A := Typ.muBody_nil
  have hT := Typ.muBody_nil_sub (A := A) (B := B)
  intro W c₁ c₂ hQ hP hW V
  have R := recur_mode M (ρ := []) (i := i) (fmap_mode M) hA (hF.symm ▸ hOk) SemEnv.All.nil
    SemEnv.All.nil hB (eB := SemTy.canon B) rfl (SemTy.canon_good hB) SemTy.canon_canonBelow
    Q P (fun ha => (hS ha).toLater) hPm (fun hQ hP => hT.symm ▸ hTs hQ hP)
    (fun ha {_ _} hQ => hT.symm ▸ (hS ha).typed hQ)
    (fun ha {_ _ _ _} _ hQ hW Vc => hF.symm ▸ TRel.recur_val hB (hS ha) hQ hW Vc)
    (fun hj hQ hP hW Vw => HS hj hQ hP hW (SemTy.pairE_cap_nil ▸ Vw)) hQ hP hW V
  rw [hF] at R
  exact R

/-- The mode of functions related now, at strongly polynomial functors
(`Typ.StronglyPolynomial`): `fmap` applies its functions only while it
evaluates. -/
def FmapMode.now : FmapMode where
  Ok := Typ.StronglyPolynomial
  arr := False
  Inv _ _ := True
  inv_refl _ := trivial
  inv_trans _ _ := trivial
  ok_prod h := h
  ok_sum h := h
  ok_arr hX hY hopen := hopen (Typ.Wf.arr hX hY)
  ok_sig h := h
  ok_mu h := h
  ok_substAll h := h.substAll

/-- The mode of each machine alone, at polynomial functors
(`Typ.Polynomial`): `fmap` allocates nothing, so the results pair
nothing new. -/
def FmapMode.alone : FmapMode where
  Ok := Typ.Polynomial
  arr := True
  Inv W W' := W'.ρ = W.ρ ∧ W'.isl = W.isl
  inv_refl _ := ⟨rfl, rfl⟩
  inv_trans h h' := ⟨h'.1.trans h.1, h'.2.trans h.2⟩
  ok_prod h := h
  ok_sum h := h
  ok_arr _ _ _ := trivial
  ok_sig h := h
  ok_mu h := h
  ok_substAll h := h.substAll

-------------------------------------------
-- Compatibility for `recur`, steps now  --
-------------------------------------------

/-- **Compatibility for `recur` with steps related now**, at a strongly
polynomial functor, for any relation on substitutions: the steps run now, in
the results of the world the `recur` is evaluated in, so neither `R` nor `R'`
need survive a tick. -/
theorem LogEqR.recur_now {Δ Γ R R' i s₁ s₂ t₁ t₂ A B} (hR : SubstRel Γ R)
    (hR' : ∀ {j W γ₁ γ₂} {u₁ u₂ : MVal}, R j W γ₁ γ₂ → VRel j (A.sub (μ A ⨂ B)) W u₁ u₂ →
      R' j W (u₁.val :: γ₁) (u₂.val :: γ₂))
    (hSPoly : A.StronglyPolynomial) (hA : (μ A).Closed) (hB : B.Closed)
    (ts : Typed₂ Δ (A.sub (μ A ⨂ B) :: Γ) s₁ s₂ B)
    (ht : LogEqR Δ R i t₁ t₂ (μ A)) (hs : LogEqR Δ R' i s₁ s₂ B) :
    LogEqR Δ R i (Term.recur A B s₁ t₁) (Term.recur A B s₂ t₂) B := by
  intro j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨c₁, c₂, W₁, R₁, R₂, X₁, Vc⟩ := ht.run hj hW hΔ C
  obtain ⟨r₁, r₂, W₂, S₁, S₂, X₂, -, Vr⟩ :=
    recur_mode_closed FmapMode.now (i := j) hSPoly hA hB (fun _ _ => True)
      (fun j' W' => R j' W' γ₁ γ₂ ∧ W'.Over Δ) (fun X ⟨C', hΔ'⟩ => ⟨hR.mono C' X, hΔ'.mono X.toLe⟩)
      (fun _ ⟨C', hΔ'⟩ => ⟨HasType.subs (Γ := [A.sub (μ A ⨂ B)]) (hR.typedL C')
          (ts.left.le (AList.le_empty _) hΔ'.le₁),
        HasType.subs (Γ := [A.sub (μ A ⨂ B)]) (hR.typedR C')
          (ts.right.le (AList.le_empty _) hΔ'.le₂)⟩)
      (fun h => (h : False).elim)
      (fun {j' W' w₁ w₂} hj' _ ⟨C', hΔ'⟩ hW' Vw => by
        have Vw' : VRel j' (A.sub (μ A ⨂ B)) W' w₁ w₂ :=
          VRelE.sub_le (ρ := []) hA.mu_body (Typ.Wf.prod hA hB) Vw
        refine Rel.term_le (fun _ _ _ _ h => ⟨trivial, h⟩)
          (?_ : TRel j' B W' ((s₁.subs γ₁ 1).sub w₁.val) ((s₂.subs γ₂ 1).sub w₂.val))
        rw [Term.sub, Term.subs_subs_closed (hR.closedL C'), Term.sub,
          Term.subs_subs_closed (hR.closedR C')]
        exact hs j' (hj'.trans hj) W' hW' hΔ' _ _ (hR' C' Vw'))
      (fun h => (h : False).elim) ⟨hR.mono C X₁, hΔ.mono X₁.toLe⟩ X₁.wf Vc
  exact TRel.intro (Eval.recur_of_value R₁ S₁) (Eval.recur_of_value R₂ S₂) (X₁.trans X₂) Vr

end Equality
