import Rizzo.Equality.Properties

/-!
Substituting closed types for type variables in the logical relation: the relation
at `D` with a variable interpreted canonically by a closed `T` is the relation at `D`
with `T` substituted. The signal clause needs environments whose entries contain the
relation at their closed types (`SemTy.Full`).
-/

open Typ

namespace Equality

-----------------------------------
-- Unfolding the relation at μ   --
-----------------------------------

lemma VRelE.mu_eq {F} {ρ : SemEnv} : (μ F).Wf ρ.length → VRelE (μ F) ρ = Rel.lfp (muΦ F ρ) := by
  intro hw
  funext i W v₁ v₂
  exact propext ⟨fun h => (VRelE.mu_def.mp h).2, fun h => VRelE.mu_def.mpr ⟨hw, h⟩⟩

/-- The entry interpreting a closed type by the relation at it. -/
def SemTy.canon (A : Typ) : SemTy := ⟨A, VRelE A []⟩

@[simp] lemma SemTy.canon_type {A} : (SemTy.canon A).type = A := rfl

/-- The entry interpreting a type over `ρ` by the relation at it there. -/
def SemTy.cap (A : Typ) (ρ : SemEnv) : SemTy := ⟨A.substAll ρ.types, VRelE A ρ⟩

@[simp] lemma SemTy.cap_type {A : Typ} {ρ : SemEnv} :
    (SemTy.cap A ρ).type = A.substAll ρ.types := rfl

@[simp] lemma SemTy.cap_nil {A} : SemTy.cap A [] = SemTy.canon A := by
  simp [SemTy.cap, SemTy.canon]

/-- Unfolding the relation at a μ-type over `ρ`: related `cons`es of values related at
the body, the μ's variable interpreted by the relation at the μ-type. -/
lemma VRelE.mu_unfold {F : Typ} {ρ : SemEnv} (hw : (μ F).Wf ρ.length) {i W} {v₁ v₂ : MVal} :
    VRelE (μ F) ρ i W v₁ v₂ ↔ ∃ u₁ u₂,
      v₁ = MVal.cons (F.muBody ρ.types) u₁ ∧ v₂ = MVal.cons (F.muBody ρ.types) u₂ ∧
      VRelE F (SemTy.cap (μ F) ρ :: ρ) i W u₁ u₂ := by
  have hF := hw.mu_body
  have e : SemTy.cap (μ F) ρ = ⟨(μ F).substAll ρ.types, Rel.lfp (muΦ F ρ)⟩ := by
    simp only [SemTy.cap, VRelE.mu_eq hw]
  rw [VRelE.mu_eq hw, e]
  exact ⟨fun h => Rel.lfp_unfold (muΦ_mono hF) h, fun h => Rel.lfp_fold (muΦ_mono hF) h⟩

/-- The same at a closed μ-type, in any environment. -/
lemma VRelE.mu_unfold_closed {F} {ρ : SemEnv} (hcl : (μ F).Closed) {i W} {v₁ v₂ : MVal} :
    VRelE (μ F) ρ i W v₁ v₂ ↔ ∃ u₁ u₂, v₁ = MVal.cons F u₁ ∧ v₂ = MVal.cons F u₂ ∧
      VRelE F [SemTy.canon (μ F)] i W u₁ u₂ := by
  rw [VRelE.closed hcl, VRelE.mu_unfold (ρ := []) hcl]
  simp only [SemTy.cap_nil, Typ.muBody, SemEnv.types_nil, List.map_nil,
    Typ.substAll_var0]

---------------------------------------------
-- The body of a μ-type, and substitution  --
---------------------------------------------

/-- Substituting closed `T` for variable `k`, then the environment's types, is
substituting the environment's types with `T` inserted at `k`. -/
private lemma subAt_types {C T : Typ} {ρ₁ ρ₂ : SemEnv} : C.Wf (ρ₁.length + ρ₂.length + 1) →
    T.Closed →
    C.substAll (ρ₁ ++ SemTy.canon T :: ρ₂).types =
      (C.subAt ρ₁.length T).substAll (ρ₁ ++ ρ₂).types := by
  intro hC hT
  rw [SemEnv.types_append, SemEnv.types_append, SemEnv.types_cons, SemTy.canon_type,
    ← SemEnv.types_length (ρ := ρ₁), Typ.subAt_substAll (by simpa using hC) hT]

private lemma subAt_get {T} {ρ₁ ρ₂ : SemEnv} {k} : k < ρ₁.length →
    (ρ₁ ++ SemTy.canon T :: ρ₂)[k]? = (ρ₁ ++ ρ₂)[k]? := by
  intro hk
  rw [List.getElem?_append_left hk, List.getElem?_append_left hk]

/-- **Substituting a closed type for a variable.** The relation at `D` with variable `k`
interpreted canonically by a closed `T` is the relation at `D` with `T` substituted. -/
theorem VRelE.subAt_eq {D : Typ} {ρ₂ : SemEnv} {T : Typ} : T.Closed →
    ∀ {ρ₁ : SemEnv}, D.Wf (ρ₁.length + ρ₂.length + 1) →
    VRelE D (ρ₁ ++ SemTy.canon T :: ρ₂) = VRelE (D.subAt ρ₁.length T) (ρ₁ ++ ρ₂) := by
  intro hT
  induction D with
  | unit => intros; simp only [Typ.subAt, VRelE.unit_eq]
  | prod A B ihA ihB =>
      intro ρ₁ hD; cases hD with | prod hA hB =>
      simp only [VRelE.prod_eq, Typ.subAt]; rw [ihA hA, ihB hB]
  | sum A B ihA ihB =>
      intro ρ₁ hD; cases hD with | sum hA hB =>
      simp only [VRelE.sum_eq, Typ.subAt]; rw [ihA hA, ihB hB]
  | arr A B _ ihB =>
      intro ρ₁ hD
      have e := subAt_types hD hT
      cases hD with | arr hA hB =>
      simp only [VRelE.arr_eq, Typ.subAt, hA.subAt_ge (Nat.zero_le _)] at e ⊢
      rw [e, VRelE.closed hA (ρ := ρ₁ ++ SemTy.canon T :: ρ₂), VRelE.closed hA (ρ := ρ₁ ++ ρ₂), ihB hB]
  | chan A _ =>
      intro ρ₁ hD; cases hD with | chan hA =>
      simp only [VRelE.chan_eq, Typ.subAt, hA.subAt_ge (Nat.zero_le _), Typ.substAll_closed hA]
  | sig B ihB =>
      intro ρ₁ hD; cases hD with | sig hB =>
      have e := subAt_types hB hT
      simp only [VRelE.sig_eq, Typ.subAt]; rw [e, ihB hB]
  | delayA A _ =>
      intro ρ₁ hD; cases hD with | delayA hA =>
      simp only [VRelE.delayA_eq, Typ.subAt, hA.subAt_ge (Nat.zero_le _), Typ.substAll_closed hA]
      rw [VRelE.closed hA (ρ := ρ₁ ++ SemTy.canon T :: ρ₂), VRelE.closed hA (ρ := ρ₁ ++ ρ₂)]
  | delayE A _ =>
      intro ρ₁ hD; cases hD with | delayE hA =>
      simp only [VRelE.delayE_eq, Typ.subAt, hA.subAt_ge (Nat.zero_le _), Typ.substAll_closed hA]
      rw [VRelE.closed hA (ρ := ρ₁ ++ SemTy.canon T :: ρ₂), VRelE.closed hA (ρ := ρ₁ ++ ρ₂)]
  | var k =>
      intro ρ₁ hD; cases hD with | var hk =>
      simp only [Typ.subAt]
      rcases Nat.lt_trichotomy k ρ₁.length with h | rfl | h
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        exact VRelE.congr (Typ.Wf.var (Nat.lt_succ_self k)) (fun j hj => subAt_get (by omega))
      · rw [ite_eq_left rfl, VRelE.closed hT]
        funext i W v₁ v₂
        rw [VRelE.var_def]
        apply propext
        constructor
        · rintro ⟨E, hE, V⟩
          rw [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
            Option.some.injEq] at hE
          subst hE; exact V
        · intro V
          exact ⟨SemTy.canon T, by
            rw [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero], V⟩
      · rw [ite_eq_right (by omega), ite_eq_left h]
        funext i W v₁ v₂
        rw [VRelE.var_def, VRelE.var_def, List.getElem?_append_right (by omega),
          List.getElem?_append_right (by omega),
          show k - ρ₁.length = (k - 1 - ρ₁.length) + 1 by omega, List.getElem?_cons_succ]
  | mu G ihG =>
      intro ρ₁ hD
      have hD' := hD
      have hty := subAt_types hD hT
      cases hD with | mu WG =>
      have hann : G.muBody (ρ₁ ++ SemTy.canon T :: ρ₂).types =
          (G.subAt (ρ₁.length + 1) (T.shift 0)).muBody (ρ₁ ++ ρ₂).types := by
        simp only [Typ.muBody, SemEnv.types_append, SemEnv.types_cons, SemTy.canon_type,
          List.map_append, List.map_cons, Typ.shift_closed hT]
        rw [← List.cons_append, ← List.cons_append]
        have := Typ.subAt_substAll (A := G) (Cs₁ := α₀ :: ρ₁.types.map (Typ.shift 0))
          (Cs₂ := ρ₂.types.map (Typ.shift 0)) (T := T)
          (by simp only [List.length_cons, List.length_map, SemEnv.types_length]
              exact WG.mono (by omega)) hT
        simp only [List.length_cons, List.length_map, SemEnv.types_length] at this
        exact this.symm
      have hrel : ∀ X : Rel,
          VRelE G (⟨(μ G).substAll (ρ₁ ++ SemTy.canon T :: ρ₂).types, X⟩ :: (ρ₁ ++ SemTy.canon T :: ρ₂)) =
          VRelE (G.subAt (ρ₁.length + 1) (T.shift 0))
            (⟨((μ G).subAt ρ₁.length T).substAll (ρ₁ ++ ρ₂).types, X⟩ :: (ρ₁ ++ ρ₂)) := by
        intro X
        rw [Typ.shift_closed hT, hty]
        exact ihG (ρ₁ := ⟨_, X⟩ :: ρ₁) (by simp only [List.length_cons]; exact WG.mono (by omega))
      have hwf : (μ G).Wf (ρ₁ ++ SemTy.canon T :: ρ₂).length ↔
          ((μ G).subAt ρ₁.length T).Wf (ρ₁ ++ ρ₂).length := by
        constructor
        · intro _
          simp only [List.length_append]
          exact Typ.Wf.subAt (by simpa [Nat.add_right_comm] using hD') (by omega)
            (hT.mono (Nat.zero_le _))
        · intro _
          simp only [List.length_append, List.length_cons]
          exact hD'.mono (by omega)
      have e : muΦ G (ρ₁ ++ SemTy.canon T :: ρ₂) =
          muΦ (G.subAt (ρ₁.length + 1) (T.shift 0)) (ρ₁ ++ ρ₂) := by
        funext X
        show Rel.muOper (G.muBody (ρ₁ ++ SemTy.canon T :: ρ₂).types)
            (VRelE G (⟨(μ G).substAll (ρ₁ ++ SemTy.canon T :: ρ₂).types, X⟩ ::
              (ρ₁ ++ SemTy.canon T :: ρ₂))) =
          Rel.muOper ((G.subAt (ρ₁.length + 1) (T.shift 0)).muBody (ρ₁ ++ ρ₂).types)
            (VRelE (G.subAt (ρ₁.length + 1) (T.shift 0))
              (⟨((μ G).subAt ρ₁.length T).substAll (ρ₁ ++ ρ₂).types, X⟩ :: (ρ₁ ++ ρ₂)))
        rw [hann, hrel X]
      funext i W v₁ v₂
      apply propext
      simp only [Typ.subAt]
      rw [VRelE.mu_def, VRelE.mu_def, ← e]
      exact and_congr_left fun _ => hwf

/-- `VRelE.subAt_eq` at the first variable. -/
lemma VRelE.sub_eq {D : Typ} {ρ : SemEnv} (hD : D.Wf (ρ.length + 1)) {T : Typ} : T.Closed →
    VRelE D (SemTy.canon T :: ρ) = VRelE (D.sub T) ρ :=
  fun hT => VRelE.subAt_eq (ρ₁ := []) hT (by simpa using hD)

lemma VRelE.sub_le {D : Typ} {ρ : SemEnv} (hD : D.Wf (ρ.length + 1)) {T : Typ} : T.Closed →
    Rel.Le (VRelE D (SemTy.canon T :: ρ)) (VRelE (D.sub T) ρ) := by
  intro hT
  rw [VRelE.sub_eq hD hT]; exact Rel.Le.refl _

lemma VRelE.sub_ge {D : Typ} {ρ : SemEnv} (hD : D.Wf (ρ.length + 1)) {T : Typ} : T.Closed →
    Rel.Le (VRelE (D.sub T) ρ) (VRelE D (SemTy.canon T :: ρ)) := by
  intro hT
  rw [VRelE.sub_eq hD hT]; exact Rel.Le.refl _

/-- **Folding** a value related at the unfolded μ-type into related `cons`es. -/
lemma VRel.cons {F : Typ} (hcl : (μ F).Closed) {i W} {u₁ u₂ : MVal} :
    VRel i (F.sub (μ F)) W u₁ u₂ → VRel i (μ F) W (MVal.cons F u₁) (MVal.cons F u₂) := by
  intro V
  exact (VRelE.mu_unfold_closed hcl).mpr
    ⟨u₁, u₂, rfl, rfl, VRelE.sub_ge (ρ := []) hcl.mu_body hcl V⟩

/-- **Unfolding**: related values at a μ-type are `cons`es of values related at the
unfolded type. -/
lemma VRel.uncons {F : Typ} {i W} {v₁ v₂ : MVal} :
    VRel i (μ F) W v₁ v₂ → (μ F).Closed ∧ ∃ u₁ u₂, v₁ = MVal.cons F u₁ ∧ v₂ = MVal.cons F u₂ ∧
      VRel i (F.sub (μ F)) W u₁ u₂ := by
  intro V
  have hcl : (μ F).Closed := (VRelE.mu_def.mp V).1
  obtain ⟨u₁, u₂, e₁, e₂, U⟩ := (VRelE.mu_unfold_closed hcl).mp V
  exact ⟨hcl, u₁, u₂, e₁, e₂, VRelE.sub_le (ρ := []) hcl.mu_body hcl U⟩

/-- **Related values of a value type are related in every world.** By induction on the
value, since a μ-type unfolds to a larger type. -/
lemma VRel.data_any {A : Typ} (hD : A.IsValueType) {i W W'} {v₁ v₂ : MVal} :
    VRel i A W v₁ v₂ → VRel i A W' v₁ v₂ := by
  induction h : sizeOf v₁.val using Nat.strong_induction_on generalizing A v₁ v₂ with
  | _ n ih =>
  intro V
  cases A with
  | unit => exact VRel.unit_def.mpr (VRel.unit_def.mp V)
  | prod A B =>
      obtain ⟨a₁, a₂, b₁, b₂, rfl, rfl, Va, Vb⟩ := VRel.prod_def.mp V
      exact VRel.pair (ih _ (by subst h; simp [MVal.pair]; omega) hD.1 rfl Va)
        (ih _ (by subst h; simp [MVal.pair]; omega) hD.2 rfl Vb)
  | sum A B =>
      rcases VRel.sum_def.mp V with ⟨a₁, a₂, rfl, rfl, Va⟩ | ⟨b₁, b₂, rfl, rfl, Vb⟩
      · exact VRel.in1 (ih _ (by subst h; simp [MVal.in1]) hD.1 rfl Va)
      · exact VRel.in2 (ih _ (by subst h; simp [MVal.in2]) hD.2 rfl Vb)
  | mu F =>
      obtain ⟨hcl, u₁, u₂, rfl, rfl, U⟩ := VRel.uncons V
      exact VRel.cons hcl (ih _ (by subst h; simp [MVal.cons]; omega) (Typ.IsValueType.sub (A := F) hD hD)
        rfl U)
  | var => simp at V
  | _ => exact absurd hD id

---------------------------------------------------
-- Environments that contain the closed relation --
---------------------------------------------------

/-- The environment interpreting each variable by the relation at a closed type. -/
def SemEnv.canon (Ts : List Typ) : SemEnv := Ts.map SemTy.canon

@[simp] lemma SemEnv.canon_types {Ts : List Typ} : (SemEnv.canon Ts).types = Ts := by
  simp [SemEnv.canon, SemEnv.types, Function.comp_def]

@[simp] lemma SemEnv.canon_length {Ts : List Typ} : (SemEnv.canon Ts).length = Ts.length := by
  simp [SemEnv.canon]

/-- Over canonical entries the relation is the relation at the substituted type. -/
theorem VRelE.canonEnv_eq : ∀ (Ts : List Typ), (∀ T ∈ Ts, T.Closed) → ∀ {A : Typ},
    A.Wf Ts.length → VRelE A (SemEnv.canon Ts) = VRelE (A.substAll Ts) [] := by
  intro Ts
  induction Ts using List.reverseRecOn with
  | nil => intro _ A _; simp [SemEnv.canon, Typ.substAll_nil]
  | append_singleton Ts T ih =>
      intro hTs A hA
      have hT : T.Closed := hTs T (by simp)
      have hTs' : ∀ T' ∈ Ts, T'.Closed := fun T' h => hTs T' (by simp [h])
      have hA' : A.Wf ((SemEnv.canon Ts).length + ([] : SemEnv).length + 1) := by
        simpa using hA
      have e₁ : VRelE A (SemEnv.canon (Ts ++ [T])) = VRelE (A.subAt Ts.length T) (SemEnv.canon Ts) := by
        have := VRelE.subAt_eq (D := A) (ρ₂ := []) hT (ρ₁ := SemEnv.canon Ts) hA'
        simpa [SemEnv.canon] using this
      have hw : (A.subAt Ts.length T).Wf Ts.length :=
        Typ.Wf.subAt (by simpa using hA) (le_refl _) (hT.mono (Nat.zero_le _))
      have e₂ : (A.subAt Ts.length T).substAll Ts = A.substAll (Ts ++ [T]) := by
        have := subAt_types (C := A) (T := T) (ρ₁ := SemEnv.canon Ts) (ρ₂ := []) hA' hT
        simpa [SemEnv.types_append] using this.symm
      rw [e₁, ih hTs' hw, e₂]

/-- An entry whose relation contains the relation at its closed type. -/
def SemTy.Full (E : SemTy) : Prop :=
  ∀ ⦃i W⦄ ⦃v₁ v₂ : MVal⦄, VRelE E.type [] i W v₁ v₂ → E.rel i W v₁ v₂

/-- **Fullness.** Over an environment of `Full` entries, the relation at a type contains
the relation at the closed type it stands for. -/
theorem VRelE.full {A : Typ} {ρ : SemEnv} : A.Wf ρ.length → (∀ T ∈ ρ.types, T.Closed) →
    SemEnv.All SemTy.Full ρ → Rel.Le (VRelE (A.substAll ρ.types) []) (VRelE A ρ) := by
  intro hA hc hρ
  have hle : SemEnv.Le (SemEnv.canon ρ.types) ρ := by
    have : ∀ (ρ : SemEnv), SemEnv.All SemTy.Full ρ → SemEnv.Le (SemEnv.canon ρ.types) ρ := by
      intro ρ
      induction ρ with
      | nil => intro _; exact List.Forall₂.nil
      | cons E ρ ih =>
          intro h
          exact List.Forall₂.cons ⟨rfl, fun _ _ _ _ V => h E (List.mem_cons_self) V⟩
            (ih h.tail)
    exact this ρ hρ
  rw [← VRelE.canonEnv_eq ρ.types hc (by simpa using hA)]
  exact VRelE.env_mono (by simpa using hA) hle

end Equality
