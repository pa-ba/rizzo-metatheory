import Rizzo.Equality.Causality

/-!
Routine properties of the logical relation: Kripke monotonicity, downward closure,
closedness and typing of related values, stored tails and worlds. Each is proved per
clause, then by induction on the type (Park induction at μ).
-/

open Typ

namespace Equality

/-- Every entry of the environment has the property `P`. -/
def SemEnv.All (P : SemTy → Prop) (ρ : SemEnv) : Prop := ∀ E ∈ ρ, P E

lemma SemEnv.All.nil {P : SemTy → Prop} : SemEnv.All P [] := fun _ h => by simp at h

lemma SemEnv.All.get {P : SemTy → Prop} {ρ : SemEnv} {n : Nat} {E : SemTy} :
    SemEnv.All P ρ → ρ[n]? = some E → P E :=
  fun h hn => h E (List.mem_of_getElem? hn)

lemma SemEnv.All.cons {P : SemTy → Prop} {E : SemTy} {ρ : SemEnv} : P E → SemEnv.All P ρ →
    SemEnv.All P (E :: ρ) := by
  intro hE hρ
  intro E' hE'
  rcases List.mem_cons.mp hE' with rfl | hE'
  · exact hE
  · exact hρ E' hE'

lemma SemEnv.All.tail {P : SemTy → Prop} {E : SemTy} {ρ : SemEnv} : SemEnv.All P (E :: ρ) →
    SemEnv.All P ρ :=
  fun h => fun E' hE' => h E' (List.mem_cons_of_mem _ hE')

/-- The types of an environment whose entries carry closed types are closed. -/
lemma SemEnv.All.types_closed {ρ : SemEnv} : SemEnv.All (fun E => E.type.Closed) ρ →
    ∀ C ∈ ρ.types, C.Closed := by
  intro h
  intro C hC
  obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hC
  exact h E hE

/-- Pointwise inclusion of environments: the same types, smaller relations. -/
def SemEnv.Le (ρ ρ' : SemEnv) : Prop :=
  List.Forall₂ (fun E E' => E.type = E'.type ∧ Rel.Le E.rel E'.rel) ρ ρ'

lemma SemEnv.Le.refl (ρ : SemEnv) : SemEnv.Le ρ ρ :=
  List.forall₂_same.mpr (fun _ _ => ⟨rfl, Rel.Le.refl _⟩)

lemma SemEnv.Le.cons {T} {X Y : Rel} {ρ ρ' : SemEnv} : Rel.Le X Y → SemEnv.Le ρ ρ' →
    SemEnv.Le (⟨T, X⟩ :: ρ) (⟨T, Y⟩ :: ρ') :=
  fun hr h => List.Forall₂.cons ⟨rfl, hr⟩ h

lemma SemEnv.Le.types {ρ ρ' : SemEnv} : SemEnv.Le ρ ρ' → ρ.types = ρ'.types := by
  intro h
  induction h with
  | nil => rfl
  | cons hE _ ih => simp only [SemEnv.types_cons, hE.1, ih]

lemma SemEnv.Le.length {ρ ρ' : SemEnv} : SemEnv.Le ρ ρ' → ρ.length = ρ'.length :=
  fun h => List.Forall₂.length_eq h

lemma SemEnv.Le.get {ρ ρ' : SemEnv} (h : SemEnv.Le ρ ρ') {k : Nat} {E : SemTy}
    (hk : ρ[k]? = some E) : ∃ E', ρ'[k]? = some E' ∧ E.type = E'.type ∧ Rel.Le E.rel E'.rel := by
  induction h generalizing k with
  | nil => simp at hk
  | cons hE _ ih =>
      cases k with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk; exact ⟨_, rfl, hE⟩
      | succ k => simpa using ih (by simpa using hk)

-------------------------------------------
-- The clauses, in the relation's frame  --
-------------------------------------------

lemma Rel.term_def {R : Rel} {i W s t} : R.term Frame.std i W s t ↔
    ∃ (v₁ v₂ : MVal) (W' : World),
      (s, W.ε₁) ⇓ (v₁, W'.ε₁) ∧ (t, W.ε₂) ⇓ (v₂, W'.ε₂) ∧ World.Ext i W W' ∧ R i W' v₁ v₂ :=
  Iff.rfl

lemma Rel.arr_def {T} {RA RB : Rel} {i W} {v₁ v₂ : MVal} :
    Rel.arr Frame.std T RA RB i W v₁ v₂ ↔ ∃ t₁ t₂, v₁ = .lam t₁ ∧ v₂ = .lam t₂ ∧
      (⊢[W.Δ₁, W.ε₁.now.type] Term.lam t₁ ⦂ T) ∧ (⊢[W.Δ₂, W.ε₂.now.type] Term.lam t₂ ⦂ T) ∧
      (∀ j, j ≤ i → ∀ W', W.le W' → W'.Wf j → ∀ u₁ u₂, RA j W' u₁ u₂ →
        RB.term Frame.std j W' (t₁.sub u₁.val) (t₂.sub u₂.val)) ∧
      (∀ j, j < i → ∀ τ W', Tick j W τ W' → Rel.arr Frame.std T RA RB j W' v₁ v₂) := by
  rw [Rel.arr]; rfl

lemma Rel.laterA_def {A} {R : Rel} {i W} {v₁ v₂ : MVal} :
    Rel.laterA Frame.std A R i W v₁ v₂ ↔ ∃ t₁ t₂, v₁ = .delay t₁ ∧ v₂ = .delay t₂ ∧
      (⊢[W.Δ₁, W.ε₁.now.type] t₁ ⦂ A) ∧ (⊢[W.Δ₂, W.ε₂.now.type] t₂ ⦂ A) ∧
      ∀ j, j < i → ∀ τ W', Tick j W τ W' →
        R.term Frame.std j W' t₁ t₂ ∧ Rel.laterA Frame.std A R j W' v₁ v₂ := by
  rw [Rel.laterA]; rfl

lemma Rel.laterE_def {A} {R : Rel} {i W} {v₁ v₂ : MVal} :
    Rel.laterE Frame.std A R i W v₁ v₂ ↔
      (⊢[W.Δ₁, W.ε₁.now.type] v₁.val ⦂ Ⓔ A) ∧ (⊢[W.Δ₂, W.ε₂.now.type] v₂.val ⦂ Ⓔ A) ∧
      ∀ j, j < i → ∀ τ W', Tick j W τ W' →
        (v₁.tickedOn W'.ε₁.now τ.ev₁ = v₂.tickedOn W'.ε₂.now τ.ev₂) ∧
        (∀ e₁ e₂, τ = .both e₁ e₂ → v₁.ticked W'.ε₁.now e₁.chan = true →
          ∃ w₁ w₂ W'', World.Ext j W' W'' ∧
            (v₁, W'.ε₁) [e₁]⇘ (w₁, W''.ε₁) ∧ (v₂, W'.ε₂) [e₂]⇘ (w₂, W''.ε₂) ∧
            R j W'' w₁ w₂) ∧
        Rel.laterE Frame.std A R j W' v₁ v₂ := by
  rw [Rel.laterE]; rfl

lemma Rel.sig_def {B} {RB : Rel} {i W} {v₁ v₂ : MVal} :
    Rel.sig B RB i W v₁ v₂ ↔ ∃ l₁ l₂ s₁ s₂,
      v₁ = .loc l₁ ∧ v₂ = .loc l₂ ∧
      W.ε₁.now.lookup l₁ = some s₁ ∧ W.ε₂.now.lookup l₂ = some s₂ ∧
      s₁.type = B ∧ s₂.type = B ∧
      RB i W s₁.head s₂.head ∧ W.Linked B (MVal.tail l₁) (MVal.tail l₂) :=
  Iff.rfl

---------------------------------------------
-- The clauses are monotone in components  --
---------------------------------------------

lemma Rel.term_le {F : Frame} {R S : Rel} (h : Rel.Le R S) {i W s t} :
    R.term F i W s t → S.term F i W s t :=
  fun ⟨v₁, v₂, W', R₁, R₂, X, V⟩ => ⟨v₁, v₂, W', R₁, R₂, X, h V⟩

lemma Rel.arr_le {F : Frame} {T} {RA RB RB' : Rel} : Rel.Le RB RB' →
    Rel.Le (Rel.arr F T RA RB) (Rel.arr F T RA RB') := by
  intro h
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
      intro W v₁ v₂ V
      rw [Rel.arr] at V ⊢
      obtain ⟨t₁, t₂, e₁, e₂, T₁, T₂, hf, htk⟩ := V
      exact ⟨t₁, t₂, e₁, e₂, T₁, T₂,
        fun j hj W' h' hW u₁ u₂ hu => Rel.term_le h (hf j hj W' h' hW u₁ u₂ hu),
        fun j hj e W' T => ih j hj (htk j hj e W' T)⟩

lemma Rel.sig_le {B} {RB RB' : Rel} : Rel.Le RB RB' → Rel.Le (Rel.sig B RB) (Rel.sig B RB') := by
  intro h
  intro i W v₁ v₂ V
  obtain ⟨l₁, l₂, s₁, s₂, e₁, e₂, hl₁, hl₂, ht₁, ht₂, hhd, hlk⟩ := V
  exact ⟨l₁, l₂, s₁, s₂, e₁, e₂, hl₁, hl₂, ht₁, ht₂, h hhd, hlk⟩

/-- Pointwise inclusion at the positions `P` only (and the same length). -/
def SemEnv.LeOn (P : Nat → Prop) (ρ ρ' : SemEnv) : Prop :=
  ρ.length = ρ'.length ∧ ∀ k (E E' : SemTy), P k → ρ[k]? = some E → ρ'[k]? = some E' →
    E.type = E'.type ∧ Rel.Le E.rel E'.rel

lemma SemEnv.LeOn.mono {P Q : Nat → Prop} {ρ ρ' : SemEnv} : (∀ k, P k → Q k) → SemEnv.LeOn Q ρ ρ' →
    SemEnv.LeOn P ρ ρ' :=
  fun hPQ h => ⟨h.1, fun k E E' hk => h.2 k E E' (hPQ k hk)⟩

lemma SemEnv.LeOn.cons {P : Nat → Prop} {E E' : SemTy} {ρ ρ' : SemEnv} : E.type = E'.type →
    Rel.Le E.rel E'.rel → SemEnv.LeOn (fun k => P (k + 1)) ρ ρ' →
    SemEnv.LeOn P (E :: ρ) (E' :: ρ') := by
  intro ht hr h
  refine ⟨by simp [h.1], fun k F F' hk hF hF' => ?_⟩
  cases k with
  | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hF hF'
      subst hF; subst hF'
      exact ⟨ht, hr⟩
  | succ k =>
      simp only [List.getElem?_cons_succ] at hF hF'
      exact h.2 k F F' hk hF hF'

lemma SemEnv.LeOn.get {P : Nat → Prop} {ρ ρ' : SemEnv} (h : SemEnv.LeOn P ρ ρ') {k} (hk : P k)
    {E : SemTy} : ρ[k]? = some E →
    ∃ E', ρ'[k]? = some E' ∧ E.type = E'.type ∧ Rel.Le E.rel E'.rel := by
  intro hE
  obtain ⟨E', hE'⟩ : ∃ E', ρ'[k]? = some E' :=
    ⟨_, List.getElem?_eq_getElem (h.1 ▸ (List.getElem?_eq_some_iff.mp hE).1)⟩
  exact ⟨E', hE', h.2 k E E' hk hE hE'⟩

lemma SemEnv.LeOn.types {P : Nat → Prop} {ρ ρ' : SemEnv} : SemEnv.LeOn P ρ ρ' →
    ∀ k, P k → (SemEnv.types ρ)[k]? = (SemEnv.types ρ')[k]? := by
  intro h
  intro k hk
  rw [SemEnv.types_getElem?, SemEnv.types_getElem?]
  cases hE : ρ[k]? with
  | none => rw [List.getElem?_eq_none_iff.mpr (h.1 ▸ List.getElem?_eq_none_iff.mp hE)]
  | some E =>
      obtain ⟨E', hE', ht, -⟩ := h.get hk hE
      rw [hE', Option.map_some, Option.map_some, ht]

/-- Pointwise inclusion is inclusion at every position. -/
lemma SemEnv.Le.toLeOn {P : Nat → Prop} {ρ ρ' : SemEnv} (h : SemEnv.Le ρ ρ') :
    SemEnv.LeOn P ρ ρ' :=
  ⟨h.length, fun _ _ _ _ hE hE' => by
    obtain ⟨_, hE'', ht, hr⟩ := h.get hE; rw [hE'] at hE''; cases hE''; exact ⟨ht, hr⟩⟩

/-- The relation is monotone in the environment entries of the variables occurring
in the type; the other entries do not matter. -/
lemma VRelE.env_mono_occurs {A : Typ} : ∀ {ρ ρ' : SemEnv}, A.Wf ρ.length →
    SemEnv.LeOn A.Occurs ρ ρ' → Rel.Le (VRelE A ρ) (VRelE A ρ') := by
  have h0 : ∀ {ρ ρ' : SemEnv}, ∀ k, k < 0 → ρ[k]? = ρ'[k]? :=
    fun k hk => absurd hk (Nat.not_lt_zero k)
  induction A with
  | unit => intro ρ ρ' _ _ i W v₁ v₂ V; rw [VRelE.unit_eq] at V ⊢; exact V
  | mu F ihF =>
      intro ρ ρ' W h i Wd v₁ v₂ V
      cases W with | mu WF =>
      have hrefl : ∀ {σ : SemEnv} {T : Typ} {X Y : Rel}, Rel.Le X Y →
          SemEnv.LeOn F.Occurs (⟨T, X⟩ :: σ) (⟨T, Y⟩ :: σ) := fun hXY =>
        SemEnv.LeOn.cons rfl hXY ⟨rfl, fun k E E' _ hE hE' => by
          rw [hE] at hE'; cases hE'; exact ⟨rfl, Rel.Le.refl _⟩⟩
      have hΦ : ∀ {σ : SemEnv}, σ.length = ρ.length → Rel.MonoOp (muΦ F σ) := by
        intro σ hσ X Y hXY k W₁ b₁ b₂ hb
        obtain ⟨c₁, c₂, e₁', e₂', Hc⟩ := hb
        exact ⟨c₁, c₂, e₁', e₂', ihF (by simpa [hσ] using WF) (hrefl hXY) Hc⟩
      have htypes := h.types
      have emu : (μ F).substAll ρ.types = (μ F).substAll ρ'.types :=
        Typ.substAll_congr_occurs htypes
      have ebody : F.muBody ρ.types = F.muBody ρ'.types := by
        have := emu; simp only [Typ.substAll] at this; exact Typ.mu.inj this
      rw [VRelE.mu_eq_of_mono (hΦ rfl)] at V
      rw [VRelE.mu_eq_of_mono (hΦ h.1.symm)]
      obtain ⟨hw, V⟩ := V
      refine ⟨h.1 ▸ hw, Rel.lfp_le ?_ V⟩
      intro j W₀ u₁ u₂ hu
      obtain ⟨a₁, a₂, e₁, e₂, Ha⟩ := hu
      refine Rel.lfp_fold (hΦ h.1.symm) ⟨a₁, a₂, by rw [e₁, ebody], by rw [e₂, ebody],
        ihF (by simpa using WF) (SemEnv.LeOn.cons (E := ⟨_, Rel.lfp (muΦ F ρ')⟩)
          (E' := ⟨_, Rel.lfp (muΦ F ρ')⟩) emu (Rel.Le.refl _) h) Ha⟩
  | prod A B ihA ihB =>
      intro ρ ρ' W h i Wd v₁ v₂ V; cases W with | prod WA WB =>
      rw [VRelE.prod_eq] at V ⊢
      obtain ⟨a₁, a₂, b₁, b₂, e₁, e₂, hA, hB⟩ := V
      exact ⟨a₁, a₂, b₁, b₂, e₁, e₂, ihA WA (h.mono fun _ => .inl) hA,
        ihB WB (h.mono fun _ => .inr) hB⟩
  | sum A B ihA ihB =>
      intro ρ ρ' W h i Wd v₁ v₂ V; cases W with | sum WA WB =>
      rw [VRelE.sum_eq] at V ⊢
      rcases V with ⟨a₁, a₂, e₁, e₂, hA⟩ | ⟨b₁, b₂, e₁, e₂, hB⟩
      · exact .inl ⟨a₁, a₂, e₁, e₂, ihA WA (h.mono fun _ => .inl) hA⟩
      · exact .inr ⟨b₁, b₂, e₁, e₂, ihB WB (h.mono fun _ => .inr) hB⟩
  | arr A B _ ihB =>
      intro ρ ρ' W h; cases W with | arr WA WB =>
      simp only [VRelE.arr_eq]
      rw [Typ.substAll_congr_occurs (A := A ⟶ B) h.types, VRelE.congr WA h0]
      exact Rel.arr_le (ihB WB (h.mono fun _ => .inr))
  | chan A _ =>
      intro ρ ρ' _ h; simp only [VRelE.chan_eq]
      rw [Typ.substAll_congr_occurs (A := A) h.types]; exact Rel.Le.refl _
  | sig B ihB =>
      intro ρ ρ' W h; cases W with | sig WB =>
      simp only [VRelE.sig_eq]
      rw [Typ.substAll_congr_occurs (A := B) h.types]; exact Rel.sig_le (ihB WB h)
  | delayA A _ =>
      intro ρ ρ' W h; cases W with | delayA WA =>
      simp only [VRelE.delayA_eq]
      rw [Typ.substAll_congr_occurs (A := A) h.types, VRelE.congr WA h0]; exact Rel.Le.refl _
  | delayE A _ =>
      intro ρ ρ' W h; cases W with | delayE WA =>
      simp only [VRelE.delayE_eq]
      rw [Typ.substAll_congr_occurs (A := A) h.types, VRelE.congr WA h0]; exact Rel.Le.refl _
  | var k =>
      intro ρ ρ' _ h i W v₁ v₂ V
      rw [VRelE.var_def] at V ⊢
      obtain ⟨E, hE, V⟩ := V
      obtain ⟨E', hE', -, hle⟩ := h.get rfl hE
      exact ⟨E', hE', hle V⟩

/-- The relation is monotone in the environment, at a well-formed type (variables
occur only positively). -/
lemma VRelE.env_mono {A : Typ} {ρ ρ' : SemEnv} : A.Wf ρ.length → SemEnv.Le ρ ρ' →
    Rel.Le (VRelE A ρ) (VRelE A ρ') :=
  fun hA h => VRelE.env_mono_occurs hA h.toLeOn

---------------
-- μ-types   --
---------------

lemma muΦ_mono {F : Typ} {ρ : SemEnv} : F.Wf (ρ.length + 1) → Rel.MonoOp (muΦ F ρ) := by
  intro hF
  intro X Y h i W v₁ v₂ V
  obtain ⟨u₁, u₂, e₁, e₂, V⟩ := V
  exact ⟨u₁, u₂, e₁, e₂,
    VRelE.env_mono (by simpa using hF) (SemEnv.Le.cons h (SemEnv.Le.refl ρ)) V⟩

/-- The relation at a μ-type is the least fixed point of `muΦ`. -/
lemma VRelE.mu_def {F} {ρ : SemEnv} {i W} {v₁ v₂ : MVal} :
    VRelE (μ F) ρ i W v₁ v₂ ↔ (μ F).Wf ρ.length ∧ Rel.lfp (muΦ F ρ) i W v₁ v₂ := by
  by_cases hw : (μ F).Wf ρ.length
  · rw [VRelE.mu_eq_of_mono (muΦ_mono hw.mu_body)]
  · exact ⟨fun h => absurd (VRelE.mu_wf h) hw, fun h => absurd h.1 hw⟩

/-- Park induction at a μ-type: `P` holds of all related values if it holds of
`cons` of values related at the unfolding, with `P` added at the recursive variable. -/
lemma VRelE.mu_induct {F : Typ} {ρ : SemEnv} {P : Rel}
    (h : ∀ {i W} {a₁ a₂ : MVal}, (μ F).Wf ρ.length →
      VRelE F (⟨(μ F).substAll ρ.types, Rel.inf (Rel.lfp (muΦ F ρ)) P⟩ :: ρ) i W a₁ a₂ →
      P i W (MVal.cons (F.muBody ρ.types) a₁) (MVal.cons (F.muBody ρ.types) a₂)) :
    ∀ {i W} {v₁ v₂ : MVal}, VRelE (μ F) ρ i W v₁ v₂ → P i W v₁ v₂ := by
  intro i W v₁ v₂ V
  obtain ⟨hw, V⟩ := VRelE.mu_def.mp V
  refine Rel.lfp_induct (muΦ_mono hw.mu_body) ?_ V
  intro k W₀ u₁ u₂ hu
  obtain ⟨a₁, a₂, rfl, rfl, Ha⟩ := hu
  exact h hw Ha


-------------------------
-- Kripke monotonicity --
-------------------------

/-- A relation that survives allocation in either machine. -/
def Rel.Mono (R : Rel) : Prop :=
  ∀ ⦃i W W'⦄ ⦃v₁ v₂ : MVal⦄, W.le W' → R i W v₁ v₂ → R i W' v₁ v₂

/-- The typing recorded by the relation survives allocation in the left machine. -/
lemma hasTypeL_mono {W W' : World} {Γ t A} : W.le W' →
    (Γ ⊢[W.Δ₁, W.ε₁.now.type] t ⦂ A) → (Γ ⊢[W'.Δ₁, W'.ε₁.now.type] t ⦂ A) :=
  fun h T => T.le (Heap.le.type _ _ h.now₁) h.chans₁

lemma hasTypeR_mono {W W' : World} {Γ t A} : W.le W' →
    (Γ ⊢[W.Δ₂, W.ε₂.now.type] t ⦂ A) → (Γ ⊢[W'.Δ₂, W'.ε₂.now.type] t ⦂ A) :=
  fun h T => T.le (Heap.le.type _ _ h.now₂) h.chans₂

/-- No induction needed: a tick of a future world is a tick of the world (`TickW.of_le`). -/
lemma Rel.laterE_mono {A} {R : Rel} : Rel.Mono (Rel.laterE Frame.std A R) := by
  intro i W W' v₁ v₂ h V
  rw [Rel.laterE_def] at V ⊢
  exact ⟨hasTypeL_mono h V.1, hasTypeR_mono h V.2.1,
    fun j hj e W'' T => V.2.2 j hj e W'' (T.of_le h)⟩

lemma Rel.laterA_mono {A} {R : Rel} : Rel.Mono (Rel.laterA Frame.std A R) := by
  intro i W W' v₁ v₂ h V
  rw [Rel.laterA_def] at V ⊢
  obtain ⟨t₁, t₂, e₁, e₂, T₁, T₂, hobl⟩ := V
  exact ⟨t₁, t₂, e₁, e₂, hasTypeL_mono h T₁, hasTypeR_mono h T₂,
    fun j hj e W'' T => hobl j hj e W'' (T.of_le h)⟩

lemma Rel.arr_mono {T} {RA RB : Rel} : Rel.Mono (Rel.arr Frame.std T RA RB) := by
  intro i W W' v₁ v₂ h V
  rw [Rel.arr_def] at V ⊢
  obtain ⟨t₁, t₂, e₁, e₂, T₁, T₂, hf, htk⟩ := V
  exact ⟨t₁, t₂, e₁, e₂, hasTypeL_mono h T₁, hasTypeR_mono h T₂,
    fun j hj W'' h'' => hf j hj W'' (h.trans h''),
    fun j hj e W'' T => htk j hj e W'' (T.of_le h)⟩

lemma Rel.sig_mono {B} {RB : Rel} : RB.Mono → Rel.Mono (Rel.sig B RB) := by
  intro hB
  intro i W W' v₁ v₂ h V
  obtain ⟨l₁, l₂, s₁, s₂, e₁, e₂, hl₁, hl₂, ht₁, ht₂, hhd, hlk⟩ := V
  exact ⟨l₁, l₂, s₁, s₂, e₁, e₂, AList.le.lookup h.now₁ hl₁, AList.le.lookup h.now₂ hl₂,
    ht₁, ht₂, hB h hhd, hlk.mono h⟩

/-- Related values stay related as the two machines allocate, in every environment
whose entries do. -/
lemma VRelE.mono {A : Typ} : ∀ {ρ : SemEnv}, SemEnv.All (fun E => E.rel.Mono) ρ →
    (VRelE A ρ).Mono := by
  induction A with
  | unit => intro ρ _ i W W' v₁ v₂ h V; rw [VRelE.unit_eq] at V ⊢; exact V
  | chan =>
      intro ρ _ i W W' v₁ v₂ h V
      rw [VRelE.chan_eq] at V ⊢
      obtain ⟨κ₁, κ₂, h₁, h₂, hb, hκ₁, hκ₂⟩ := V
      exact ⟨κ₁, κ₂, h₁, h₂, h.bij hb, AList.le.lookup h.chans₁ hκ₁, AList.le.lookup h.chans₂ hκ₂⟩
  | var n =>
      intro ρ hρ i W W' v₁ v₂ h V
      rw [VRelE.var_def] at V ⊢
      obtain ⟨E, hE, V⟩ := V
      exact ⟨E, hE, SemEnv.All.get hρ hE h V⟩
  | mu F ihF =>
      intro ρ hρ i W W' v₁ v₂ h V
      refine VRelE.mu_def.mpr ⟨VRelE.mu_wf V, VRelE.mu_induct
        (P := fun i W v₁ v₂ => ∀ W', W.le W' → Rel.lfp (muΦ F ρ) i W' v₁ v₂)
        (fun hw Ha W₁ h₁ => ?_) V W' h⟩
      refine Rel.lfp_fold (muΦ_mono hw.mu_body) ⟨_, _, rfl, rfl, VRelE.env_mono
        (by simpa using hw.mu_body) (SemEnv.Le.cons (fun _ _ _ _ x => x.1) (SemEnv.Le.refl ρ))
        (ihF (SemEnv.All.cons ?_ hρ) h₁ Ha)⟩
      intro k W₂ W₃ b₁ b₂ h₂ hb
      exact ⟨hb.2 W₃ h₂, fun W₄ h₄ => hb.2 W₄ (h₂.trans h₄)⟩
  | delayA => intro ρ _; rw [VRelE.delayA_eq]; exact Rel.laterA_mono
  | delayE => intro ρ _; rw [VRelE.delayE_eq]; exact Rel.laterE_mono
  | arr => intro ρ _; rw [VRelE.arr_eq]; exact Rel.arr_mono
  | sig B ihB => intro ρ hρ; rw [VRelE.sig_eq]; exact Rel.sig_mono (ihB hρ)
  | prod A B ihA ihB =>
      intro ρ hρ i W W' v₁ v₂ h V
      rw [VRelE.prod_eq] at V ⊢
      obtain ⟨a₁, a₂, b₁, b₂, e₁, e₂, hA, hB⟩ := V
      exact ⟨a₁, a₂, b₁, b₂, e₁, e₂, ihA hρ h hA, ihB hρ h hB⟩
  | sum A B ihA ihB =>
      intro ρ hρ i W W' v₁ v₂ h V
      rw [VRelE.sum_eq] at V ⊢
      rcases V with ⟨a₁, a₂, e₁, e₂, hA⟩ | ⟨b₁, b₂, e₁, e₂, hB⟩
      · exact .inl ⟨a₁, a₂, e₁, e₂, ihA hρ h hA⟩
      · exact .inr ⟨b₁, b₂, e₁, e₂, ihB hρ h hB⟩

/-- Related values stay related as the two machines allocate. -/
lemma VRel.mono {A i W W'} {v₁ v₂ : MVal} : W.le W' → VRel i A W v₁ v₂ → VRel i A W' v₁ v₂ :=
  fun h V => VRelE.mono SemEnv.All.nil h V

/-- Stored tails stay related as the two machines allocate. -/
lemma OwnRel.mono {i A W W' o₁ o₂} {v₁ v₂ : MVal} : W.le W' → OwnRel i A W o₁ o₂ v₁ v₂ →
    OwnRel i A W' o₁ o₂ v₁ v₂ := by
  intro h V
  rw [OwnRel_def] at V ⊢
  exact ⟨hasTypeL_mono h V.1, hasTypeR_mono h V.2.1,
    fun j hj e P M A₁ A₂ T S => V.2.2 j hj e P M A₁ A₂ (T.of_le h) (S.of_le h)⟩

lemma CRel.mono {i Γ W W' γ₁ γ₂} : CRel i Γ W γ₁ γ₂ → W.le W' → CRel i Γ W' γ₁ γ₂ := by
  intro C
  induction C with
  | nil => exact fun _ => .nil
  | cons V _ ih => exact fun h => .cons (V.mono h) (ih h)

lemma CRel.append {i Γ₁ Γ₂ W δ₁ δ₂ η₁ η₂} : CRel i Γ₁ W δ₁ δ₂ → CRel i Γ₂ W η₁ η₂ →
    CRel i (Γ₁ ++ Γ₂) W (δ₁ ++ η₁) (δ₂ ++ η₂) := by
  intro C C'
  induction C with
  | nil => exact C'
  | cons V _ ih => exact .cons V (ih C')

----------------------
-- Downward closure --
----------------------

/-- A relation closed downwards in the index. -/
def Rel.Down (R : Rel) : Prop :=
  ∀ ⦃i j W⦄ ⦃v₁ v₂ : MVal⦄, j ≤ i → R i W v₁ v₂ → R j W v₁ v₂

/-- Stored tails are related at every lower index. -/
lemma OwnRel.down {i A j W o₁ o₂} {v₁ v₂ : MVal} : j ≤ i → OwnRel i A W o₁ o₂ v₁ v₂ →
    OwnRel j A W o₁ o₂ v₁ v₂ := by
  intro hj V
  rw [OwnRel_def] at V ⊢
  exact ⟨V.1, V.2.1, fun k hk => V.2.2 k (by omega)⟩

/-- A world well formed at an index is well formed at every lower one. -/
lemma World.Wf.down {i j} {W : World} : j ≤ i → W.Wf i → W.Wf j :=
  fun hj h => World.WfAt.mono_once (fun _ _ _ _ _ _ V => OwnRel.down hj V) h

lemma Rel.laterE_down {A} {R : Rel} : Rel.Down (Rel.laterE Frame.std A R) := by
  intro i j W v₁ v₂ hj V
  rw [Rel.laterE_def] at V ⊢
  exact ⟨V.1, V.2.1, fun k hk => V.2.2 k (by omega)⟩

lemma Rel.laterA_down {A} {R : Rel} : Rel.Down (Rel.laterA Frame.std A R) := by
  intro i j W v₁ v₂ hj V
  rw [Rel.laterA_def] at V ⊢
  obtain ⟨t₁, t₂, e₁, e₂, c₁, c₂, hobl⟩ := V
  exact ⟨t₁, t₂, e₁, e₂, c₁, c₂, fun k hk => hobl k (by omega)⟩

lemma Rel.arr_down {T} {RA RB : Rel} : Rel.Down (Rel.arr Frame.std T RA RB) := by
  intro i j W v₁ v₂ hj V
  rw [Rel.arr_def] at V ⊢
  obtain ⟨t₁, t₂, e₁, e₂, T₁, T₂, hf, htk⟩ := V
  exact ⟨t₁, t₂, e₁, e₂, T₁, T₂, fun k hk => hf k (hk.trans hj),
    fun k hk => htk k (by omega)⟩

/-- Signals: by the heads; links do not depend on the index. -/
lemma Rel.sig_down {B} {RB : Rel} : RB.Down → Rel.Down (Rel.sig B RB) := by
  intro hB
  intro i j W v₁ v₂ hj V
  obtain ⟨l₁, l₂, s₁, s₂, e₁, e₂, hl₁, hl₂, ht₁, ht₂, hhd, hlk⟩ := V
  exact ⟨l₁, l₂, s₁, s₂, e₁, e₂, hl₁, hl₂, ht₁, ht₂, hB hj hhd, hlk⟩

/-- The relation is closed downwards in the step index, in every environment whose
entries are. -/
lemma VRelE.down {A : Typ} : ∀ {ρ : SemEnv}, SemEnv.All (fun E => E.rel.Down) ρ →
    (VRelE A ρ).Down := by
  induction A with
  | unit => intro ρ _ i j W v₁ v₂ hj V; rw [VRelE.unit_eq] at V ⊢; exact V
  | chan => intro ρ _ i j W v₁ v₂ hj V; rw [VRelE.chan_eq] at V ⊢; exact V
  | var n =>
      intro ρ hρ i j W v₁ v₂ hj V
      rw [VRelE.var_def] at V ⊢
      obtain ⟨E, hE, V⟩ := V
      exact ⟨E, hE, SemEnv.All.get hρ hE hj V⟩
  | mu F ihF =>
      intro ρ hρ i j W v₁ v₂ hj V
      refine VRelE.mu_def.mpr ⟨VRelE.mu_wf V, VRelE.mu_induct
        (P := fun i W v₁ v₂ => ∀ j, j ≤ i → Rel.lfp (muΦ F ρ) j W v₁ v₂)
        (fun hw Ha k' hk' => ?_) V j hj⟩
      refine Rel.lfp_fold (muΦ_mono hw.mu_body) ⟨_, _, rfl, rfl, VRelE.env_mono
        (by simpa using hw.mu_body) (SemEnv.Le.cons (fun _ _ _ _ x => x.1) (SemEnv.Le.refl ρ))
        (ihF (SemEnv.All.cons ?_ hρ) hk' Ha)⟩
      intro k₁ k₂ W₂ b₁ b₂ h₂ hb
      exact ⟨hb.2 k₂ h₂, fun k₃ h₃ => hb.2 k₃ (h₃.trans h₂)⟩
  | delayA => intro ρ _; rw [VRelE.delayA_eq]; exact Rel.laterA_down
  | delayE => intro ρ _; rw [VRelE.delayE_eq]; exact Rel.laterE_down
  | arr => intro ρ _; rw [VRelE.arr_eq]; exact Rel.arr_down
  | sig B ihB => intro ρ hρ; rw [VRelE.sig_eq]; exact Rel.sig_down (ihB hρ)
  | prod A B ihA ihB =>
      intro ρ hρ i j W v₁ v₂ hj V
      rw [VRelE.prod_eq] at V ⊢
      obtain ⟨a₁, a₂, b₁, b₂, e₁, e₂, hA, hB⟩ := V
      exact ⟨a₁, a₂, b₁, b₂, e₁, e₂, ihA hρ hj hA, ihB hρ hj hB⟩
  | sum A B ihA ihB =>
      intro ρ hρ i j W v₁ v₂ hj V
      rw [VRelE.sum_eq] at V ⊢
      rcases V with ⟨a₁, a₂, e₁, e₂, hA⟩ | ⟨b₁, b₂, e₁, e₂, hB⟩
      · exact .inl ⟨a₁, a₂, e₁, e₂, ihA hρ hj hA⟩
      · exact .inr ⟨b₁, b₂, e₁, e₂, ihB hρ hj hB⟩

/-- The relation is closed downwards in the step index. -/
lemma VRel.down {i A j W} {v₁ v₂ : MVal} : j ≤ i → VRel i A W v₁ v₂ → VRel j A W v₁ v₂ :=
  fun hj V => VRelE.down SemEnv.All.nil hj V

lemma CRel.down {i j Γ W γ₁ γ₂} : CRel i Γ W γ₁ γ₂ → j ≤ i → CRel j Γ W γ₁ γ₂ := by
  intro C
  induction C with
  | nil => exact fun _ => .nil
  | cons V _ ih => exact fun hj => .cons (V.down hj) (ih hj)

/-- `LogEqR` is closed downwards in the index. -/
lemma LogEqR.down {Δ R i j s t A} : j ≤ i → LogEqR Δ R i s t A → LogEqR Δ R j s t A :=
  fun hj h k hk => h k (hk.trans hj)

-----------------------------------
-- Well-formed worlds, unfolded  --
-----------------------------------

namespace World.Wf

variable {i : Nat} {W : World}

lemma env₁ : W.Wf i → ⊢ W.ε₁ ⦂Env := fun h => World.WfAt.env₁ h
lemma env₂ : W.Wf i → ⊢ W.ε₂ ⦂Env := fun h => World.WfAt.env₂ h
lemma ch : W.Wf i → W.ch.Wf := fun h => World.WfAt.ch h
lemma locs₁ : W.Wf i → ∀ ι ∈ W.isl, ∀ κ ∈ W.isl, ∀ x ∈ ι.locs₁, x ∈ κ.locs₁ → ι = κ :=
  fun h => World.WfAt.locs₁ h
lemma locs₂ : W.Wf i → ∀ ι ∈ W.isl, ∀ κ ∈ W.isl, ∀ x ∈ ι.locs₂, x ∈ κ.locs₂ → ι = κ :=
  fun h => World.WfAt.locs₂ h
lemma just : W.Wf i → ∀ ι ∈ W.isl, ι.Justified (OwnRel i) W := fun h => World.WfAt.just h
lemma base : W.Wf i → ∀ ι ∈ W.isl, ι.base.Wf i := fun h => World.WfAt.base h
lemma mem : W.Wf i → ∀ ι ∈ W.isl, ι.h₁ ∈ W.ε₁.now ∧ ι.h₂ ∈ W.ε₂.now := fun h => World.WfAt.mem h
lemma mem_locs₁ : W.Wf i → ∀ ι ∈ W.isl, ∀ x ∈ ι.locs₁, x ∈ W.ε₁.now := fun h =>
    World.WfAt.mem_locs₁ h
lemma mem_locs₂ : W.Wf i → ∀ ι ∈ W.isl, ∀ x ∈ ι.locs₂, x ∈ W.ε₂.now := fun h =>
    World.WfAt.mem_locs₂ h

/-- The left machine's now heap is well typed. -/
lemma nowL : W.Wf i → ⊢[W.Δ₁] W.ε₁.now ⦂now := fun h => h.env₁.1

lemma nowR : W.Wf i → ⊢[W.Δ₂] W.ε₂.now ⦂now := fun h => h.env₂.1

end World.Wf

/-- A tick world extended by a result, by allocation in both machines, is a tick world. -/
lemma Tick.ext {i} {W W' W'' : World} {τ} : Tick i W τ W' → World.Ext i W' W'' →
    Extend W'.ε₁ W''.ε₁ → Extend W'.ε₂ W''.ε₂ → Tick i W τ W'' :=
  fun T X X₁ X₂ => TickW.ext T X X₁ X₂

--------------------------------------------
-- What the relation records about values --
--------------------------------------------

/-- The part of the `Ⓐ` clause that does not depend on the index. -/
lemma Rel.laterA_wf {F : Frame} {A} {R : Rel} {i W} {v₁ v₂ : MVal} :
    Rel.laterA F A R i W v₁ v₂ → ∃ t₁ t₂,
      v₁ = .delay t₁ ∧ v₂ = .delay t₂ ∧
      (⊢[W.Δ₁, W.ε₁.now.type] t₁ ⦂ A) ∧ (⊢[W.Δ₂, W.ε₂.now.type] t₂ ⦂ A) := by
  intro V
  rw [Rel.laterA] at V
  obtain ⟨t₁, t₂, e₁, e₂, c₁, c₂, -⟩ := V
  exact ⟨t₁, t₂, e₁, e₂, c₁, c₂⟩

/-- The part of the `Ⓔ` clause that does not depend on the index. -/
lemma Rel.laterE_wf {F : Frame} {A} {R : Rel} {i W} {v₁ v₂ : MVal} :
    Rel.laterE F A R i W v₁ v₂ →
    (⊢[W.Δ₁, W.ε₁.now.type] v₁.val ⦂ Ⓔ A) ∧ (⊢[W.Δ₂, W.ε₂.now.type] v₂.val ⦂ Ⓔ A) := by
  intro V; rw [Rel.laterE] at V; exact ⟨V.1, V.2.1⟩

lemma VRel.delayA_wf {i A W} {v₁ v₂ : MVal} : VRel i (Ⓐ A) W v₁ v₂ → ∃ t₁ t₂,
    v₁ = .delay t₁ ∧ v₂ = .delay t₂ ∧
    (⊢[W.Δ₁, W.ε₁.now.type] t₁ ⦂ A) ∧ (⊢[W.Δ₂, W.ε₂.now.type] t₂ ⦂ A) := by
  intro V; rw [VRel, VRelE.nil_delayA] at V; exact Rel.laterA_wf V

lemma VRel.delayE_wf {i A W} {v₁ v₂ : MVal} : VRel i (Ⓔ A) W v₁ v₂ →
    (⊢[W.Δ₁, W.ε₁.now.type] v₁.val ⦂ Ⓔ A) ∧ (⊢[W.Δ₂, W.ε₂.now.type] v₂.val ⦂ Ⓔ A) := by
  intro V; rw [VRel, VRelE.nil_delayE] at V; exact Rel.laterE_wf V

/-- The part of the stored-tail relation that does not depend on the index. -/
lemma OwnRel.wf {i A W o₁ o₂} {v₁ v₂ : MVal} : OwnRel i A W o₁ o₂ v₁ v₂ →
    (⊢[W.Δ₁, W.ε₁.now.type] v₁.val ⦂ Ⓔ A) ∧ (⊢[W.Δ₂, W.ε₂.now.type] v₂.val ⦂ Ⓔ A) := by
  intro V; rw [OwnRel_def] at V; exact ⟨V.1, V.2.1⟩

/-- Values related at `Ⓔ A` are related once, as stored tails. -/
lemma VRel.once {A} : ∀ {i W} {v₁ v₂ : MVal}, VRel i (Ⓔ A) W v₁ v₂ → OnceRel i A W v₁ v₂ := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
      intro W v₁ v₂ V
      rw [VRel.delayE_def] at V
      rw [OnceRel_def]
      refine ⟨V.1, V.2.1, fun j hj e W' T => ?_⟩
      obtain ⟨hagree, htrue, hpers⟩ := V.2.2 j hj e W' T
      exact ⟨hagree, htrue, fun _ => ih j hj hpers⟩

/-- A relation between closed values. -/
def Rel.WfV (R : Rel) : Prop :=
  ∀ ⦃i W⦄ ⦃v₁ v₂ : MVal⦄, R i W v₁ v₂ → v₁.val.Closed ∧ v₂.val.Closed

/-- Related values are closed, in every environment whose entries relate only such. -/
lemma VRelE.wf {A : Typ} : ∀ {ρ : SemEnv}, SemEnv.All (fun E => E.rel.WfV) ρ →
    (VRelE A ρ).WfV := by
  induction A with
  | var n =>
      intro ρ hρ i W v₁ v₂ V
      rw [VRelE.var_def] at V
      obtain ⟨E, hE, V⟩ := V
      exact SemEnv.All.get hρ hE V
  | mu F ihF =>
      intro ρ hρ i W v₁ v₂ V
      refine VRelE.mu_induct (P := fun _ _ v₁ v₂ => v₁.val.Closed ∧ v₂.val.Closed)
        (fun _ Ha => ?_) V
      have h := ihF (SemEnv.All.cons (by exact fun _ _ _ _ hb => hb.2) hρ) Ha
      exact ⟨h.1, h.2⟩
  | unit =>
      intro ρ _ i W v₁ v₂ V
      rw [VRelE.unit_eq] at V
      rw [V.1, V.2]
      exact ⟨trivial, trivial⟩
  | chan =>
      intro ρ _ i W v₁ v₂ V
      rw [VRelE.chan_eq] at V
      obtain ⟨κ₁, κ₂, h₁, h₂, -⟩ := V
      rw [h₁, h₂]
      exact ⟨trivial, trivial⟩
  | delayA A _ =>
      intro ρ _ i W v₁ v₂ V
      rw [VRelE.delayA_eq] at V
      obtain ⟨t₁, t₂, rfl, rfl, T₁, T₂⟩ := Rel.laterA_wf V
      exact ⟨T₁.closedAt, T₂.closedAt⟩
  | delayE A _ =>
      intro ρ _ i W v₁ v₂ V
      rw [VRelE.delayE_eq] at V
      obtain ⟨T₁, T₂⟩ := Rel.laterE_wf V
      exact ⟨T₁.closedAt, T₂.closedAt⟩
  | sig B _ =>
      intro ρ _ i W v₁ v₂ V
      rw [VRelE.sig_eq] at V
      obtain ⟨l₁, l₂, s₁, s₂, rfl, rfl, -⟩ := V
      exact ⟨trivial, trivial⟩
  | arr A B _ _ =>
      intro ρ _ i W v₁ v₂ V
      rw [VRelE.arr_eq, Rel.arr] at V
      obtain ⟨t₁, t₂, rfl, rfl, T₁, T₂, -⟩ := V
      exact ⟨T₁.closedAt, T₂.closedAt⟩
  | prod A B ihA ihB =>
      intro ρ hρ i W v₁ v₂ V
      rw [VRelE.prod_eq] at V
      obtain ⟨a₁, a₂, b₁, b₂, rfl, rfl, hA, hB⟩ := V
      obtain ⟨ca₁, ca₂⟩ := ihA hρ hA
      obtain ⟨cb₁, cb₂⟩ := ihB hρ hB
      exact ⟨⟨ca₁, cb₁⟩, ⟨ca₂, cb₂⟩⟩
  | sum A B ihA ihB =>
      intro ρ hρ i W v₁ v₂ V
      rw [VRelE.sum_eq] at V
      rcases V with ⟨a₁, a₂, rfl, rfl, hA⟩ | ⟨b₁, b₂, rfl, rfl, hB⟩
      · have h := ihA hρ hA; exact h
      · have h := ihB hρ hB; exact h

/-- Related values are closed. -/
lemma VRel.wf {A i W} {v₁ v₂ : MVal} :
    VRel i A W v₁ v₂ →
    v₁.val.Closed ∧ v₂.val.Closed :=
  fun V => VRelE.wf SemEnv.All.nil V

lemma VRel.closedL {i A W} {v₁ v₂ : MVal} : VRel i A W v₁ v₂ → v₁.val.Closed :=
  fun V => V.wf.1

lemma VRel.closedR {i A W} {v₁ v₂ : MVal} : VRel i A W v₁ v₂ → v₂.val.Closed :=
  fun V => V.wf.2

lemma CRel.closedL {i Γ W γ₁ γ₂} : CRel i Γ W γ₁ γ₂ → ∀ u ∈ γ₁, u.Closed := by
  intro C
  induction C with
  | nil => simp
  | cons V _ ih =>
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact V.closedL
      · exact ih u hu

lemma CRel.closedR {i Γ W γ₁ γ₂} : CRel i Γ W γ₁ γ₂ → ∀ u ∈ γ₂, u.Closed := by
  intro C
  induction C with
  | nil => simp
  | cons V _ ih =>
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact V.closedR
      · exact ih u hu

lemma CRel.isMValueL {i Γ W γ₁ γ₂} : CRel i Γ W γ₁ γ₂ → ∀ u ∈ γ₁, IsMValue u := by
  intro C
  induction C with
  | nil => simp
  | cons _ _ ih =>
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · assumption
      · exact ih u hu

lemma CRel.isMValueR {i Γ W γ₁ γ₂} : CRel i Γ W γ₁ γ₂ → ∀ u ∈ γ₂, IsMValue u := by
  intro C
  induction C with
  | nil => simp
  | cons _ _ ih =>
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · assumption
      · exact ih u hu

lemma CRel.length {i Γ W γ₁ γ₂} : CRel i Γ W γ₁ γ₂ → γ₁.length = Γ.length := by
  intro C; induction C with
  | nil => rfl
  | cons _ _ ih => simp [ih]

lemma CRel.lengthR {i Γ W γ₁ γ₂} : CRel i Γ W γ₁ γ₂ → γ₂.length = Γ.length := by
  intro C; induction C with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- The values related substitutions provide for a variable. -/
lemma CRel.get {i Γ W γ₁ γ₂} : CRel i Γ W γ₁ γ₂ → ∀ {x : Nat} {A}, Γ[x]? = some A →
    ∃ u₁ u₂ : MVal, γ₁[x]? = some u₁.val ∧ γ₂[x]? = some u₂.val ∧ VRel i A W u₁ u₂ := by
  intro C
  induction C with
  | nil => intro x A h; simp at h
  | cons V _ ih =>
      intro x A h
      cases x with
      | zero => cases h; exact ⟨_, _, rfl, rfl, V⟩
      | succ x => simpa using ih (by simpa using h)

--------------------------------
-- Related values are typed   --
--------------------------------

/-- An environment entry with a closed type, at which its related values are typed. -/
def SemTy.Typed (E : SemTy) : Prop :=
  E.type.Closed ∧ ∀ ⦃i W⦄ ⦃v₁ v₂ : MVal⦄, E.rel i W v₁ v₂ →
    (⊢[W.Δ₁, W.ε₁.now.type] v₁.val ⦂ E.type) ∧ (⊢[W.Δ₂, W.ε₂.now.type] v₂.val ⦂ E.type)

/-- Related values are well typed at the type with the environment's types
substituted. Well-formedness is needed only for the injections (closed summand). -/
lemma VRelE.typed {A : Typ} : ∀ {ρ : SemEnv}, A.Wf ρ.length → SemEnv.All SemTy.Typed ρ →
    ∀ {i W} {v₁ v₂ : MVal}, VRelE A ρ i W v₁ v₂ →
    (⊢[W.Δ₁, W.ε₁.now.type] v₁.val ⦂ A.substAll ρ.types) ∧
    (⊢[W.Δ₂, W.ε₂.now.type] v₂.val ⦂ A.substAll ρ.types) := by
  induction A with
  | var n =>
      intro ρ _ hρ i W v₁ v₂ V
      rw [VRelE.var_def] at V
      obtain ⟨E, hE, V⟩ := V
      have hty : (Typ.var n).substAll ρ.types = E.type := by
        simp [Typ.substAll, SemEnv.types, List.getD_eq_getElem?_getD, hE]
      rw [hty]
      exact (SemEnv.All.get hρ hE).2 V
  | mu F ihF =>
      intro ρ _ hρ i W v₁ v₂ V
      have hcl : ∀ C ∈ ρ.types, C.Closed := SemEnv.All.types_closed (fun E hE => (hρ E hE).1)
      refine VRelE.mu_induct (P := fun _ W v₁ v₂ =>
        (⊢[W.Δ₁, W.ε₁.now.type] v₁.val ⦂ (μ F).substAll ρ.types) ∧
        (⊢[W.Δ₂, W.ε₂.now.type] v₂.val ⦂ (μ F).substAll ρ.types)) (fun hw Ha => ?_) V
      have hT : ((μ F).substAll ρ.types).Closed := Typ.substAll_Wf_closed (by simpa using hw) hcl
      have h := ihF (by simpa using hw.mu_body)
        (SemEnv.All.cons ⟨hT, by exact fun _ _ _ _ hb => hb.2⟩ hρ) Ha
      simp only [SemEnv.types_cons] at h
      rw [← Typ.muBody_sub (by simpa using hw.mu_body) hcl] at h
      exact ⟨.cons hT h.1, .cons hT h.2⟩
  | unit =>
      intro ρ _ _ i W v₁ v₂ V
      rw [VRelE.unit_eq] at V
      rw [V.1, V.2]
      exact ⟨.unit, .unit⟩
  | chan A _ =>
      intro ρ _ _ i W v₁ v₂ V
      rw [VRelE.chan_eq] at V
      obtain ⟨κ₁, κ₂, h₁, h₂, -, hκ₁, hκ₂⟩ := V
      rw [h₁, h₂]
      exact ⟨.chan hκ₁, .chan hκ₂⟩
  | delayA A _ =>
      intro ρ _ _ i W v₁ v₂ V
      rw [VRelE.delayA_eq] at V
      obtain ⟨t₁, t₂, rfl, rfl, T₁, T₂⟩ := Rel.laterA_wf V
      exact ⟨.delay T₁, .delay T₂⟩
  | delayE A _ =>
      intro ρ _ _ i W v₁ v₂ V
      rw [VRelE.delayE_eq] at V
      exact ⟨(Rel.laterE_wf V).1, (Rel.laterE_wf V).2⟩
  | arr A B _ _ =>
      intro ρ _ _ i W v₁ v₂ V
      rw [VRelE.arr_eq, Rel.arr] at V
      obtain ⟨t₁, t₂, rfl, rfl, T₁, T₂, -⟩ := V
      exact ⟨T₁, T₂⟩
  | sig B _ =>
      intro ρ _ _ i W v₁ v₂ V
      rw [VRelE.sig_eq] at V
      obtain ⟨l₁, l₂, s₁, s₂, rfl, rfl, hl₁, hl₂, ht₁, ht₂, -⟩ := V
      refine ⟨.loc ?_, .loc ?_⟩ <;> simp [Heap.type_lookup, hl₁, hl₂, ht₁, ht₂]
  | prod A B ihA ihB =>
      intro ρ hc hρ i W v₁ v₂ V
      cases hc with | prod hA hB =>
      rw [VRelE.prod_eq] at V
      obtain ⟨a₁, a₂, b₁, b₂, rfl, rfl, VA, VB⟩ := V
      exact ⟨.pair (ihA hA hρ VA).1 (ihB hB hρ VB).1, .pair (ihA hA hρ VA).2 (ihB hB hρ VB).2⟩
  | sum A B ihA ihB =>
      intro ρ hc hρ i W v₁ v₂ V
      cases hc with | sum hA hB =>
      have hcl : ∀ {C : Typ}, C.Wf ρ.length → (C.substAll ρ.types).Closed := fun hC =>
        Typ.substAll_Wf_closed (by simpa using hC) (fun C hC' => by
          obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hC'
          exact (hρ E hE).1)
      rw [VRelE.sum_eq] at V
      rcases V with ⟨a₁, a₂, rfl, rfl, VA⟩ | ⟨b₁, b₂, rfl, rfl, VB⟩
      · exact ⟨.in1 (hcl hB) (ihA hA hρ VA).1, .in1 (hcl hB) (ihA hA hρ VA).2⟩
      · exact ⟨.in2 (hcl hA) (ihB hB hρ VB).1, .in2 (hcl hA) (ihB hB hρ VB).2⟩

/-- Related values are well typed at every closed type. -/
lemma VRel.typed {A : Typ} : A.Closed → ∀ {i W} {v₁ v₂ : MVal}, VRel i A W v₁ v₂ →
    (⊢[W.Δ₁, W.ε₁.now.type] v₁.val ⦂ A) ∧ (⊢[W.Δ₂, W.ε₂.now.type] v₂.val ⦂ A) := by
  intro hA i W v₁ v₂ V
  have h := VRelE.typed (ρ := []) hA SemEnv.All.nil V
  simpa using h

/-- Related substitutions for a closed context are well typed. -/
lemma CRel.typedL {i Γ W γ₁ γ₂} : Γ.Closed → CRel i Γ W γ₁ γ₂ →
    ⊢C[W.Δ₁, W.ε₁.now.type] γ₁ ⦂ Γ := by
  intro hΓ C
  induction C with
  | nil => exact .nil
  | cons V _ ih =>
      exact .cons (V.typed (hΓ List.mem_cons_self)).1
        (ih fun h => hΓ (List.mem_cons_of_mem _ h))

lemma CRel.typedR {i Γ W γ₁ γ₂} : Γ.Closed → CRel i Γ W γ₁ γ₂ →
    ⊢C[W.Δ₂, W.ε₂.now.type] γ₂ ⦂ Γ := by
  intro hΓ C
  induction C with
  | nil => exact .nil
  | cons V _ ih =>
      exact .cons (V.typed (hΓ List.mem_cons_self)).2
        (ih fun h => hΓ (List.mem_cons_of_mem _ h))

----------------------------------------
-- Canonical forms at the later types --
----------------------------------------

/-- At index 0, well-typed values at `Ⓐ A` are related (validity of `delay` at `0`). -/
lemma VRel.delayA_zero_of {A W} {v₁ v₂ : MVal} :
    (⊢[W.Δ₁, W.ε₁.now.type] v₁.val ⦂ Ⓐ A) → (⊢[W.Δ₂, W.ε₂.now.type] v₂.val ⦂ Ⓐ A) →
    VRel 0 (Ⓐ A) W v₁ v₂ := by
  intro T₁ T₂
  obtain ⟨t₁, h₁⟩ := HasType.delayA_value' T₁ v₁.property
  obtain ⟨t₂, h₂⟩ := HasType.delayA_value' T₂ v₂.property
  rw [h₁] at T₁
  rw [h₂] at T₂
  cases T₁ with | delay T₁ =>
  cases T₂ with | delay T₂ =>
  exact VRel.delayA_zero_def.mpr ⟨t₁, t₂, Subtype.ext h₁, Subtype.ext h₂, T₁, T₂⟩

end Equality
