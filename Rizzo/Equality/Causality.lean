import Rizzo.Equality.Relation

/-!
Causality of the relation: at an index it depends on the semantic environment only up
to that index. Hence the relation at `μ F` is a least fixed point over index-families.
-/

open Typ

namespace Equality

------------------------------------------------
-- The environment up to an index: causality  --
------------------------------------------------

/-- The first `n` entries have the same types, and the same relations up to index `i`. -/
def SemEnv.EqUpTo (n i : Nat) (ρ ρ' : SemEnv) : Prop :=
  ∀ k, k < n → Option.Rel (fun E E' : SemTy => E.type = E'.type ∧ ∀ j, j ≤ i → E.rel j = E'.rel j)
    ρ[k]? ρ'[k]?

private lemma optionRel_imp {α β : Type} {r s : α → β → Prop} (h : ∀ a b, r a b → s a b) :
    ∀ {o : Option α} {o' : Option β}, Option.Rel r o o' → Option.Rel s o o'
  | _, _, .none => .none
  | _, _, .some hab => .some (h _ _ hab)

private lemma optionRel_swap {α β : Type} {r : α → β → Prop} {s : β → α → Prop}
    (h : ∀ a b, r a b → s b a) :
    ∀ {o : Option α} {o' : Option β}, Option.Rel r o o' → Option.Rel s o' o
  | _, _, .none => .none
  | _, _, .some hab => .some (h _ _ hab)

private lemma optionRel_map {α β γ : Type} {r : α → β → Prop} {f : α → γ} {g : β → γ}
    (h : ∀ a b, r a b → f a = g b) :
    ∀ {o : Option α} {o' : Option β}, Option.Rel r o o' → o.map f = o'.map g
  | _, _, .none => rfl
  | _, _, .some hab => by simp [h _ _ hab]

private lemma optionRel_none {α β : Type} {r : α → β → Prop} :
    ∀ {o : Option α}, Option.Rel r o (none : Option β) → o = none
  | _, .none => rfl

private lemma optionRel_exists {α β : Type} {r : α → β → Prop} {P : α → Prop} {Q : β → Prop}
    (h : ∀ a b, r a b → (P a ↔ Q b)) :
    ∀ {o : Option α} {o' : Option β}, Option.Rel r o o' →
      ((∃ a, o = some a ∧ P a) ↔ (∃ b, o' = some b ∧ Q b))
  | _, _, .none => by simp
  | _, _, .some hab => by simp [h _ _ hab]

lemma SemEnv.EqUpTo.refl {n i} {ρ : SemEnv} : SemEnv.EqUpTo n i ρ ρ := by
  intro k _
  cases ρ[k]? with
  | none => exact .none
  | some E => exact .some ⟨rfl, fun _ _ => rfl⟩

lemma SemEnv.EqUpTo.zero {i} {ρ ρ' : SemEnv} : SemEnv.EqUpTo 0 i ρ ρ' :=
  fun k hk => absurd hk (Nat.not_lt_zero k)

lemma SemEnv.EqUpTo.down {n i j} {ρ ρ' : SemEnv} : SemEnv.EqUpTo n i ρ ρ' → j ≤ i →
    SemEnv.EqUpTo n j ρ ρ' :=
  fun h hj =>
    fun k hk => optionRel_imp (fun _ _ hr => ⟨hr.1, fun l hl => hr.2 l (hl.trans hj)⟩) (h k hk)

lemma SemEnv.EqUpTo.symm {n i} {ρ ρ' : SemEnv} : SemEnv.EqUpTo n i ρ ρ' → SemEnv.EqUpTo n i ρ' ρ :=
  fun h =>
    fun k hk => optionRel_swap (fun _ _ hr => ⟨hr.1.symm, fun j hj => (hr.2 j hj).symm⟩) (h k hk)

lemma SemEnv.EqUpTo.of_eq {n i} {ρ ρ' : SemEnv} : (∀ k, k < n → ρ[k]? = ρ'[k]?) →
    SemEnv.EqUpTo n i ρ ρ' := by
  intro h
  intro k hk
  rw [← h k hk]
  exact SemEnv.EqUpTo.refl k hk

lemma SemEnv.EqUpTo.cons {n i} {E E' : SemTy} {ρ ρ' : SemEnv} : E.type = E'.type →
    (∀ j, j ≤ i → E.rel j = E'.rel j) → SemEnv.EqUpTo n i ρ ρ' →
    SemEnv.EqUpTo (n + 1) i (E :: ρ) (E' :: ρ') := by
  intro ht hr h
  intro k hk
  cases k with
  | zero => exact .some ⟨ht, hr⟩
  | succ k => simpa using h k (by omega)

lemma SemEnv.EqUpTo.types {n i} {ρ ρ' : SemEnv} : SemEnv.EqUpTo n i ρ ρ' →
    ∀ k, k < n → (SemEnv.types ρ)[k]? = (SemEnv.types ρ')[k]? := by
  intro h
  intro k hk
  rw [SemEnv.types_getElem?, SemEnv.types_getElem?]
  exact optionRel_map (fun _ _ hr => hr.1) (h k hk)

lemma SemEnv.EqUpTo.substAll {n i} {ρ ρ' : SemEnv} (h : SemEnv.EqUpTo n i ρ ρ') {C : Typ} : C.Wf n →
    C.substAll ρ.types = C.substAll ρ'.types :=
  fun hC => Typ.substAll_eq hC h.types

lemma SemEnv.EqUpTo.wf_length {n i} {ρ ρ' : SemEnv} (h : SemEnv.EqUpTo n i ρ ρ') {C : Typ} :
    C.Wf n → C.Wf ρ.length → C.Wf ρ'.length := by
  intro hC
  intro hw
  rcases Nat.lt_or_ge ρ'.length n with hlt | hge
  · have h₁ := h ρ'.length hlt
    rw [List.getElem?_eq_none_iff.mpr (le_refl _)] at h₁
    exact hw.mono (List.getElem?_eq_none_iff.mp (optionRel_none h₁))
  · exact hC.mono hge


lemma VRelE.levelStep_congr {G : Frame} {i} {L : Nat → Level} :
    (∀ j {A : Typ} {n : Nat} {ρ ρ' : SemEnv}, A.Wf n → SemEnv.EqUpTo n i ρ ρ' →
      L j A ρ = L j A ρ') →
    ∀ {A : Typ} {n : Nat} {ρ ρ' : SemEnv}, A.Wf n → SemEnv.EqUpTo n i ρ ρ' →
      VRelE.levelStepF G i L A ρ = VRelE.levelStepF G i L A ρ' := by
  intro hL
  intro A
  induction A with
  | unit => intros; rfl
  | prod A B ihA ihB =>
      intro n ρ ρ' W h; cases W with | prod WA WB =>
      simp only [VRelE.levelStepF]; rw [ihA WA h, ihB WB h]
  | sum A B ihA ihB =>
      intro n ρ ρ' W h; cases W with | sum WA WB =>
      simp only [VRelE.levelStepF]; rw [ihA WA h, ihB WB h]
  | arr A B ihA ihB =>
      intro n ρ ρ' W h
      have ht := h.substAll W
      cases W with | arr WA WB =>
      have hA : (fun j => L j A ρ) = (fun j => L j A ρ') :=
        funext fun j => hL j WA SemEnv.EqUpTo.zero
      have hB : (fun j => L j B ρ) = (fun j => L j B ρ') := funext fun j => hL j WB h
      show Rel.arr G _ (Rel.upto i (fun j => L j A ρ) (VRelE.levelStepF G i L A ρ))
          (Rel.upto i (fun j => L j B ρ) (VRelE.levelStepF G i L B ρ)) i =
        Rel.arr G _ (Rel.upto i (fun j => L j A ρ') (VRelE.levelStepF G i L A ρ'))
          (Rel.upto i (fun j => L j B ρ') (VRelE.levelStepF G i L B ρ')) i
      rw [ht, hA, hB, ihA WA SemEnv.EqUpTo.zero, ihB WB h]
  | chan A _ =>
      intro n ρ ρ' W h; cases W with | chan WA =>
      simp only [VRelE.levelStepF]; rw [SemEnv.EqUpTo.substAll (i := i) SemEnv.EqUpTo.zero WA]
  | sig B ihB =>
      intro n ρ ρ' W h
      have ht := h.substAll W
      cases W with | sig WB =>
      have hB : (fun j => L j B ρ) = (fun j => L j B ρ') := funext fun j => hL j WB h
      simp only [VRelE.levelStepF, Typ.substAll] at ht ⊢
      rw [Typ.sig.inj ht, hB, ihB WB h]
  | delayA A _ =>
      intro n ρ ρ' W h; cases W with | delayA WA =>
      have hA : (fun j => L j A ρ) = (fun j => L j A ρ') :=
        funext fun j => hL j WA SemEnv.EqUpTo.zero
      simp only [VRelE.levelStepF]
      rw [SemEnv.EqUpTo.substAll (i := i) SemEnv.EqUpTo.zero WA, hA]
  | delayE A _ =>
      intro n ρ ρ' W h; cases W with | delayE WA =>
      have hA : (fun j => L j A ρ) = (fun j => L j A ρ') :=
        funext fun j => hL j WA SemEnv.EqUpTo.zero
      simp only [VRelE.levelStepF]
      rw [SemEnv.EqUpTo.substAll (i := i) SemEnv.EqUpTo.zero WA, hA]
  | var k =>
      intro n ρ ρ' W h; cases W with | var hk =>
      funext W v₁ v₂
      simp only [VRelE.levelStepF]
      exact propext (optionRel_exists (fun _ _ hr => by rw [hr.2 i le_rfl]) (h k hk))
  | mu F ihF =>
      intro n ρ ρ' W h
      have ht := h.substAll W
      have hwf : (μ F).Wf ρ.length ↔ (μ F).Wf ρ'.length :=
        ⟨h.wf_length W, h.symm.wf_length W⟩
      have hfun : (fun j => L j (μ F) ρ) = (fun j => L j (μ F) ρ') := funext fun j => hL j W h
      cases W with | mu WF =>
      have hbody : F.muBody ρ.types = F.muBody ρ'.types := by
        simp only [Typ.substAll] at ht; exact Typ.mu.inj ht
      have hrel : ∀ Z : IRel,
          VRelE.levelStepF G i L F
            (⟨(μ F).substAll ρ.types, Rel.upto i (fun j => L j (μ F) ρ) Z⟩ :: ρ) =
          VRelE.levelStepF G i L F
            (⟨(μ F).substAll ρ'.types, Rel.upto i (fun j => L j (μ F) ρ') Z⟩ :: ρ') := by
        intro Z
        rw [ht, hfun]
        exact ihF WF (SemEnv.EqUpTo.cons rfl (fun _ _ => rfl) h)
      funext W v₁ v₂
      simp only [VRelE.levelStepF]
      rw [propext hwf, hbody]
      simp only [hrel]

/-- **Causality.** The relation at index `i` depends on the environment only up to `i`,
and only on the type's free variables. -/
theorem VRelE.level_congr : ∀ (i : Nat) {A : Typ} {n : Nat} {ρ ρ' : SemEnv}, A.Wf n →
    SemEnv.EqUpTo n i ρ ρ' → VRelE.level i A ρ = VRelE.level i A ρ' := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro A n ρ ρ' hA h
    rw [VRelE.level_eq]
    refine VRelE.levelStep_congr (fun j A n ρ ρ' hA h => ?_) hA h
    by_cases hj : j < i
    · simp only [VRelE.lower, ite_eq_left hj]; exact ih j hj hA (h.down (by omega))
    · simp only [VRelE.lower, ite_eq_right hj]

lemma VRelE.congr {A : Typ} {n} {ρ ρ' : SemEnv} : A.Wf n → (∀ k, k < n → ρ[k]? = ρ'[k]?) →
    VRelE A ρ = VRelE A ρ' := by
  intro hA h
  funext i
  exact VRelE.level_congr i hA (SemEnv.EqUpTo.of_eq h)

lemma VRelE.closed {A : Typ} (hA : A.Closed) {ρ : SemEnv} : VRelE A ρ = VRelE A [] :=
  VRelE.congr hA (fun k hk => absurd hk (Nat.not_lt_zero k))

lemma VRelE.cons_congr {F : Typ} {ρ : SemEnv} {T} {X Y : Rel} {i} : F.Wf (ρ.length + 1) →
    (∀ j, j ≤ i → X j = Y j) → VRelE F (⟨T, X⟩ :: ρ) i = VRelE F (⟨T, Y⟩ :: ρ) i :=
  fun hF h => VRelE.level_congr i hF (SemEnv.EqUpTo.cons rfl h SemEnv.EqUpTo.refl)

---------------
-- μ-types   --
---------------

/-- One `cons` layer over `F`, its bound variable interpreted by `X`: the relation at
`μ F` is its least fixed point. -/
def muΦ (F : Typ) (ρ : SemEnv) (X : Rel) : Rel :=
  Rel.muOper (F.muBody ρ.types) (VRelE F (⟨(μ F).substAll ρ.types, X⟩ :: ρ))

/-- **The relation at a μ-type** is the least fixed point of `muΦ`, when that is
monotone. -/
lemma VRelE.mu_eq_of_mono {F} {ρ : SemEnv} : Rel.MonoOp (muΦ F ρ) →
    VRelE (μ F) ρ = fun i W v₁ v₂ => (μ F).Wf ρ.length ∧ Rel.lfp (muΦ F ρ) i W v₁ v₂ := by
  intro hΦ
  funext i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  funext W v₁ v₂
  apply propext
  rw [VRelE.eq_levelStep]
  simp only [VRelE.levelStepF]
  refine and_congr_right fun hw => ?_
  have hF : F.Wf (ρ.length + 1) := hw.mu_body
  let M := Rel.lfp (muΦ F ρ)
  -- the μ's variable is interpreted by the fixed point below `i`
  have hlow : ∀ Z : IRel, Rel.upto i (fun j => VRelE.lower i j (μ F) ρ) Z = Rel.upto i M Z := by
    intro Z; funext j
    rcases Nat.lt_or_ge j i with h | h
    · rw [Rel.upto_lt h, Rel.upto_lt h, VRelE.lower_lt h, ih j h]
      funext W' u₁ u₂; exact propext (and_iff_right hw)
    · rw [Rel.upto_ge h, Rel.upto_ge h]
  have hstep : ∀ (E : SemTy),
      VRelE.levelStepF (VRelE.frame i) i (VRelE.lower i) F (E :: ρ) = VRelE F (E :: ρ) i :=
    fun _ => VRelE.eq_levelStep.symm
  simp only [hlow, hstep]
  constructor
  · -- the fixed point at `i` is a prefixed point of level `i`'s operator
    intro hv
    refine hv (M i) fun W' u₁ u₂ hu => ?_
    obtain ⟨a₁, a₂, rfl, rfl, Ha⟩ := hu
    rw [VRelE.cons_congr hF (Y := M) (fun j hj => by
      rcases Nat.lt_or_ge j i with h | h
      · rw [Rel.upto_lt h]
      · obtain rfl : j = i := by omega
        rw [Rel.upto_ge le_rfl])] at Ha
    exact Rel.lfp_fold hΦ ⟨a₁, a₂, rfl, rfl, Ha⟩
  · -- a prefixed point of level `i`'s operator extends to one of `muΦ`
    intro hv Z hZ
    let Y : Rel := fun j => if j < i then M j else if j = i then Z else fun _ _ _ => True
    have hYlt : ∀ j, j < i → Y j = M j := fun j h => ite_eq_left h
    have hYi : Y i = Z := by show (if i < i then M i else if i = i then Z else _) = Z; simp
    have hYgt : ∀ j, i < j → Y j = fun _ _ _ => True := fun j h => by
      show (if j < i then M j else if j = i then Z else _) = _
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have hY : Rel.Le (muΦ F ρ Y) Y := by
      intro j W' u₁ u₂ hu
      obtain ⟨a₁, a₂, rfl, rfl, Ha⟩ := hu
      rcases Nat.lt_trichotomy j i with h | rfl | h
      · rw [VRelE.cons_congr hF (Y := M) (fun k hk => hYlt k (by omega))] at Ha
        rw [hYlt j h]
        exact Rel.lfp_fold hΦ ⟨a₁, a₂, rfl, rfl, Ha⟩
      · rw [VRelE.cons_congr hF (Y := Rel.upto j M Z) (fun k hk => by
          rcases Nat.lt_or_ge k j with h' | h'
          · rw [hYlt k h', Rel.upto_lt h']
          · obtain rfl : k = j := by omega
            rw [hYi, Rel.upto_ge le_rfl])] at Ha
        rw [hYi]
        exact hZ W' _ _ ⟨a₁, a₂, rfl, rfl, Ha⟩
      · rw [hYgt j h]; trivial
    have := Rel.lfp_le hY hv
    rwa [hYi] at this

end Equality
