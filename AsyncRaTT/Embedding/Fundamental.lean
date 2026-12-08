import AsyncRaTT.Embedding.Compat
import AsyncRaTT.Embedding.Delay

/-!
The fundamental property of the logical relation: every well-typed Async
RaTT term is related to its translation. Besides `CRel`, the induction carries
the translation invariant `Inv`, which supplies closedness of bodies.
-/

namespace ToRizzo

theorem fundamental {Δ} : ∀ {Γ : AsyncRaTT.Ctx} {t A}, AsyncRaTT.HasType Δ Γ t A →
    ∀ {e : TrEnv} {Γr : Ctx} {S : Nat → Prop} {m : Nat} {W : World}
      {γA : List AsyncRaTT.Term} {γR : List Term},
      Inv Δ Γ e Γr S → (∀ z ∈ advAVars t, S z) → CRel Δ Γ e S m W γA γR →
      γA.length = Γ.length → γR.length = Γr.length →
      TRel Δ m A W (t.subst γA 0) ((tr e t).subs γR 0) := by
  intro Γ t A T e Γr S m W γA γR I hS C hlA hlR
  induction T using AsyncRaTT.HasType.rec
    (motive_2 := fun Γ θ T' _ =>
      ∀ {e : TrEnv} {Γr : Ctx} {S : Nat → Prop} {m : Nat} {W : World}
        {γA : List AsyncRaTT.Term} {γR : List Term},
        Inv Δ Γ e Γr S → (∀ z ∈ advAVarsClock θ, S z) → CRel Δ Γ e S m W γA γR →
        γA.length = Γ.length → γR.length = Γr.length →
        ∃ (c : MVal) (εc : Env),
          ((trClock e θ).subs γR 0, W.ε) ⇓ (c, εc) ∧
          ClockRel Δ (θ.subst γA 0) T' m ⟨W.σ, εc⟩ c)
    generalizing e Γr S m W γA γR with
  | var L h => exact compat_var C L h
  | unit => exact compat_unit
  | zero => exact compat_zero
  | suc Tt ih => exact compat_suc (ih I hS C hlA hlR)
  | recNat Ts Tt Tu ihs iht ihu =>
    simp only [advAVars, List.forall_mem_append] at hS
    refine compat_recNat C.closedA C.closedR ?_
      (fun W' hW => ihs I hS.1.1 (C.mono hW) hlA hlR)
      (fun W' hW => ihu I hS.2 (C.mono hW) hlA hlR) ?_
    · exact tr_subs_closedAt Tt I.lift.lift (liftS_of (liftS_of hS.1.2)) C.closedR
        (by simp only [List.length_cons]; omega)
    · intro W' a₁ a₂ r₁ r₂ hW V₁ V₂
      exact iht I.lift.lift (liftS_of (liftS_of hS.1.2)) (((C.mono hW).lift V₁).lift V₂)
        (by simp [hlA, AsyncRaTT.Ctx.length]) (by simp [hlR])
  | lam Tt ih =>
    refine compat_lam C.closedA C.closedR
      (Tt.subst_closedAt C.closedA (by simp only [AsyncRaTT.Ctx.length]; omega))
      (tr_subs_closedAt Tt I.lift (liftS_of hS) C.closedR (by simp only [List.length_cons]; omega)) ?_
    intro m' W' a' r' hm hW V
    exact ih I.lift (liftS_of hS) (((C.mono hW).down_le hm).lift V)
      (by simp [hlA, AsyncRaTT.Ctx.length]) (by simp [hlR])
  | app Ts Tt ih₁ ih₂ =>
    simp only [advAVars, List.forall_mem_append] at hS
    exact compat_app (ih₁ I hS.1 C hlA hlR) (fun W' hW => ih₂ I hS.2 (C.mono hW) hlA hlR)
  | pair Ts Tt ih₁ ih₂ =>
    simp only [advAVars, List.forall_mem_append] at hS
    exact compat_pair (ih₁ I hS.1 C hlA hlR) (fun W' hW => ih₂ I hS.2 (C.mono hW) hlA hlR)
  | pr1 Tt ih => exact compat_pr1 (ih I hS C hlA hlR)
  | pr2 Tt ih => exact compat_pr2 (ih I hS C hlA hlR)
  | in1 Tt ih => exact compat_in1 (ih I hS C hlA hlR)
  | in2 Tt ih => exact compat_in2 (ih I hS C hlA hlR)
  | case Tt T₁ T₂ ih ih₁ ih₂ =>
    simp only [advAVars, List.forall_mem_append] at hS
    refine compat_case C.closedA C.closedR (ih I hS.1.1 C hlA hlR) ?_ ?_
    · intro W' a' r' hW V
      exact ih₁ I.lift (liftS_of hS.1.2) ((C.mono hW).lift V)
        (by simp [hlA, AsyncRaTT.Ctx.length]) (by simp [hlR])
    · intro W' a' r' hW V
      exact ih₂ I.lift (liftS_of hS.2) ((C.mono hW).lift V)
        (by simp [hlA, AsyncRaTT.Ctx.length]) (by simp [hlR])
  | letin Ts Tt ih₁ ih₂ =>
    simp only [advAVars, List.forall_mem_append] at hS
    refine compat_letin C.closedA C.closedR (ih₁ I hS.1 C hlA hlR) ?_
    intro W' a' r' hW V
    exact ih₂ I.lift (liftS_of hS.2) ((C.mono hW).lift V)
      (by simp [hlA, AsyncRaTT.Ctx.length]) (by simp [hlR])
  | never => exact compat_never
  | wait L => exact compat_wait L
  | adv Lt V Tv he =>
    refine compat_adv C Lt V Tv he ?_ (by rw [hlA, Lt.length]; omega)
    have h := Tv.closedAt
    rw [hlA, Lt.length]
    simpa using h
  | select Lt V₁ V₂ T₁ T₂ he₁ he₂ =>
    refine compat_select C Lt V₁ V₂ T₁ T₂ he₁ he₂ ?_ ?_ (by rw [hlA, Lt.length]; omega)
    · have h := T₁.closedAt; rw [hlA, Lt.length]; simpa using h
    · have h := T₂.closedAt; rw [hlA, Lt.length]; simpa using h
  | advA L => exact compat_advA C (hS _ (by simp [advAVars])) L
  | fix Tt ih =>
    refine compat_fix C.closedA C.closedR
      (Tt.subst_closedAt C.closedA (by simp only [AsyncRaTT.Ctx.length]; omega))
      (tr_subs_closedAt Tt I.lock.lift (liftS_of fun _ _ => trivial) C.closedR
        (by simp only [List.length_cons]; omega)) ?_
    intro m' W' a' r' hm V
    exact ih I.lock.lift (liftS_of fun _ _ => trivial) (((C.lock W').down_le hm).lift V)
      (by simp [hlA, AsyncRaTT.Ctx.length]) (by simp [hlR])
  | box Tt ih =>
    refine compat_box C.closedR
      (Tt.subst_closedAt C.closedA (by simp only [AsyncRaTT.Ctx.length]; omega))
      (tr_subs_closedAt Tt (I.lock.weaken (B := 𝟭)) (fun _ _ => trivial) C.closedR
        (by simp only [List.length_cons]; omega)) ?_
    intro m' W' hm
    exact ih (I.lock.weaken (B := 𝟭)) (fun _ _ => trivial) (((C.lock W').weaken).down_le hm)
      (by simp [hlA, AsyncRaTT.Ctx.length]) (by simp [hlR])
  | unbox Tt ih => exact compat_unbox (ih I hS C hlA hlR)
  | into Tt ih => exact compat_into (ih I hS C hlA hlR)
  | out Tt ih => exact compat_out (ih I hS C hlA hlR)
  | @delay Γ₀ θ₀ T' K A₀ CT Tt ihθ ihK =>
    obtain ⟨c, εc, Rc, CR⟩ := ihθ I hS C hlA hlR
    have hB : ∀ z, ∃ B, z ∈ advAVars K → ∃ a, Γ₀.lookup z = some (.always B, a) := fun z =>
      if hz : z ∈ advAVars K then by simpa [hz] using advAVars_typed Tt hz
      else ⟨.unit, (absurd · hz)⟩
    choose B hB using hB
    refine compat_delay C CT (fun z hz => let ⟨a, L⟩ := hB z hz; ⟨B z, a, L⟩) ?_
      ⟨c, εc, Rc, CR⟩ ?_
    · have h := tr_closedAt Tt (I.enter CT hB) (fun _ h => h)
      simp only [List.length_cons, List.length_append, List.length_reverse,
        List.length_map] at h
      rw [hlR]
      exact h.mono (by omega)
    · intro m' W' γR' hlen Cbody
      exact ihK (I.enter CT hB) (fun _ h => h) Cbody hlA (by simp [hlen, hlR]; omega)
  | cl V Tv ih =>
    rename_i I hS C hlA hlR
    exact compat_clock_cl V C.valueA (ih I hS C hlA hlR)
  | union _ _ ih₁ ih₂ =>
    rename_i I hS C hlA hlR
    simp only [advAVarsClock, List.forall_mem_append] at hS
    exact compat_clock_union (ih₁ I hS.1 C hlA hlR)
      (fun W' hW => ih₂ I hS.2 (C.mono hW) hlA hlR)

/-- The context relation for the empty context. -/
lemma CRel.nil {Δ m W S} : CRel Δ .nil ⟨id, id, 0⟩ S m W [] [] := by
  refine ⟨by simp, by simp, by simp, ?_, ?_, ?_⟩
  · intro x A acc L _; simp at L
  · intro Γ₀ θ k A L; cases L
  · intro z A _ L; simp at L

/-- The fundamental property for closed terms. -/
theorem fundamental_closed {Δ t A m W} : AsyncRaTT.HasType Δ .nil t A →
    TRel Δ m A W t (translate t) := by
  intro T
  have h := fundamental T Inv.nil (fun _ _ => trivial) (CRel.nil (m := m) (W := W)) rfl rfl
  rwa [AsyncRaTT.Term.subst_nil, show (tr ⟨id, id, 0⟩ t).subs [] 0 = translate t from
    Subs.empty] at h

end ToRizzo
