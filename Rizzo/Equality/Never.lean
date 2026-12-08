import Rizzo.Equality.Laws

/-!
The rules about `never` other than `appE_never`: `select_neverR`,
`watch_never` and `tail_never`. A signal whose stored tail is `never` is
never updated, so neither its `watch` nor its `tail` ticks.
-/

open Typ Term

namespace Equality

---------------------------------
-- `select` with `never`       --
---------------------------------

/-- `select t never` against `delay (λ x . in1 (in1 x)) ⧁ t`. -/
lemma VRel.select_neverR {A B : Typ} : A.Closed → B.Closed →
    ∀ {j W} {t₁ t₂ : MVal},
    VRel j (Ⓔ A) W t₁ t₂ →
    VRel j (Ⓔ ((A ⨁ B) ⨁ (A ⨂ B))) W (t₁.select MVal.never)
      ((MVal.delay (Term.lam (Term.in1 (Term.in1 (Term.var 0))))).appE t₂) := by
  intro hA hB
  intro j
  induction j using Nat.strong_induction_on with
  | _ n ih =>
      intro W t₁ t₂ V
      obtain ⟨T₁, T₂⟩ := V.delayE_wf
      refine VRel.delayE_def.mpr ⟨.select hA hB T₁ (.never hB),
        .appE (.delay (.lam hA (.in1 (.prod hA hB) (.in1 hB (.var rfl))))) T₂,
        fun j hj τ W' T => ?_⟩
      obtain ⟨ag, adv, pers⟩ := V.delayE_obl hj τ W' T
      refine ⟨by rw [MVal.tickedOn_select, MVal.tickedOn_never, Bool.or_false, MVal.tickedOn_appE, ag],
        fun e₁ e₂ hτ htk => ?_, ih j hj pers⟩
      subst hτ
      simp only [MVal.ticked_select, MVal.never, Term.ticked, Bool.or_false] at htk
      obtain ⟨w₁, w₂, W'', hle, A₁, A₂, Vw⟩ := adv e₁ e₂ rfl htk
      refine ⟨_, MVal.in1 (MVal.in1 w₂), W'', hle,
        .select1 htk (by simp) A₁,
        .appE A₂ (.app (.value IsMValue.lam) (.value w₂.property) ?_), ?_⟩
      · simpa [Term.sub, Term.subs] using
          (Eval.in1 (Eval.in1 (Eval.value (ε := W''.ε₂) w₂.property)))
      · exact VRel.in1 (VRel.in1 Vw)

/-- **`select t never = delay (λ x . in1 (in1 x)) ⧁ t`.** -/
theorem LogEq.select_neverR {Δ Γ i A B t} : A.Closed → B.Closed → Ctx.Closed Γ → Γ ⊢[Δ] t ⦂ Ⓔ A →
    LogEq Δ Γ i (Term.select t Term.never)
      (Term.appE (Term.delay (Term.lam (Term.in1 (Term.in1 (Term.var 0))))) t)
      (Ⓔ ((A ⨁ B) ⨁ (A ⨂ B))) := by
  intro hA hB hΓ Tt
  intro j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨t₁, t₂, W₁, R₁, R₂, X₁, Vt⟩ := run_refl Tt hΓ hW hΔ C
  simp only [Term.subs]
  exact TRel.intro (.select R₁ (.value IsMValue.never)) (.appE (.value IsMValue.delay) R₂) X₁
    (VRel.select_neverR hA hB Vt)

-------------------------------------------------
-- `watch` and `tail` of a signal never updated --
-------------------------------------------------

/-- An `Ⓔ`-value that ticks only when the signal `m` is updated, against
`never`, where `m` is never updated (static). -/
lemma VRel.never_sig {B : Typ} (hB : B.Closed) {m} {u : MVal} :
    (∀ {η : Heap} {s : Sig} {κ}, η.lookup m = some s → s.ticked = false →
      u.ticked η κ = false) →
    ∀ {j W} {s : Sig}, (⊢[W.Δ₁, W.ε₁.now.type] u.val ⦂ Ⓔ B) →
      W.ε₁.now.lookup m = some s → W.ε₁.now.Static (MVal.tail m) →
      VRel j (Ⓔ B) W u MVal.never := by
  intro tk
  intro j
  induction j using Nat.strong_induction_on with
  | _ n ih =>
      intro W s Tu h st
      refine VRel.delayE_def.mpr ⟨Tu, .never hB, fun j hj τ W' T => ?_⟩
      obtain ⟨ntk, ⟨b, lk⟩, st'⟩ := MTick.static T.tick₁ T.valid.1 h st
      have ht : u.tickedOn W'.ε₁.now τ.ev₁ = false := by
        cases he : τ.ev₁ with
        | none => rfl
        | some e =>
            rw [he, MVal.tail_tickedOn lk] at ntk
            exact tk lk ntk
      refine ⟨by rw [ht, MVal.tickedOn_never], fun e₁ e₂ hτ h' => ?_,
        ih j hj (T.typedL Tu) lk st'⟩
      subst hτ
      exact absurd (ht.symm.trans h') (by decide)

/-- `watch m`, for a signal `m` that is never updated, against `never`. -/
lemma VRel.watch_never {A : Typ} (hA : A.Closed) {j W m} {s : Sig} : W.ε₁.now.lookup m = some s →
    s.type = A ⨁ 𝟭 → W.ε₁.now.Static (MVal.tail m) → VRel j (Ⓔ A) W (MVal.watch m) MVal.never :=
  fun h ty st =>
    VRel.never_sig hA (fun h' tk => by simp [MVal.ticked, MVal.watch, Term.ticked, h', tk])
      (.watch (.loc (by simp [Heap.type_lookup, h, ty]))) h st

/-- `tail m`, for a signal `m` that is never updated, against `never`. -/
lemma VRel.tail_never {A : Typ} (hA : A.Closed) {j W m} {s : Sig} : W.ε₁.now.lookup m = some s →
    s.type = A → W.ε₁.now.Static (MVal.tail m) → VRel j (Ⓔ (.sig A)) W (MVal.tail m) MVal.never :=
  fun h ty st =>
    VRel.never_sig (.sig hA) (fun h' tk => by simp [MVal.ticked, MVal.tail, Term.ticked, h', tk])
      (.tail (.loc (by simp [Heap.type_lookup, h, ty]))) h st

/-- The left machine alone evaluates `s :: never`, allocating a signal with
stored tail `never`. -/
lemma run_sig_never {Δ Γ A s} (hA : A.Closed) (hΓ : Ctx.Closed Γ) (Ts : Γ ⊢[Δ] s ⦂ A) {j W γ₁ γ₂} :
    W.Wf j → W.Over Δ → CRel j Γ W γ₁ γ₂ →
    ∃ (u₁ : MVal) (E : Env) (l : Loc),
      (Term.sig A (s.subs γ₁ 0) Term.never, W.ε₁) ⇓ (MVal.loc l, E) ∧
      E.now.lookup l = some ⟨A, u₁, false, MVal.never⟩ ∧ World.Ext j W (W.onlyL E) := by
  intro hW hΔ C
  obtain ⟨u₁, _, W₁, Rs, -, -, -⟩ := run_refl Ts hΓ hW hΔ C
  have T := C.subsL hΓ hΔ (.sig Ts (.never (.sig hA)))
  simp only [Term.subs] at T
  have R : (Term.sig A (s.subs γ₁ 0) Term.never, W.ε₁) ⇓ (MVal.loc W₁.σ₁.alloc,
      W₁.σ₁.insert W₁.σ₁.alloc ⟨A, u₁, false, MVal.never⟩ W₁.σ₁.alloc_fresh ⧸ W₁.Δ₁) :=
    .sig Rs (.value IsMValue.never)
  exact ⟨u₁, _, _, R, Store.lookup_insert _ _ _ W₁.σ₁.alloc_fresh, World.Ext.onlyL hW T R⟩

/-- **`watch (s :: never) = never`.** -/
theorem LogEq.watch_never {Δ Γ i A s} : A.Closed → Ctx.Closed Γ → Γ ⊢[Δ] s ⦂ A ⨁ 𝟭 →
    LogEq Δ Γ i (Term.watch (Term.sig (A ⨁ 𝟭) s Term.never)) Term.never (Ⓔ A) := by
  intro hA hΓ Ts
  intro j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨u₁, E, l, R, lk, X⟩ := run_sig_never (.sum hA .unit) hΓ Ts hW hΔ C
  simp only [Term.subs]
  exact TRel.intro (W' := W.onlyL E) (.watch R) (.value IsMValue.never) X
    (VRel.watch_never hA lk rfl ⟨_, _, .refl _, lk, rfl⟩)

/-- **`tail (s :: never) = never`.** -/
theorem LogEq.tail_never {Δ Γ i A s} : A.Closed → Ctx.Closed Γ → Γ ⊢[Δ] s ⦂ A →
    LogEq Δ Γ i (Term.tail (Term.sig A s Term.never)) Term.never (Ⓔ (.sig A)) := by
  intro hA hΓ Ts
  intro j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨u₁, E, l, R, lk, X⟩ := run_sig_never hA hΓ Ts hW hΔ C
  simp only [Term.subs]
  exact TRel.intro (W' := W.onlyL E) (.tail R) (.value IsMValue.never) X
    (VRel.tail_never hA lk rfl ⟨_, _, .refl _, lk, rfl⟩)

end Equality
