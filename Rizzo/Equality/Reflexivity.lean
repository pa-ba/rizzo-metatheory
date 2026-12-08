import Rizzo.Equality.Mu
import Rizzo.Equality.Join

/-!
The binary fundamental property of full Rizzo (`reflexivity`): every
well-typed term, in a closed context, is related to itself. An induction
on the typing derivation inside an induction on the index; the latter is
for `wait`, whose event values must be related one index down.
-/

open Typ Term

namespace Equality

/-- **The fundamental property for a family `R` of relations on substitutions**
that hold later, given reflexivity below the index: under a binder of type
`A` the family index moves to `ext A`; variables are related as `hvar` says. -/
theorem fund_of {Δ i} {ι : Type} {ctx : ι → Ctx} {ext : Typ → ι → ι}
    (hext : ∀ A k, ctx (ext A k) = A :: ctx k)
    {R : ι → Nat → World → List Term → List Term → Prop} :
    (∀ {k}, Ctx.Closed (ctx k) → LaterRel (ctx k) (R k)) →
    (∀ {A k j W γ₁ γ₂} {u₁ u₂ : MVal}, R k j W γ₁ γ₂ → VRel j A W u₁ u₂ →
      R (ext A k) j W (u₁.val :: γ₁) (u₂.val :: γ₂)) →
    (∀ {k x B}, Ctx.Closed (ctx k) → (ctx k)[x]? = some B →
      LogEqR Δ (R k) i (.var x) (.var x) B) → ReflBelow i →
    ∀ {k t B}, (ctx k ⊢[Δ] t ⦂ B) → Ctx.Closed (ctx k) → LogEqR Δ (R k) i t t B := by
  intro hR hcons hvar hrefl
  intro k t B T
  generalize hΓ : ctx k = Γ at T
  induction T generalizing k with
  | unit => intros; exact LogEqR.unit
  | var h => intro hc; subst hΓ; exact hvar hc h
  | loc h => intros; simp at h
  | chan h => intros; exact LogEqR.chan h
  | newchan hA => intros; exact LogEqR.newchan hA
  | never hA => intros; exact LogEqR.never hA
  | cons hA Tt ih => intro hc; exact LogEqR.cons hA (ih hΓ hc)
  | lam hA Tb ih =>
      intro hc; subst hΓ
      exact LogEqR.lam (hR hc) hA (fun C V => hcons C V) (.refl Tb)
        (ih (hext _ k) (hc.cons hA))
  | fix hA Tb ih =>
      intro hc; subst hΓ
      exact LogEqR.fix (hR hc) hA (fun C V => hcons C V) (.refl Tb)
        (ih (hext _ k) (hc.cons (.delayA hA)))
  | delay Tt ih =>
      intro hc; subst hΓ
      exact (LogEqR.delay (hR hc) (.refl Tt) (ih rfl hc)).down (Nat.le_succ i)
  | app Ts Tt ihs iht =>
      intro hc; subst hΓ
      exact LogEqR.app (hR hc).toSubstRel (ihs rfl hc) (iht rfl hc)
  | sig Ts Tt ihs iht =>
      intro hc; subst hΓ
      exact LogEqR.sig (hR hc).toSubstRel (.refl Ts) (.refl Tt) (ihs rfl hc) (iht rfl hc)
  | appA Ts Tt ihs iht =>
      intro hc; subst hΓ
      exact LogEqR.appA (hR hc).toSubstRel (ihs rfl hc) (iht rfl hc)
  | appE Ts Tt ihs iht =>
      intro hc; subst hΓ
      exact LogEqR.appE (hR hc).toSubstRel (ihs rfl hc) (iht rfl hc)
  | pair Ts Tt ihs iht =>
      intro hc; subst hΓ
      exact LogEqR.pair (hR hc).toSubstRel (ihs rfl hc) (iht rfl hc)
  | select hA hB Ts Tt ihs iht =>
      intro hc; subst hΓ
      exact LogEqR.select (hR hc).toSubstRel hA hB (ihs rfl hc) (iht rfl hc)
  | in1 _ Tt ih => intro hc; exact LogEqR.in1 (ih hΓ hc)
  | in2 _ Tt ih => intro hc; exact LogEqR.in2 (ih hΓ hc)
  | pr1 Tt ih => intro hc; exact LogEqR.pr1 (ih hΓ hc)
  | pr2 Tt ih => intro hc; exact LogEqR.pr2 (ih hΓ hc)
  | head Tt ih => intro hc; exact LogEqR.head (ih hΓ hc)
  | tail Tt ih => intro hc; exact LogEqR.tail (ih hΓ hc)
  | watch Tt ih => intro hc; exact LogEqR.watch (ih hΓ hc)
  | wait Tt ih => intro hc; exact LogEqR.wait (ih hΓ hc) hrefl
  | case hA₁ hA₂ Tt _ _ iht ih₁ ih₂ =>
      intro hc; subst hΓ
      exact LogEqR.case (hR hc).toSubstRel (fun C V => hcons C V) (fun C V => hcons C V)
        (iht rfl hc) (ih₁ (hext _ k) (hc.cons hA₁))
        (ih₂ (hext _ k) (hc.cons hA₂))
  | recur hA hB Ts Tt ihs iht =>
      intro hc; subst hΓ
      have hX := Typ.Wf.sub (hA.mu_body.mono (by omega)) (Typ.Wf.prod hA hB)
      exact LogEqR.recurL (hR hc) hA hB (fun C V => hcons C V) (.refl Ts)
        (ihs (hext _ k) (hc.cons hX)) (iht rfl hc)

/-- **The binary fundamental property.** -/
theorem reflexivity : ∀ i {Δ Γ t A}, (Γ ⊢[Δ] t ⦂ A) → Ctx.Closed Γ → LogEq Δ Γ i t t A := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
      exact fund_of (ctx := id) (ext := List.cons) (fun _ _ => rfl)
        (R := fun Γ j W => CRel j Γ W) CRel.laterRel (fun C V => .cons V C)
        (fun _ h => LogEq.var h) (fun k hk _ _ _ _ T hΓ => ih k hk T hΓ)

lemma reflBelow (i : Nat) : ReflBelow i := fun k _ _ _ _ _ T hΓ => reflexivity k T hΓ

-------------------------------------
-- Reflexivity, run once           --
-------------------------------------

/-- Reflexivity, run once: both sides evaluate to related values. -/
lemma run_refl {Δ Γ u A} (T : Γ ⊢[Δ] u ⦂ A) (hΓ : Ctx.Closed Γ) {j W γ₁ γ₂} : W.Wf j → W.Over Δ →
    CRel j Γ W γ₁ γ₂ →
    ∃ (u₁ u₂ : MVal) (W₁ : World),
      (u.subs γ₁ 0, W.ε₁) ⇓ (u₁, W₁.ε₁) ∧ (u.subs γ₂ 0, W.ε₂) ⇓ (u₂, W₁.ε₂) ∧
      World.Ext j W W₁ ∧ VRel j A W₁ u₁ u₂ :=
  fun hW hΔ C => (reflexivity j T hΓ).run le_rfl hW hΔ C

private lemma Term.subs_var_mem {Δ Γ x A} {γ : List Term} : Γ ⊢[Δ] Term.var x ⦂ A →
    γ.length = Γ.length → (Term.var x).subs γ 0 ∈ γ := by
  intro T hl
  cases T with | var L =>
  have hx : x < γ.length := by
    rw [hl]; exact (List.getElem?_eq_some_iff.mp L).1
  have he : (Term.var x).subs γ 0 = γ[x] := by
    simp only [Term.subs, Nat.sub_zero, dite_eq_right (show ¬ x < 0 by omega), dite_eq_left hx,
      List.get_eq_getElem]
  rw [he]
  exact List.getElem_mem hx

/-- A variable, substituted by machine values, is a machine value. -/
lemma Term.var_subs_isMValue {Δ Γ x A} {γ : List Term} : Γ ⊢[Δ] Term.var x ⦂ A →
    γ.length = Γ.length → (∀ u ∈ γ, IsMValue u) → IsMValue ((Term.var x).subs γ 0) :=
  fun T => fun hl hγ => hγ _ (Term.subs_var_mem T hl)

/-- A term that substitutions of machine values turn into a machine value
(a variable, a `delay`), closed by related substitutions, gives related
values in the same world. -/
lemma value_rel {Δ Γ v A}
    (P : ∀ {γ : List Term}, γ.length = Γ.length → (∀ u ∈ γ, IsMValue u) →
      IsMValue (v.subs γ 0)) (T : Γ ⊢[Δ] v ⦂ A) (hΓ : Ctx.Closed Γ) {j W γ₁ γ₂} : W.Wf j →
    W.Over Δ → CRel j Γ W γ₁ γ₂ → ∃ p₁ p₂, VRel j A W ⟨v.subs γ₁ 0, p₁⟩ ⟨v.subs γ₂ 0, p₂⟩ := by
  intro hW hΔ C
  have p₁ := P C.length C.isMValueL
  have p₂ := P C.lengthR C.isMValueR
  obtain ⟨u₁, u₂, W₁, R₁, R₂, X, V⟩ := run_refl T hΓ hW hΔ C
  have d₁ := Eval.determ R₁ (Eval.value p₁)
  have d₂ := Eval.determ R₂ (Eval.value p₂)
  simp only [Prod.mk.injEq] at d₁ d₂
  obtain ⟨rfl, e₁⟩ := d₁
  obtain ⟨rfl, e₂⟩ := d₂
  exact ⟨p₁, p₂, V.mono (X.le_of_env_eq e₁ e₂)⟩

/-- `value_rel` at a variable. -/
lemma var_rel {Δ Γ x A} (T : Γ ⊢[Δ] Term.var x ⦂ A) (hΓ : Ctx.Closed Γ) {j W γ₁ γ₂} : W.Wf j →
    W.Over Δ → CRel j Γ W γ₁ γ₂ →
    ∃ p₁ p₂, VRel j A W ⟨(Term.var x).subs γ₁ 0, p₁⟩ ⟨(Term.var x).subs γ₂ 0, p₂⟩ :=
  fun hW hΔ C => value_rel (Term.var_subs_isMValue T) T hΓ hW hΔ C

/-- `value_rel` at a `delay`. -/
lemma delay_rel {Δ Γ t A} (T : Γ ⊢[Δ] Term.delay t ⦂ A) (hΓ : Ctx.Closed Γ) {j W γ₁ γ₂} : W.Wf j →
    W.Over Δ → CRel j Γ W γ₁ γ₂ →
    ∃ p₁ p₂, VRel j A W ⟨(Term.delay t).subs γ₁ 0, p₁⟩ ⟨(Term.delay t).subs γ₂ 0, p₂⟩ :=
  fun hW hΔ C => value_rel (v := Term.delay t) (fun _ _ => IsMValue.delay) T hΓ hW hΔ C

/-- `var_rel` at a signal type: related locations. -/
lemma var_rel_sig {Δ Γ x A} (T : Γ ⊢[Δ] Term.var x ⦂ .sig A) (hΓ : Ctx.Closed Γ) {j W γ₁ γ₂} :
    W.Wf j → W.Over Δ → CRel j Γ W γ₁ γ₂ →
    ∃ l₁ l₂, (Term.var x).subs γ₁ 0 = Term.loc l₁ ∧ (Term.var x).subs γ₂ 0 = Term.loc l₂ ∧
      VRel j (.sig A) W (MVal.loc l₁) (MVal.loc l₂) := by
  intro hW hΔ C
  obtain ⟨p₁, p₂, V⟩ := var_rel T hΓ hW hΔ C
  obtain ⟨l₁, l₂, -, -, e₁, e₂, -⟩ := VRel.sig_def.mp V
  have ee₁ : (⟨(Term.var x).subs γ₁ 0, p₁⟩ : MVal) = MVal.loc l₁ := e₁
  have ee₂ : (⟨(Term.var x).subs γ₂ 0, p₂⟩ : MVal) = MVal.loc l₂ := e₂
  rw [ee₁, ee₂] at V
  exact ⟨l₁, l₂, congrArg Subtype.val e₁, congrArg Subtype.val e₂, V⟩

end Equality
