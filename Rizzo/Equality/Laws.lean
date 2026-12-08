import Rizzo.Equality.Reflexivity
import Rizzo.Equality.Join
import Rizzo.Equality.Conv
import Rizzo.Equality.Theory

/-!
Computation rules valid as a single link of the relation, plus `MidRel`
(substitutions with a special entry for one variable). What only one side
computes is its own (`World.Ext.onlyL`/`onlyR`), so it may be discarded; work
done in different orders is reconciled by a join (`World.Ext.cross`).
-/

open Typ Term

-------------------------------------------
-- `selMap`, and the branches of η for  --
-- sums, under a closing substitution   --
-------------------------------------------

/-- `selMap` of closed functions, with the weakenings gone. -/
lemma Term.selMap_closed {g h : Term} : g.Closed → h.Closed →
    Term.selMap g h = Term.lam (Term.case (Term.var 0)
      (Term.in1 (Term.case (Term.var 0) (Term.in1 (Term.app g (Term.var 0)))
        (Term.in2 (Term.app h (Term.var 0)))))
      (Term.in2 (Term.pair (Term.app g (Term.pr1 (Term.var 0)))
        (Term.app h (Term.pr2 (Term.var 0)))))) := by
  intro hg hh
  simp [Term.selMap, hg.shift, hh.shift]

/-- Evaluates `λ`s/`case`s applied to values and the injections, pairs and
projections around values. -/
macro "eval_elim" : tactic => `(tactic| repeat' (first
  | (refine Eval.app_lam_val (by is_value) ?_; try simp [Term.sub])
  | (refine Eval.case_in1_val (by is_value) ?_; try simp [Term.sub])
  | (refine Eval.case_in2_val (by is_value) ?_; try simp [Term.sub])
  | apply Eval.in1
  | apply Eval.in2
  | apply Eval.pair
  | exact Eval.pr1_val (by is_value) (by is_value)
  | exact Eval.pr2_val (by is_value) (by is_value)
  | exact Eval.value (by is_value)))

/-- Evaluating `selMap g h` on `left a`. -/
lemma Eval.selMap_left {g h : Term} {a c : MVal} {ε ε'} : g.Closed → h.Closed →
    (Term.app g a.val, ε) ⇓ (c, ε') →
    (Term.app (Term.selMap g h) (Term.in1 (Term.in1 a.val)), ε) ⇓ (MVal.in1 (MVal.in1 c), ε') := by
  intro hg hh R
  have := a.property
  rw [Term.selMap_closed hg hh]
  refine Eval.app_lam_val (by is_value) ?_
  simp only [Term.sub, Term.subs, hg.subs, hh.subs]
  refine Eval.case_in1_val (by is_value) ?_
  simp only [Term.sub, Term.subs, hg.subs, hh.subs]
  refine .in1 (Eval.case_in1_val (by is_value) ?_)
  simp only [Term.sub, Term.subs, hg.subs]
  exact .in1 R

lemma Eval.selMap_right {g h : Term} {b d : MVal} {ε ε'} : g.Closed → h.Closed →
    (Term.app h b.val, ε) ⇓ (d, ε') →
    (Term.app (Term.selMap g h) (Term.in1 (Term.in2 b.val)), ε) ⇓ (MVal.in1 (MVal.in2 d), ε') := by
  intro hg hh R
  have := b.property
  rw [Term.selMap_closed hg hh]
  refine Eval.app_lam_val (by is_value) ?_
  simp only [Term.sub, Term.subs, hg.subs, hh.subs]
  refine Eval.case_in1_val (by is_value) ?_
  simp only [Term.sub, Term.subs, hg.subs, hh.subs]
  refine .in1 (Eval.case_in2_val (by is_value) ?_)
  simp only [Term.sub, Term.subs, hh.subs]
  exact .in2 R

lemma Eval.selMap_both {g h : Term} {a b c d : MVal} {ε ε' ε''} : g.Closed → h.Closed →
    (Term.app g a.val, ε) ⇓ (c, ε') → (Term.app h b.val, ε') ⇓ (d, ε'') →
    (Term.app (Term.selMap g h) (Term.in2 (Term.pair a.val b.val)), ε) ⇓
      (MVal.in2 (MVal.pair c d), ε'') := by
  intro hg hh Rg Rh
  have := a.property
  have := b.property
  rw [Term.selMap_closed hg hh]
  refine Eval.app_lam_val (by is_value) ?_
  simp only [Term.sub, Term.subs, hg.subs, hh.subs]
  refine Eval.case_in2_val (by is_value) ?_
  simp only [Term.sub, Term.subs, hg.subs, hh.subs]
  obtain ⟨g', ε₁, Rg₁, Rg₂⟩ := Eval.app_val_inv Rg
  obtain ⟨h', ε₂, Rh₁, Rh₂⟩ := Eval.app_val_inv Rh
  exact .in2 (.pair (.app Rg₁ (Eval.pr1_val a.property b.property) Rg₂)
    (.app Rh₁ (Eval.pr2_val a.property b.property) Rh₂))

/-- Closing `selMap g h` closes `g` and `h`. -/
lemma Term.selMap_subs {g h : Term} {γ : List Term} : (∀ v ∈ γ, v.Closed) →
    (Term.selMap g h).subs γ 0 = Term.selMap (g.subs γ 0) (h.subs γ 0) := by
  intro hγ
  simp [Term.selMap, Term.subs_shift_le hγ (Nat.zero_le _)]

/-- A branch of η for sums, closed by `γ` and applied to `a`, is `t` closed by
`inj a :: γ`. -/
lemma Term.sum_eta_branch {t a : Term} {γ : List Term} {inj : Term → Term} :
    (∀ u δ k, (inj u).subs δ k = inj (u.subs δ k)) → (∀ w ∈ γ, w.Closed) → a.Closed →
    (inj a).Closed → t.ClosedAt (γ.length + 1) →
    (((t.shift 1).inst 0 (inj (Term.var 0))).subs γ 1).sub a = t.subs (inj a :: γ) 0 := by
  intro hinj hγ ha hia C
  have hγ' : ∀ w ∈ a :: γ, w.Closed :=
    List.forall_mem_cons.2 ⟨ha, hγ⟩
  have C' : (t.shift 1).ClosedAt (γ.length + 2) := by
    simpa using (C.shift (c := 1))
  rw [Term.sub, Term.subs_subs_closed hγ,
    Term.inst_subs hγ' hia (by simpa [Nat.add_comm] using C'.mono (by omega)) (by simp [hinj])]
  have := Term.NoVar.subs_strengthen (t := t.shift 1) (w := a) (δ := [inj a]) (η := γ) hγ ha
    (C'.mono (by simp; omega)) Term.noVar_shift
  simpa using this

namespace Equality

-------------------
-- Preliminaries --
-------------------

/-- A variable under `δ ++ e :: η`, `CRel`-related around a related entry `e`. -/
lemma CRel.var_mid {j Γ₁ A Γ₂ W δ₁ δ₂ η₁ η₂ e₁ e₂ x B} : W.Wf j → CRel j Γ₁ W δ₁ δ₂ →
    CRel j Γ₂ W η₁ η₂ → (Γ₁ ++ A :: Γ₂)[x]? = some B → TRel j A W e₁ e₂ →
    TRel j B W ((Term.var x).subs (δ₁ ++ e₁ :: η₁) 0) ((Term.var x).subs (δ₂ ++ e₂ :: η₂) 0) := by
  intro hW Cδ Cη h he
  have l₁ := Cδ.length
  have l₂ := Cδ.lengthR
  rcases Nat.lt_trichotomy x Γ₁.length with hx | rfl | hx
  · rw [List.getElem?_append_left hx] at h
    obtain ⟨w₁, w₂, h₁, h₂, V⟩ := Cδ.get h
    rw [Term.subs_var_zero (by rw [List.getElem?_append_left (by omega)]; exact h₁),
      Term.subs_var_zero (by rw [List.getElem?_append_left (by omega)]; exact h₂)]
    exact V.toTRel hW
  · rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero] at h
    cases h
    rwa [Term.subs_var_zero (t := e₁) (by simp [l₁]), Term.subs_var_zero (t := e₂) (by simp [l₂])]
  · obtain ⟨n, rfl⟩ : ∃ n, x = Γ₁.length + n + 1 := ⟨x - Γ₁.length - 1, by omega⟩
    rw [List.getElem?_append_right (by omega), show Γ₁.length + n + 1 - Γ₁.length = n + 1 by omega,
      List.getElem?_cons_succ] at h
    obtain ⟨w₁, w₂, h₁, h₂, V⟩ := Cη.get h
    rw [Term.subs_var_zero (t := w₁.val) (by
        rw [List.getElem?_append_right (by omega), l₁,
          show Γ₁.length + n + 1 - Γ₁.length = n + 1 by omega, List.getElem?_cons_succ]; exact h₁),
      Term.subs_var_zero (t := w₂.val) (by
        rw [List.getElem?_append_right (by omega), l₂,
          show Γ₁.length + n + 1 - Γ₁.length = n + 1 by omega, List.getElem?_cons_succ]; exact h₂)]
    exact V.toTRel hW

/-- `(b.inst 0 u).subs γ = b.subs (u.subs γ :: γ)`, left side. -/
lemma CRel.inst_subsL {j Γ W γ₁ γ₂ Δ A B b u} : CRel j Γ W γ₁ γ₂ → Ctx.Closed Γ → W.Over Δ →
    (A :: Γ) ⊢[Δ] b ⦂ B → Γ ⊢[Δ] u ⦂ A → (b.inst 0 u).subs γ₁ 0 = b.subs (u.subs γ₁ 0 :: γ₁) 0 :=
  fun C hΓ hΔ Tb Tu =>
    Term.inst_subs C.closedL (C.subsL hΓ hΔ Tu).closedAt (by simpa [C.length] using Tb.closedAt) rfl

lemma CRel.inst_subsR {j Γ W γ₁ γ₂ Δ A B b u} : CRel j Γ W γ₁ γ₂ → Ctx.Closed Γ → W.Over Δ →
    (A :: Γ) ⊢[Δ] b ⦂ B → Γ ⊢[Δ] u ⦂ A → (b.inst 0 u).subs γ₂ 0 = b.subs (u.subs γ₂ 0 :: γ₂) 0 :=
  fun C hΓ hΔ Tb Tu =>
    Term.inst_subs C.closedR (C.subsR hΓ hΔ Tu).closedAt
      (by simpa [C.lengthR] using Tb.closedAt) rfl

/-- Evaluating a β-redex under a closing substitution. -/
lemma Eval.beta_subs {b u : Term} {γ : List Term} (hγ : ∀ v ∈ γ, v.Closed) {v r : MVal} {ε ε' ε''} :
    (u.subs γ 0, ε) ⇓ (v, ε') → (b.subs (v.val :: γ) 0, ε') ⇓ (r, ε'') →
    ((Term.app (Term.lam b) u).subs γ 0, ε) ⇓ (r, ε'') :=
  fun R S => .app (.value IsMValue.lam) R (by rwa [Term.sub, Term.subs_subs_closed hγ])

/-- Closing substitutions for `Γ₁ ++ A :: Γ₂` whose entries at `|Γ₁|` are
related by `E`, the others by `CRel`. -/
def MidRel (E : Nat → World → List Term → List Term → Term → Term → Prop) (Γ₁ Γ₂ : Ctx)
    (j : Nat) (W : World) (γ₁ γ₂ : List Term) : Prop :=
  ∃ (δ₁ δ₂ η₁ η₂ : List Term) (e₁ e₂ : Term), γ₁ = δ₁ ++ e₁ :: η₁ ∧ γ₂ = δ₂ ++ e₂ :: η₂ ∧
    CRel j Γ₁ W δ₁ δ₂ ∧ CRel j Γ₂ W η₁ η₂ ∧ E j W η₁ η₂ e₁ e₂

/-- What `MidRel` asks of `E`: monotone, and well typed at `A`. -/
structure MidEntry (A : Typ) (E : Nat → World → List Term → List Term → Term → Term → Prop) :
    Prop where
  mono : ∀ {j W W' η₁ η₂ e₁ e₂}, E j W η₁ η₂ e₁ e₂ → W.le W' → E j W' η₁ η₂ e₁ e₂
  typedL : ∀ {j W η₁ η₂ e₁ e₂}, E j W η₁ η₂ e₁ e₂ → ⊢[W.Δ₁, W.ε₁.now.type] e₁ ⦂ A
  typedR : ∀ {j W η₁ η₂ e₁ e₂}, E j W η₁ η₂ e₁ e₂ → ⊢[W.Δ₂, W.ε₂.now.type] e₂ ⦂ A

namespace MidRel

variable {E : Nat → World → List Term → List Term → Term → Term → Prop} {Γ₁ : Ctx} {A : Typ}
  {Γ₂ : Ctx}

lemma mono (hE : MidEntry A E) {j W W' γ₁ γ₂} : MidRel E Γ₁ Γ₂ j W γ₁ γ₂ → W.le W' →
    MidRel E Γ₁ Γ₂ j W' γ₁ γ₂ := by
  intro C h
  obtain ⟨δ₁, δ₂, η₁, η₂, e₁, e₂, rfl, rfl, Cδ, Cη, Ce⟩ := C
  exact ⟨δ₁, δ₂, η₁, η₂, e₁, e₂, rfl, rfl, Cδ.mono h, Cη.mono h, hE.mono Ce h⟩

/-- Going under a binder. -/
lemma cons {A' j W γ₁ γ₂} {u₁ u₂ : MVal} : MidRel E Γ₁ Γ₂ j W γ₁ γ₂ → VRel j A' W u₁ u₂ →
    MidRel E (A' :: Γ₁) Γ₂ j W (u₁.val :: γ₁) (u₂.val :: γ₂) := by
  intro C V
  obtain ⟨δ₁, δ₂, η₁, η₂, e₁, e₂, rfl, rfl, Cδ, Cη, Ce⟩ := C
  exact ⟨u₁.val :: δ₁, u₂.val :: δ₂, η₁, η₂, e₁, e₂, rfl, rfl, .cons V Cδ, Cη, Ce⟩

lemma substRel (hE : MidEntry A E) (hΓ : Ctx.Closed (Γ₁ ++ A :: Γ₂)) :
    SubstRel (Γ₁ ++ A :: Γ₂) (MidRel E Γ₁ Γ₂) where
  mono := fun C X => C.mono hE X.toLe
  typedL := by
    rintro j W γ₁ γ₂ ⟨δ₁, δ₂, η₁, η₂, e₁, e₂, rfl, rfl, Cδ, Cη, Ce⟩
    exact (Cδ.typedL (Ctx.Closed.left hΓ)).append
      (.cons (hE.typedL Ce) (Cη.typedL (Ctx.Closed.mid_right hΓ)))
  typedR := by
    rintro j W γ₁ γ₂ ⟨δ₁, δ₂, η₁, η₂, e₁, e₂, rfl, rfl, Cδ, Cη, Ce⟩
    exact (Cδ.typedR (Ctx.Closed.left hΓ)).append
      (.cons (hE.typedR Ce) (Cη.typedR (Ctx.Closed.mid_right hΓ)))

/-- `MidRel` is a `LaterRel` if `E` survives lowering the index and ticks. -/
lemma laterRel : MidEntry A E →
    (∀ {j k W η₁ η₂ e₁ e₂}, E j W η₁ η₂ e₁ e₂ → k ≤ j → E k W η₁ η₂ e₁ e₂) →
    (∀ {j W W' τ η₁ η₂ e₁ e₂}, E (j + 1) W η₁ η₂ e₁ e₂ → Tick j W τ W' →
      E j W' η₁ η₂ e₁ e₂) → Ctx.Closed (Γ₁ ++ A :: Γ₂) →
    LaterRel (Γ₁ ++ A :: Γ₂) (MidRel E Γ₁ Γ₂) :=
  fun hE hd ht hΓ => { substRel hE hΓ with
    future := fun C h => C.mono hE h
    down := by
      rintro j k W γ₁ γ₂ ⟨δ₁, δ₂, η₁, η₂, e₁, e₂, rfl, rfl, Cδ, Cη, Ce⟩ hk
      exact ⟨δ₁, δ₂, η₁, η₂, e₁, e₂, rfl, rfl, Cδ.down hk, Cη.down hk, hd Ce hk⟩
    tick := by
      rintro j W W' τ γ₁ γ₂ ⟨δ₁, δ₂, η₁, η₂, e₁, e₂, rfl, rfl, Cδ, Cη, Ce⟩ T
      exact ⟨δ₁, δ₂, η₁, η₂, e₁, e₂, rfl, rfl, Cδ.tick T, Cη.tick T, ht Ce T⟩ }

/-- Variables under `MidRel`. -/
lemma var {Δ i x B} :
    (∀ {j W η₁ η₂ e₁ e₂}, j ≤ i → W.Wf j → W.Over Δ → CRel j Γ₂ W η₁ η₂ →
      E j W η₁ η₂ e₁ e₂ → TRel j A W e₁ e₂) → (Γ₁ ++ A :: Γ₂)[x]? = some B →
    LogEqR Δ (MidRel E Γ₁ Γ₂) i (Term.var x) (Term.var x) B := by
  intro huse h
  intro j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨δ₁, δ₂, η₁, η₂, e₁, e₂, rfl, rfl, Cδ, Cη, Ce⟩ := C
  exact CRel.var_mid hW Cδ Cη h (huse hj hW hΔ Cη Ce)

end MidRel

---------------------
-- Index 0         --
---------------------

/-- At index 0 any two well-typed delayed computations are related. -/
theorem LogEq.zeroA {Δ Γ A s t} : Ctx.Closed Γ → Γ ⊢[Δ] s ⦂ Ⓐ A → Γ ⊢[Δ] t ⦂ Ⓐ A →
    LogEq Δ Γ 0 s t (Ⓐ A) := by
  intro hΓ Ts Tt
  intro j hj W hW hΔ γ₁ γ₂ C
  obtain rfl : j = 0 := by omega
  obtain ⟨a₁, _, Wa, R₁, -, -, -⟩ := run_refl Ts hΓ hW hΔ C
  obtain ⟨_, b₂, Wb, -, R₂, -, -⟩ := run_refl Tt hΓ hW hΔ C
  have T₁ := C.subsL hΓ hΔ Ts
  have T₂ := C.subsR hΓ hΔ Tt
  refine TRel.intro (W' := (W.onlyL Wa.ε₁).onlyR Wb.ε₂) R₁ R₂ (World.Ext.only₂ hW T₁ T₂ R₁ R₂) ?_
  exact VRel.delayA_zero_of (Eval.preserve ⟨T₁, hW.nowL⟩ R₁).term
    (Eval.preserve ⟨T₂, hW.nowR⟩ R₂).term

-------------------------------------
-- Discarding a computation        --
-------------------------------------

/-- What the left's `t` allocates is its own. -/
theorem LogEq.pr1_beta {Δ Γ i A B s t} : Ctx.Closed Γ → Γ ⊢[Δ] s ⦂ A → Γ ⊢[Δ] t ⦂ B →
    LogEq Δ Γ i (pr1 (pair s t)) s A := by
  intro hΓ Ts Tt
  intro j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨a₁, a₂, W₁, R₁, R₂, X₁, Va⟩ := run_refl Ts hΓ hW hΔ C
  have C₁ := C.mono X₁.toLe
  have hΔ₁ := hΔ.mono X₁.toLe
  obtain ⟨b₁, _, W₂, R₁', -, -, -⟩ := run_refl Tt hΓ X₁.wf hΔ₁ C₁
  have X₂ := World.Ext.onlyL X₁.wf (C₁.subsL hΓ hΔ₁ Tt) R₁'
  exact TRel.intro (W' := W₁.onlyL W₂.ε₁) (.pr1 (.pair R₁ R₁')) R₂ (X₁.trans X₂)
    (Va.mono X₂.toLe)

/-- What the left's `s` allocates is its own. -/
theorem LogEq.pr2_beta {Δ Γ i A B s t} : Ctx.Closed Γ → Γ ⊢[Δ] s ⦂ A → Γ ⊢[Δ] t ⦂ B →
    LogEq Δ Γ i (pr2 (pair s t)) t B := by
  intro hΓ Ts Tt
  intro j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨a₁, _, Wa, R₁, -, -, -⟩ := run_refl Ts hΓ hW hΔ C
  have X₁ := World.Ext.onlyL hW (C.subsL hΓ hΔ Ts) R₁
  obtain ⟨b₁, b₂, W₂, R₁', R₂', X₂, Vb⟩ :=
    run_refl Tt hΓ X₁.wf (hΔ.mono X₁.toLe) (C.mono X₁.toLe)
  exact TRel.intro (.pr2 (.pair R₁ R₁')) R₂' (X₁.trans X₂) Vb

------------------------------------
-- η and `appE` of the identity   --
------------------------------------

/-- A function is related to the η-expansion of a related one. -/
lemma VRel.eta {A B : Typ} : A.Closed →
    ∀ j {W} {f₁ f₂ : Term},
    VRel j (A ⟶ B) W (MVal.lam f₁) (MVal.lam f₂) →
    VRel j (A ⟶ B) W (MVal.lam f₁) (MVal.lam (app (Term.lam f₂) (Term.var 0))) := by
  intro hA
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro W f₁ f₂ V
  obtain ⟨b₁, b₂, e₁, e₂, T₁, T₂, happ, htk⟩ := VRel.arr_def.mp V
  obtain rfl := MVal.lam_inj e₁
  obtain rfl := MVal.lam_inj e₂
  have hc : (Term.lam f₂).Closed := T₂.closedAt
  refine VRel.arr_def.mpr ⟨f₁, _, rfl, rfl, T₁, .lam hA (.app T₂.weaken_closed (.var rfl)),
    fun k hk W' hle hW' u₁ u₂ Vu => ?_, fun k hk e W' T => ih k hk (htk k hk e W' T)⟩
  obtain ⟨r₁, r₂, W'', R₁, R₂, X, Vr⟩ := (happ k hk W' hle hW' u₁ u₂ Vu).elim
  have e : (app (Term.lam f₂) (Term.var 0)).sub u₂.val = app (Term.lam f₂) u₂.val := by
    rw [Term.sub]
    show Term.app ((Term.lam f₂).subs [u₂.val] 0) ((Term.var 0).subs [u₂.val] 0) = _
    rw [hc.subs]
    simp [Term.subs]
  rw [e]
  exact TRel.intro R₁ (.app (.value IsMValue.lam) (.value u₂.property) R₂) X Vr

theorem LogEq.eta {Δ Γ i A B x} : A.Closed → Ctx.Closed Γ → Γ ⊢[Δ] Term.var x ⦂ A ⟶ B →
    LogEq Δ Γ i (Term.var x) (Term.lam (app (Term.var (x + 1)) (Term.var 0))) (A ⟶ B) := by
  intro hA hΓ Tv
  show LogEq Δ Γ i (Term.var x) (Term.lam (app ((Term.var x).shift 0) (Term.var 0))) (A ⟶ B)
  intro j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨p₁, p₂, V⟩ := var_rel Tv hΓ hW hΔ C
  generalize Term.var x = v at Tv p₁ p₂ V ⊢
  obtain ⟨f₁, f₂, e₁, e₂, -⟩ := VRel.arr_def.mp V
  have h₂ : v.subs γ₂ 0 = Term.lam f₂ := congrArg Subtype.val e₂
  have hc : (Term.lam f₂).Closed := h₂ ▸ (C.subsR hΓ hΔ Tv).closedAt
  have hs : (Term.lam (app (v.shift 0) (Term.var 0))).subs γ₂ 0 =
      Term.lam (app (Term.lam f₂) (Term.var 0)) := by
    simp only [Term.subs]
    rw [Term.subs_shift C.closedR, h₂, hc.shift]
    rfl
  rw [e₁, e₂] at V
  rw [hs]
  refine TRel.intro (W' := W) (v₁ := MVal.lam f₁) ?_ (.value IsMValue.lam) (World.ExtW.refl hW)
    (VRel.eta hA j V)
  rw [← e₁]
  exact .value p₁

/-- `delay (λ y . y) ⧁ d` is related to `d`. -/
lemma VRel.appE_id {A : Typ} : A.Closed →
    ∀ {j W} {d₁ d₂ : MVal},
    VRel j (Ⓔ A) W d₁ d₂ → VRel j (Ⓔ A) W ((MVal.delay (Term.lam (Term.var 0))).appE d₁) d₂ := by
  intro hA
  intro j
  induction j using Nat.strong_induction_on with
  | _ n ih =>
      intro W d₁ d₂ V
      obtain ⟨T₁, T₂⟩ := V.delayE_wf
      refine VRel.delayE_def.mpr ⟨.appE (.delay (.lam hA (.var rfl))) T₁, T₂,
        fun j hj τ W' T => ?_⟩
      obtain ⟨ag, adv, pers⟩ := V.delayE_obl hj τ W' T
      refine ⟨by rw [MVal.tickedOn_appE]; exact ag, fun e₁ e₂ hτ htk => ?_, ih j hj pers⟩
      have tk : ((MVal.delay (Term.lam (Term.var 0))).appE d₁).ticked W'.ε₁.now e₁.chan =
          d₁.ticked W'.ε₁.now e₁.chan := by
        simp
      obtain ⟨w₁, w₂, W'', hle, A₁, A₂, Vw⟩ := adv e₁ e₂ hτ (tk ▸ htk)
      refine ⟨w₁, w₂, W'', hle, .appE A₁ (.app (.value IsMValue.lam) (.value w₁.property) ?_),
        A₂, Vw⟩
      simp only [Term.sub, Term.subs]
      exact .value w₁.property

theorem LogEq.appE_id {Δ Γ i A d} : A.Closed → Ctx.Closed Γ → Γ ⊢[Δ] d ⦂ Ⓔ A →
    LogEq Δ Γ i (appE (Term.delay (Term.lam (Term.var 0))) d) d (Ⓔ A) := by
  intro hA hΓ Td
  intro j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨d₁, d₂, W₁, R₁, R₂, X₁, Vd⟩ := run_refl Td hΓ hW hΔ C
  simp only [Term.subs]
  exact TRel.intro (.appE (.value IsMValue.delay) R₁) R₂ X₁ (VRel.appE_id hA Vd)

/-- `d ⧁ never` never ticks, so is related to `never`. -/
lemma VRel.appE_never {A B : Typ} : A.Closed → B.Closed →
    ∀ {j W} {d : MVal},
    (⊢[W.Δ₁, W.ε₁.now.type] d.val ⦂ Ⓐ (A ⟶ B)) →
    VRel j (Ⓔ B) W (d.appE MVal.never) MVal.never := by
  intro hA hB
  intro j
  induction j using Nat.strong_induction_on with
  | _ n ih =>
      intro W d Td
      refine VRel.delayE_def.mpr ⟨.appE Td (.never hA), .never hB, fun j hj τ W' T => ?_⟩
      have tk : ∀ o, (d.appE MVal.never).tickedOn W'.ε₁.now o = false := by
        intro o; cases o <;> simp [MVal.tickedOn, MVal.ticked, MVal.appE, MVal.never, Term.ticked]
      refine ⟨by rw [tk, MVal.tickedOn_never], fun e₁ e₂ hτ h => ?_, ih j hj (T.typedL Td)⟩
      subst hτ
      exact absurd ((tk (some e₁)).symm.trans h) (by simp)

/-- What the left's `d` allocates is its own. -/
theorem LogEq.appE_never {Δ Γ i A B d} : A.Closed → B.Closed → Ctx.Closed Γ → Γ ⊢[Δ] d ⦂ Ⓐ (A ⟶ B) →
    LogEq Δ Γ i (appE d Term.never) Term.never (Ⓔ B) := by
  intro hA hB hΓ Td
  intro j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨d₁, _, W₁, R₁, -, -, -⟩ := run_refl Td hΓ hW hΔ C
  have Td₁ := C.subsL hΓ hΔ Td
  have X := World.Ext.onlyL hW Td₁ R₁
  simp only [Term.subs]
  exact TRel.intro (W' := W.onlyL W₁.ε₁) (.appE R₁ (.value IsMValue.never))
    (.value IsMValue.never) X
    (VRel.appE_never hA hB (W := W.onlyL W₁.ε₁) (Eval.preserve ⟨Td₁, hW.nowL⟩ R₁).term)

---------------------------------
-- η for signals               --
---------------------------------

/-- **η for signals.** The copy's stored tail `tail l` follows `l`, so it is
linked as `l`'s tail is (`World.Linked.stepR`). -/
theorem LogEq.sig_eta {Δ Γ i A x} : Ctx.Closed Γ → Γ ⊢[Δ] Term.var x ⦂ .sig A →
    LogEq Δ Γ i (Term.var x) (Term.sig A (Term.head (Term.var x)) (Term.tail (Term.var x)))
      (.sig A) := by
  intro hΓ Tv
  intro j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨p₁, p₂, V⟩ := var_rel Tv hΓ hW hΔ C
  generalize Term.var x = v at Tv p₁ p₂ V ⊢
  obtain ⟨l₁, l₂, s₁, s₂, e₁, e₂, hl₁, hl₂, ht₁, ht₂, hhd, hlk⟩ := VRel.sig_def.mp V
  have h₂ : v.subs γ₂ 0 = Term.loc l₂ := congrArg Subtype.val e₂
  have hs : (Term.sig A (Term.head v) (Term.tail v)).subs γ₂ 0 =
      Term.sig A (Term.head (Term.loc l₂)) (Term.tail (Term.loc l₂)) := by
    simp only [Term.subs, h₂]
  rw [hs]
  have R₂ : (Term.sig A (Term.head (Term.loc l₂)) (Term.tail (Term.loc l₂)), W.ε₂) ⇓
      (MVal.loc W.σ₂.alloc,
        W.σ₂.insert W.σ₂.alloc ⟨A, s₂.head, false, MVal.tail l₂⟩ W.σ₂.alloc_fresh ⧸ W.Δ₂) :=
    .sig (.head (.value IsMValue.loc) hl₂) (.tail (.value IsMValue.loc))
  have Tl₂ : ⊢{W.ε₂} Term.loc l₂ ⦂ .sig A := .loc (by simp [Heap.type_lookup, hl₂, ht₂])
  have X := World.Ext.onlyR hW (.sig (.head Tl₂) (.tail Tl₂)) R₂
  have lk : (W.onlyR (W.σ₂.insert W.σ₂.alloc ⟨A, s₂.head, false, MVal.tail l₂⟩
      W.σ₂.alloc_fresh ⧸ W.Δ₂)).ε₂.now.lookup W.σ₂.alloc =
      some ⟨A, s₂.head, false, MVal.tail l₂⟩ :=
    Store.lookup_insert _ _ _ (Store.alloc_fresh _)
  refine TRel.intro (W' := W.onlyR _) (v₁ := MVal.loc l₁) (by rw [← e₁]; exact .value p₁) R₂ X
    (VRel.sig_def.mpr ⟨l₁, _, s₁, _, rfl, rfl, AList.le.lookup X.now₁ hl₁, lk, ht₁, rfl,
      hhd.mono X.toLe, World.Linked.stepR lk rfl (hlk.mono X.toLe)⟩)

-----------------------------------
-- η for products                --
-----------------------------------

/-- **η for products.** A related pair is related componentwise, and taking it apart
and rebuilding it allocates nothing. -/
theorem LogEq.prod_eta {Δ Γ i A B x} : Ctx.Closed Γ → Γ ⊢[Δ] Term.var x ⦂ A ⨂ B →
    LogEq Δ Γ i (Term.var x) (Term.pair (Term.pr1 (Term.var x)) (Term.pr2 (Term.var x)))
      (A ⨂ B) := by
  intro hΓ Tv
  intro j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨p₁, p₂, V⟩ := var_rel Tv hΓ hW hΔ C
  generalize Term.var x = v at Tv p₁ p₂ V ⊢
  obtain ⟨a₂, b₂, e₂⟩ : ∃ a₂ b₂, (⟨v.subs γ₂ 0, p₂⟩ : MVal) = MVal.pair a₂ b₂ := by
    obtain ⟨-, a₂, -, b₂, -, e₂, -⟩ := VRel.prod_def.mp V
    exact ⟨a₂, b₂, e₂⟩
  have h₂ : v.subs γ₂ 0 = (MVal.pair a₂ b₂).val := congrArg Subtype.val e₂
  simp only [Term.subs, h₂]
  rw [e₂] at V
  exact TRel.intro (W' := W) (.value p₁)
    (.pair (.pr1 (.value (MVal.pair a₂ b₂).property)) (.pr2 (.value (MVal.pair a₂ b₂).property)))
    (World.ExtW.refl hW) V

-----------------------------------
-- Composing under `appE`        --
-----------------------------------

/-- `delay f ⧁ (delay g ⧁ d)` against `delay (λ y . f (g y)) ⧁ d`. The sides
evaluate `f` and `g` in opposite orders, so each is related in a tick world
where the other side has moved on, and the results join (`World.Ext.cross`). -/
lemma VRel.appE_comp {A B C : Typ} : A.Closed →
    ∀ {j W} {f₁ f₂ g₁ g₂ : Term} {d₁ d₂ : MVal},
      VRel j (Ⓐ (B ⟶ C)) W (MVal.delay f₁) (MVal.delay f₂) →
      VRel j (Ⓐ (A ⟶ B)) W (MVal.delay g₁) (MVal.delay g₂) →
      VRel j (Ⓔ A) W d₁ d₂ →
      VRel j (Ⓔ C) W ((MVal.delay f₁).appE ((MVal.delay g₁).appE d₁))
        ((MVal.delay (Term.lam (app f₂ (app g₂ (Term.var 0))))).appE d₂) := by
  intro hA
  intro j
  induction j using Nat.strong_induction_on with
  | _ n ih =>
      intro W f₁ f₂ g₁ g₂ d₁ d₂ Vf Vg Vd
      obtain ⟨Tf₁, Tf₂⟩ := Vf.delayA_typed
      obtain ⟨Tg₁, Tg₂⟩ := Vg.delayA_typed
      obtain ⟨Td₁, Td₂⟩ := Vd.delayE_wf
      refine VRel.delayE_def.mpr ⟨.appE (.delay Tf₁) (.appE (.delay Tg₁) Td₁),
        .appE (.delay (.lam hA (.app Tf₂.weaken_closed (.app Tg₂.weaken_closed (.var rfl))))) Td₂,
        fun j hj τ W' T => ?_⟩
      obtain ⟨ag, -, pers⟩ := Vd.delayE_obl hj τ W' T
      refine ⟨by simp only [MVal.tickedOn_appE]; exact ag, fun e₁ e₂ hτ htk => ?_,
        ih j hj (Vf.delayA_obl hj τ W' T).2 (Vg.delayA_obl hj τ W' T).2 pers⟩
      subst hτ
      have tk₁ : ((MVal.delay f₁).appE ((MVal.delay g₁).appE d₁)).ticked W'.ε₁.now e₁.chan =
          d₁.ticked W'.ε₁.now e₁.chan := by
        simp
      obtain ⟨a₁, a₂, W₁, A₁, A₂, Va, T₁, hle₁⟩ := Vd.delayE_adv hj T (tk₁.symm.trans htk)
      obtain ⟨Ta₁, Ta₂⟩ := Va.typed hA
      -- the right evaluates `f` first, alone
      obtain ⟨hf₀, -, Tf₂₀⟩ := Vf.delayA_obl_typed hj T₁
      obtain ⟨-, F₂, Wf₀, -, Rf₂, -, -⟩ := hf₀.elim
      have XP₁ : World.Ext j W₁ (W₁.onlyR Wf₀.ε₂) := World.Ext.onlyR T₁.wf Tf₂₀ Rf₂
      have T₂ : Tick j W (.both e₁ e₂) (W₁.onlyR Wf₀.ε₂) := T₁.ext XP₁ .done Rf₂.extend
      obtain ⟨b₁, b₂, Wg, RG₁, RG₂, XG, Vb⟩ := VRel.app_delayed (Vg.delayA_obl_typed hj T₂).1 (Va.mono XP₁.toLe)
      have XP₂ : World.Ext j W₁ (W₁.onlyL Wg.ε₁) :=
        World.Ext.onlyL T₁.wf (.app (Vg.delayA_obl_typed hj T₁).2.1 Ta₁) RG₁
      have T₃ : Tick j W (.both e₁ e₂) (W₁.onlyL Wg.ε₁) := T₁.ext XP₂ RG₁.extend .done
      obtain ⟨F₁, F₂', Wf, Rf₁, Rf₂', XF, VF⟩ := (Vf.delayA_obl_typed hj T₃).1.elim
      obtain ⟨rfl, hε⟩ := Prod.mk.inj (Eval.determ Rf₂ Rf₂')
      obtain ⟨J, eJ₁, eJ₂, hgJ, hfJ, XJ⟩ :=
        World.Ext.cross (P := W₁) (A := Wg) (B := Wf) (by rw [← hε]; exact XG) XF
      obtain ⟨fb₁, fb₂, rfl, rfl, -, -, happF, -⟩ := VRel.arr_def.mp VF
      obtain ⟨c₁, c₂, W₄, Rfb₁, Rfb₂, X₄, Vc⟩ :=
        (happF j le_rfl J hfJ XJ.wf b₁ b₂ (Vb.mono hgJ)).elim
      rw [eJ₁] at Rfb₁
      rw [eJ₂] at Rfb₂
      have advL : ((MVal.delay f₁).appE ((MVal.delay g₁).appE d₁), W'.ε₁) [e₁]⇘ (c₁, W₄.ε₁) :=
        .appE (.appE A₁ RG₁) (.app Rf₁ (.value b₁.property) Rfb₁)
      have hsub : (app f₂ (app g₂ (Term.var 0))).sub a₂.val = app f₂ (app g₂ a₂.val) := by
        rw [Term.sub]
        show app (f₂.subs [a₂.val] 0) (app (g₂.subs [a₂.val] 0) ((Term.var 0).subs [a₂.val] 0)) = _
        rw [Term.Closed.subs Tf₂.closedAt, Term.Closed.subs Tg₂.closedAt]
        simp [Term.subs]
      have advR : ((MVal.delay (Term.lam (app f₂ (app g₂ (Term.var 0))))).appE d₂, W'.ε₂) [e₂]⇘
          (c₂, W₄.ε₂) :=
        .appE A₂ (.app (.value IsMValue.lam) (.value a₂.property) (by
          rw [hsub]; exact .app Rf₂ RG₂ Rfb₂))
      exact ⟨c₁, c₂, W₄, hle₁.trans (XJ.trans X₄), advL, advR, Vc⟩

theorem LogEq.appE_comp {Δ Γ i A B C f g d} : A.Closed → Ctx.Closed Γ → Γ ⊢[Δ] f ⦂ B ⟶ C →
    Γ ⊢[Δ] g ⦂ A ⟶ B → Γ ⊢[Δ] d ⦂ Ⓔ A →
    LogEq Δ Γ i (appE (Term.delay f) (appE (Term.delay g) d))
      (appE (Term.delay (Term.lam (app (f.shift 0) (app (g.shift 0) (Term.var 0))))) d) (Ⓔ C) := by
  intro hA hΓ Tf Tg Td
  intro j hj W hW hΔ γ₁ γ₂ Cr
  obtain ⟨_, _, Vf⟩ := delay_rel (.delay Tf) hΓ hW hΔ Cr
  obtain ⟨_, _, Vg⟩ := delay_rel (.delay Tg) hΓ hW hΔ Cr
  obtain ⟨d₁, d₂, W₁, R₁, R₂, X₁, Vd⟩ := run_refl Td hΓ hW hΔ Cr
  have hs : (appE (Term.delay (Term.lam (app (f.shift 0) (app (g.shift 0) (Term.var 0))))) d).subs
      γ₂ 0 = appE (Term.delay (Term.lam (app (f.subs γ₂ 0) (app (g.subs γ₂ 0) (Term.var 0)))))
        (d.subs γ₂ 0) := by
    simp only [Term.subs]
    rw [Term.subs_shift Cr.closedR, Term.subs_shift Cr.closedR,
      (Cr.subsR hΓ hΔ Tf).closedAt.shift_eq (Nat.zero_le _),
      (Cr.subsR hΓ hΔ Tg).closedAt.shift_eq (Nat.zero_le _)]
    simp
  rw [hs]
  exact TRel.intro (.appE (.value IsMValue.delay) (.appE (.value IsMValue.delay) R₁))
    (.appE (.value IsMValue.delay) R₂) X₁
    (VRel.appE_comp hA (Vf.mono X₁.toLe) (Vg.mono X₁.toLe) Vd)

-----------------------------------
-- `Ⓐ` as an applicative functor --
-----------------------------------

/-- Related delayed computations stay related when each is replaced by one, typed in the
same world, that computes what it computes. -/
lemma VRel.delayA_expand {A : Typ} : ∀ {i W} {b₁ b₂ b₁' b₂' : Term},
    VRel i (Ⓐ A) W (MVal.delay b₁) (MVal.delay b₂) →
    (⊢[W.Δ₁, W.ε₁.now.type] b₁' ⦂ A) → (⊢[W.Δ₂, W.ε₂.now.type] b₂' ⦂ A) →
    (∀ {ε ε'} {v : MVal}, ⊩{ε} b₁ ⦂ A → (b₁, ε) ⇓ (v, ε') → (b₁', ε) ⇓ (v, ε')) →
    (∀ {ε ε'} {v : MVal}, ⊩{ε} b₂ ⦂ A → (b₂, ε) ⇓ (v, ε') → (b₂', ε) ⇓ (v, ε')) →
    VRel i (Ⓐ A) W (MVal.delay b₁') (MVal.delay b₂') := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
      intro W b₁ b₂ b₁' b₂' V T₁ T₂ E₁ E₂
      refine VRel.delayA_def.mpr ⟨_, _, rfl, rfl, T₁, T₂, fun j hj τ W' T => ?_⟩
      obtain ⟨h, U₁, U₂⟩ := V.delayA_obl_typed hj T
      obtain ⟨v₁, v₂, W'', R₁, R₂, X, Vv⟩ := h.elim
      exact ⟨TRel.intro (E₁ ⟨U₁, T.wf.nowL⟩ R₁) (E₂ ⟨U₂, T.wf.nowR⟩ R₂) X Vv,
        ih j hj (V.delayA_obl hj τ W' T).2 (T.typedL T₁) (T.typedR T₂) E₁ E₂⟩

/-- `delay (λ x . x) ⊛ a` against `a`. -/
theorem LogEq.appA_id {Δ Γ i A a} : A.Closed → Ctx.Closed Γ → Γ ⊢[Δ] a ⦂ Ⓐ A →
    LogEq Δ Γ i (appA (Term.delay (Term.lam (Term.var 0))) a) a (Ⓐ A) := by
  intro hA hΓ Ta
  intro j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨a₁, a₂, W₁, R₁, R₂, X₁, Va⟩ := run_refl Ta hΓ hW hΔ C
  obtain ⟨b₁, b₂, rfl, rfl, -⟩ := Va.delayA_wf
  obtain ⟨T₁, T₂⟩ := Va.delayA_typed
  simp only [Term.subs]
  refine TRel.intro (.appA (.value IsMValue.delay) R₁) R₂ X₁
    (VRel.delayA_expand Va (.app (.lam hA (.var rfl)) T₁) T₂ (fun _ R => ?_) fun _ R => R)
  refine .app (.value IsMValue.lam) R ?_
  simp only [Term.sub]
  exact .value (Subtype.property _)

/-- `λ f g x . f (g x)`, the function of `appA_comp`. -/
abbrev Term.compFn : Term :=
  Term.lam (Term.lam (Term.lam (app (Term.var 2) (app (Term.var 1) (Term.var 0)))))

lemma HasType.compFn {Δ H Γ A B C} : A.Closed → B.Closed → C.Closed →
    Γ ⊢[Δ, H] Term.compFn ⦂ (B ⟶ C) ⟶ (A ⟶ B) ⟶ A ⟶ C :=
  fun hA hB hC =>
    .lam (Typ.Wf.arr hB hC) (.lam (Typ.Wf.arr hA hB) (.lam hA (.app (.var rfl) (.app (.var rfl) (.var rfl)))))

/-- The body of a `λ` that every substitution leaves alone is left alone under it. -/
lemma Term.lam_subs_body {F : Term} : (∀ γ i, (Term.lam F).subs γ i = Term.lam F) →
    ∀ γ i, F.subs γ (i + 1) = F :=
  fun h γ i => by simpa [Term.subs] using h γ i

/-- `compFn f g x` computes what `f (g x)` does: the same evaluations, in the same order. -/
lemma Eval.compFn {f g x : Term} {C ε ε'} {v : MVal} : ⊩{ε} app f (app g x) ⦂ C →
    (app f (app g x), ε) ⇓ (v, ε') → (app (app (app Term.compFn f) g) x, ε) ⇓ (v, ε') := by
  intro T R
  cases R with
  | value V => cases V
  | @app _ _ F _ _ _ _ _ _ Rf Rgx Rb =>
  cases Rgx with
  | value V => cases V
  | @app _ _ G _ _ _ _ _ _ Rg Rx Rc =>
  cases T.term with | app Tf Tgx =>
  cases Tgx with | app Tg _ =>
  have UF := Eval.preserve ⟨Tf, T.env⟩ Rf
  have UG := Eval.preserve (EvalType.Eval_aux' UF Rf ⟨Tg, T.env⟩) Rg
  have eF := Term.lam_subs_body fun γ i => UF.term.closed (γ := γ) (i := i)
  have eG := Term.lam_subs_body fun γ i => UG.term.closed (γ := γ) (i := i)
  refine .app (s' := app (Term.lam F) (app (Term.lam G) (Term.var 0)))
    (.app (s' := Term.lam (app (Term.lam F) (app (Term.var 1) (Term.var 0))))
      (.app (.value IsMValue.lam) Rf ?_) Rg ?_) Rx ?_
  · simp only [Term.sub, Term.subs]
    exact .value IsMValue.lam
  · simp only [Term.sub, Term.subs, eF]
    exact .value IsMValue.lam
  · simp only [Term.sub, Term.subs, eF, eG]
    exact .app (.value IsMValue.lam) (.app (.value IsMValue.lam) (.value (Subtype.property _)) Rc) Rb

/-- `delay (λ f g x . f (g x)) ⊛ u ⊛ v ⊛ w` against `u ⊛ (v ⊛ w)`: both evaluate `u`, `v`,
`w` now and their delayed computations later, each in that order. -/
theorem LogEq.appA_comp {Δ Γ i A B C u v w} : A.Closed → B.Closed → C.Closed → Ctx.Closed Γ →
    Γ ⊢[Δ] u ⦂ Ⓐ (B ⟶ C) → Γ ⊢[Δ] v ⦂ Ⓐ (A ⟶ B) → Γ ⊢[Δ] w ⦂ Ⓐ A →
    LogEq Δ Γ i (appA (appA (appA (Term.delay Term.compFn) u) v) w) (appA u (appA v w)) (Ⓐ C) := by
  intro hA hB hC hΓ Tu Tv Tw
  intro j hj W hW hΔ γ₁ γ₂ Cr
  have hR := CRel.substRel hΓ
  obtain ⟨_, _, W₁, _, _, W₂, Ru₁, Ru₂, Rv₁, Rv₂, X₂, Vu, Vv⟩ :=
    (reflexivity j Tu hΓ).run₂ hR (reflexivity j Tv hΓ) le_rfl hW hΔ Cr
  obtain ⟨_, _, W₃, Rw₁, Rw₂, X₃, Vw⟩ :=
    (reflexivity j Tw hΓ).run le_rfl X₂.wf (hΔ.mono X₂.toLe) (hR.mono Cr X₂)
  obtain ⟨f₁, f₂, rfl, rfl, -⟩ := Vu.delayA_wf
  obtain ⟨g₁, g₂, rfl, rfl, -⟩ := Vv.delayA_wf
  obtain ⟨x₁, x₂, rfl, rfl, -⟩ := Vw.delayA_wf
  have V := VRel.appA (Vu.mono X₃.toLe) (VRel.appA (Vv.mono X₃.toLe) Vw)
  obtain ⟨Tf₁, -⟩ := (Vu.mono X₃.toLe).delayA_typed
  obtain ⟨Tg₁, -⟩ := (Vv.mono X₃.toLe).delayA_typed
  obtain ⟨Tx₁, -⟩ := Vw.delayA_typed
  simp only [Term.subs]
  exact TRel.intro (.appA (.appA (.appA (.value IsMValue.delay) Ru₁) Rv₁) Rw₁)
    (.appA Ru₂ (.appA Rv₂ Rw₂)) (X₂.trans X₃)
    (VRel.delayA_expand V (.app (.app (.app (HasType.compFn hA hB hC) Tf₁) Tg₁) Tx₁)
      V.delayA_typed.2 Eval.compFn fun _ R => R)

/-- `u ⊛ delay y` against `delay (λ f . f y) ⊛ u`: both evaluate `u` now, and later `u`'s
delayed computation, then `y`. -/
theorem LogEq.appA_interchange {Δ Γ i A B u y} : A.Closed → B.Closed → Ctx.Closed Γ →
    Γ ⊢[Δ] u ⦂ Ⓐ (A ⟶ B) → Γ ⊢[Δ] y ⦂ A →
    LogEq Δ Γ i (appA u (Term.delay y))
      (appA (Term.delay (Term.lam (app (Term.var 0) (y.shift 0)))) u) (Ⓐ B) := by
  intro hA hB hΓ Tu Ty
  intro j hj W hW hΔ γ₁ γ₂ Cr
  obtain ⟨_, _, W₁, R₁, R₂, X₁, Vu⟩ := run_refl Tu hΓ hW hΔ Cr
  obtain ⟨_, _, Vy⟩ := delay_rel (.delay Ty) hΓ hW hΔ Cr
  obtain ⟨f₁, f₂, rfl, rfl, -⟩ := Vu.delayA_wf
  have V := VRel.appA Vu (Vy.mono X₁.toLe)
  have Ty₂ := Cr.subsR hΓ hΔ Ty
  obtain ⟨-, Tf₂⟩ := Vu.delayA_typed
  have hs : (appA (Term.delay (Term.lam (app (Term.var 0) (y.shift 0)))) u).subs γ₂ 0 =
      appA (Term.delay (Term.lam (app (Term.var 0) (y.subs γ₂ 0)))) (u.subs γ₂ 0) := by
    simp only [Term.subs]
    rw [Term.subs_shift Cr.closedR, Ty₂.closedAt.shift_eq (Nat.zero_le _)]
    simp
  rw [hs]
  simp only [Term.subs]
  refine TRel.intro (.appA R₁ (.value IsMValue.delay)) (.appA (.value IsMValue.delay) R₂) X₁
    (VRel.delayA_expand V V.delayA_typed.1
      (.app (.lam (Typ.Wf.arr hA hB) (.app (.var rfl) (Vy.mono X₁.toLe).delayA_typed.2.weaken_closed)) Tf₂)
      (fun _ R => R) fun T R => ?_)
  cases R with
  | value V => cases V
  | app Rf Ry Rb =>
  cases T.term with | app _ Ty' =>
  refine .app (.value IsMValue.lam) Rf ?_
  simp only [Term.sub, Term.subs, Ty'.closed]
  exact .app (.value IsMValue.lam) Ry Rb

/-- `delay (λ _ . t) ⊛ a` against `delay t`: what the left's `a` computes later is its
own, and `t` is computed after it. -/
lemma VRel.appA_const {A B : Typ} : A.Closed →
    ∀ {i W} {a₁ a₂ t₁ t₂ : Term},
      VRel i (Ⓐ A) W (MVal.delay a₁) (MVal.delay a₂) →
      VRel i (Ⓐ B) W (MVal.delay t₁) (MVal.delay t₂) →
      VRel i (Ⓐ B) W (MVal.delay (app (Term.lam t₁) a₁)) (MVal.delay t₂) := by
  intro hA i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
      intro W a₁ a₂ t₁ t₂ Va Vt
      obtain ⟨Ta₁, -⟩ := Va.delayA_typed
      obtain ⟨Tt₁, Tt₂⟩ := Vt.delayA_typed
      refine VRel.delayA_def.mpr ⟨_, _, rfl, rfl,
        .app (.lam hA Tt₁.weaken_closed) Ta₁, Tt₂,
        fun j hj τ W' T => ⟨?_, ih j hj (Va.delayA_obl hj τ W' T).2 (Vt.delayA_obl hj τ W' T).2⟩⟩
      obtain ⟨ha, Ta₁', -⟩ := Va.delayA_obl_typed hj T
      obtain ⟨r₁, -, Wa, Ra₁, -, -, -⟩ := ha.elim
      have XP : World.Ext j W' (W'.onlyL Wa.ε₁) := World.Ext.onlyL T.wf Ta₁' Ra₁
      have T' : Tick j W τ (W'.onlyL Wa.ε₁) := T.ext XP Ra₁.extend .done
      obtain ⟨v₁, v₂, Wt, Rt₁, Rt₂, Xt, Vv⟩ := (Vt.delayA_obl hj τ _ T').1.elim
      refine TRel.intro (.app (.value IsMValue.lam) Ra₁ ?_) Rt₂ (XP.trans Xt) Vv
      rw [Term.sub, Tt₁.closed]
      exact Rt₁

/-- `delay (λ _ . t) ⊛ a = delay t`, for a variable `a`. -/
theorem LogEq.appA_const {Δ Γ i A B a t} : A.Closed → Ctx.Closed Γ → Γ ⊢[Δ] Term.var a ⦂ Ⓐ A →
    Γ ⊢[Δ] t ⦂ B →
    LogEq Δ Γ i (appA (Term.delay (Term.lam (t.shift 0))) (Term.var a)) (Term.delay t) (Ⓐ B) := by
  intro hA hΓ Ta Tt
  intro j hj W hW hΔ γ₁ γ₂ Cr
  obtain ⟨p₁, p₂, Va⟩ := var_rel Ta hΓ hW hΔ Cr
  obtain ⟨_, _, Vt⟩ := delay_rel (.delay Tt) hΓ hW hΔ Cr
  obtain ⟨a₁, a₂, e₁, -, -⟩ := Va.delayA_wf
  have h₁ : (Term.var a).subs γ₁ 0 = Term.delay a₁ := congrArg Subtype.val e₁
  have hs : (appA (Term.delay (Term.lam (t.shift 0))) (Term.var a)).subs γ₁ 0 =
      appA (Term.delay (Term.lam (t.subs γ₁ 0))) (Term.delay a₁) := by
    show appA ((Term.delay (Term.lam (t.shift 0))).subs γ₁ 0) ((Term.var a).subs γ₁ 0) = _
    rw [h₁]
    simp only [Term.subs]
    rw [Term.subs_shift Cr.closedL, (Cr.subsL hΓ hΔ Tt).closedAt.shift_eq (Nat.zero_le _)]
  rw [hs]
  obtain ⟨-, a₂', -, e₂, -⟩ := Va.delayA_wf
  rw [e₁, e₂] at Va
  exact TRel.intro (W' := W) (.appA (.value IsMValue.delay) (.value IsMValue.delay))
    (.value IsMValue.delay) (World.ExtW.refl hW) (VRel.appA_const hA Va Vt)

/-- `λ x y . (x, y)` and `λ y x . (x, y)`, the functions of `appA_swap`. -/
abbrev Term.pairFn : Term := Term.lam (Term.lam (Term.pair (Term.var 1) (Term.var 0)))

abbrev Term.pairFnSwap : Term := Term.lam (Term.lam (Term.pair (Term.var 0) (Term.var 1)))

/-- `delay (λ x y . (x, y)) ⊛ a ⊛ b` against `delay (λ y x . (x, y)) ⊛ b ⊛ a`: later the
left computes `a` first and the right `b` first. -/
lemma VRel.appA_swap {A B : Typ} : A.Closed → B.Closed →
    ∀ {i W} {a₁ a₂ b₁ b₂ : Term},
      VRel i (Ⓐ A) W (MVal.delay a₁) (MVal.delay a₂) →
      VRel i (Ⓐ B) W (MVal.delay b₁) (MVal.delay b₂) →
      VRel i (Ⓐ (A ⨂ B)) W (MVal.delay (app (app Term.pairFn a₁) b₁))
        (MVal.delay (app (app Term.pairFnSwap b₂) a₂)) := by
  intro hA hB i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
      intro W a₁ a₂ b₁ b₂ Va Vb
      obtain ⟨Ta₁, Ta₂⟩ := Va.delayA_typed
      obtain ⟨Tb₁, Tb₂⟩ := Vb.delayA_typed
      refine VRel.delayA_def.mpr ⟨_, _, rfl, rfl,
        .app (.app (.lam hA (.lam hB (.pair (.var rfl) (.var rfl)))) Ta₁) Tb₁,
        .app (.app (.lam hB (.lam hA (.pair (.var rfl) (.var rfl)))) Tb₂) Ta₂,
        fun j hj τ P T => ⟨?_, ih j hj (Va.delayA_obl hj τ P T).2 (Vb.delayA_obl hj τ P T).2⟩⟩
      -- the right computes `b` first, alone
      obtain ⟨hb₀, -, Tb₂₀⟩ := Vb.delayA_obl_typed hj T
      obtain ⟨-, rb₂, Wb₀, -, Rb₂, -, -⟩ := hb₀.elim
      have XP₁ : World.Ext j P (P.onlyR Wb₀.ε₂) := World.Ext.onlyR T.wf Tb₂₀ Rb₂
      have T₂ : Tick j W τ (P.onlyR Wb₀.ε₂) := T.ext XP₁ .done Rb₂.extend
      obtain ⟨ra₁, ra₂, WA, Ra₁, Ra₂, XA, VA⟩ := (Va.delayA_obl hj τ _ T₂).1.elim
      -- the left computes `a` first, alone
      obtain ⟨-, Ta₁₀, -⟩ := Va.delayA_obl_typed hj T
      have XP₂ : World.Ext j P (P.onlyL WA.ε₁) := World.Ext.onlyL T.wf Ta₁₀ Ra₁
      have T₃ : Tick j W τ (P.onlyL WA.ε₁) := T.ext XP₂ Ra₁.extend .done
      obtain ⟨rb₁, rb₂', WB, Rb₁, Rb₂', XB, VB⟩ := (Vb.delayA_obl hj τ _ T₃).1.elim
      obtain ⟨rfl, hε⟩ := Prod.mk.inj (Eval.determ Rb₂ Rb₂')
      obtain ⟨J, eJ₁, eJ₂, hAJ, hBJ, XJ⟩ :=
        World.Ext.cross (P := P) (A := WA) (B := WB) (by rw [← hε]; exact XA) XB
      have ca₁ := (VRel.typed hA VA).1.closed (γ := [rb₁.val]) (i := 0)
      have cb₂ := (VRel.typed hB VB).2.closed (γ := [ra₂.val]) (i := 0)
      refine TRel.intro (v₁ := MVal.pair ra₁ rb₁) (v₂ := MVal.pair ra₂ rb₂) ?_ ?_ XJ
        (VRel.pair (VA.mono hAJ) (VB.mono hBJ))
      · rw [eJ₁]
        refine .app (.app (.value IsMValue.lam) Ra₁ (.value IsMValue.lam)) Rb₁ ?_
        simp [Term.sub, Term.subs, ca₁]
        exact .pair (.value ra₁.property) (.value rb₁.property)
      · rw [eJ₂, ← hε] at *
        refine .app (.app (.value IsMValue.lam) Rb₂ (.value IsMValue.lam)) Ra₂ ?_
        simp [Term.sub, Term.subs, cb₂]
        exact .pair (.value ra₂.property) (.value rb₂.property)

/-- `delay (λ x y . (x, y)) ⊛ a ⊛ b = delay (λ y x . (x, y)) ⊛ b ⊛ a`, for variables
`a`, `b`. -/
theorem LogEq.appA_swap {Δ Γ i A B a b} : A.Closed → B.Closed → Ctx.Closed Γ →
    Γ ⊢[Δ] Term.var a ⦂ Ⓐ A → Γ ⊢[Δ] Term.var b ⦂ Ⓐ B →
    LogEq Δ Γ i (appA (appA (Term.delay Term.pairFn) (Term.var a)) (Term.var b))
      (appA (appA (Term.delay Term.pairFnSwap) (Term.var b)) (Term.var a)) (Ⓐ (A ⨂ B)) := by
  intro hA hB hΓ Ta Tb
  intro j hj W hW hΔ γ₁ γ₂ Cr
  obtain ⟨p₁, p₂, Va⟩ := var_rel Ta hΓ hW hΔ Cr
  obtain ⟨q₁, q₂, Vb⟩ := var_rel Tb hΓ hW hΔ Cr
  obtain ⟨a₁, a₂, ea₁, ea₂, -⟩ := Va.delayA_wf
  obtain ⟨b₁, b₂, eb₁, eb₂, -⟩ := Vb.delayA_wf
  have ha₁ : (Term.var a).subs γ₁ 0 = Term.delay a₁ := congrArg Subtype.val ea₁
  have ha₂ : (Term.var a).subs γ₂ 0 = Term.delay a₂ := congrArg Subtype.val ea₂
  have hb₁ : (Term.var b).subs γ₁ 0 = Term.delay b₁ := congrArg Subtype.val eb₁
  have hb₂ : (Term.var b).subs γ₂ 0 = Term.delay b₂ := congrArg Subtype.val eb₂
  rw [ea₁, ea₂] at Va
  rw [eb₁, eb₂] at Vb
  simp only [Term.subs] at ha₁ ha₂ hb₁ hb₂ ⊢
  rw [ha₁, ha₂, hb₁, hb₂]
  exact TRel.intro (W' := W)
    (.appA (.appA (.value IsMValue.delay) (.value IsMValue.delay)) (.value IsMValue.delay))
    (.appA (.appA (.value IsMValue.delay) (.value IsMValue.delay)) (.value IsMValue.delay))
    (World.ExtW.refl hW) (VRel.appA_swap hA hB Va Vb)

---------------------------------
-- η for sums                  --
---------------------------------

/-- η for sums at an instance `t[x/0]` of a variable `x`. -/
private theorem LogEq.sum_eta_inst {Δ Γ i A₁ A₂ B t x} : A₁.Closed → A₂.Closed → Ctx.Closed Γ →
    (A₁ ⨁ A₂ :: Γ) ⊢[Δ] t ⦂ B → Γ ⊢[Δ] Term.var x ⦂ A₁ ⨁ A₂ →
    LogEq Δ Γ i (t.inst 0 (Term.var x)) (Term.case (Term.var x)
      ((t.shift 1).inst 0 (in1 (Term.var 0))) ((t.shift 1).inst 0 (in2 (Term.var 0)))) B := by
  intro hA₁ hA₂ hΓ Tt Tv
  intro j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨p₁, p₂, Vv⟩ := var_rel Tv hΓ hW hΔ C
  generalize Term.var x = v at Tv p₁ p₂ Vv ⊢
  obtain ⟨r₁, r₂, W', R₁, R₂, X, Vr⟩ :=
    (reflexivity i Tt (hΓ.cons (.sum hA₁ hA₂)) j hj W hW hΔ _ _ (.cons Vv C)).elim
  have hct₂ : t.ClosedAt (γ₂.length + 1) := by simpa [C.lengthR] using Tt.closedAt
  rw [C.inst_subsL hΓ hΔ Tt Tv]
  refine TRel.intro R₁ ?_ X Vr
  simp only [Term.subs]
  have hv₂ := (C.subsR hΓ hΔ Tv).closedAt
  rcases VRel.sum_def.mp Vv with ⟨a₁, a₂, -, e₂, Va⟩ | ⟨b₁, b₂, -, e₂, Vb⟩
  · have h₂ : v.subs γ₂ 0 = Term.in1 a₂.val := congrArg Subtype.val e₂
    rw [h₂] at R₂ hv₂ ⊢
    refine .case1 (u := a₂) (.value (IsMValue.in1 a₂.property)) ?_
    rw [Nat.zero_add, Term.sum_eta_branch (inj := Term.in1) (a := a₂.val) (fun _ _ _ => rfl) C.closedR hv₂ hv₂
      hct₂]
    exact R₂
  · have h₂ : v.subs γ₂ 0 = Term.in2 b₂.val := congrArg Subtype.val e₂
    rw [h₂] at R₂ hv₂ ⊢
    refine .case2 (u := b₂) (.value (IsMValue.in2 b₂.property)) ?_
    rw [Nat.zero_add, Term.sum_eta_branch (inj := Term.in2) (a := b₂.val) (fun _ _ _ => rfl) C.closedR hv₂ hv₂
      hct₂]
    exact R₂

/-- **η for sums**, case analysis on variable 0. -/
theorem LogEq.sum_eta {Δ Γ i A₁ A₂ B t} : A₁.Closed → A₂.Closed → Ctx.Closed (A₁ ⨁ A₂ :: Γ) →
    (A₁ ⨁ A₂ :: Γ) ⊢[Δ] t ⦂ B →
    LogEq Δ (A₁ ⨁ A₂ :: Γ) i t (Term.case (Term.var 0)
      (((t.shift 1).shift 1).inst 0 (in1 (Term.var 0)))
      (((t.shift 1).shift 1).inst 0 (in2 (Term.var 0)))) B := by
  intro hA₁ hA₂ hΓ Tt
  simpa using LogEq.sum_eta_inst (i := i) (x := 0) hA₁ hA₂ hΓ
    (HasType.shift (Γ₁ := [A₁ ⨁ A₂]) Tt) (.var rfl)

-----------------------------------
-- Naturality of `select`        --
-----------------------------------

/-- `select (delay g ⧁ a) (delay h ⧁ b)` against `delay (selMap g h) ⧁ select a b`.
When both tick, the left applies `g` before `b` advances and the right after;
the results join (`World.Ext.cross`). -/
lemma VRel.select_appE {A B A' B' : Typ} : A.Closed → B.Closed → A'.Closed → B'.Closed →
    ∀ {j W} {g₁ g₂ h₁ h₂ : Term} {a₁ a₂ b₁ b₂ : MVal},
      VRel j (Ⓐ (A ⟶ A')) W (MVal.delay g₁) (MVal.delay g₂) →
      VRel j (Ⓐ (B ⟶ B')) W (MVal.delay h₁) (MVal.delay h₂) →
      VRel j (Ⓔ A) W a₁ a₂ → VRel j (Ⓔ B) W b₁ b₂ →
      VRel j (Ⓔ ((A' ⨁ B') ⨁ (A' ⨂ B'))) W
        (((MVal.delay g₁).appE a₁).select ((MVal.delay h₁).appE b₁))
        ((MVal.delay (Term.selMap g₂ h₂)).appE (a₂.select b₂)) := by
  intro hA hB hA' hB'
  intro j
  induction j using Nat.strong_induction_on with
  | _ n ih =>
      intro W g₁ g₂ h₁ h₂ a₁ a₂ b₁ b₂ Vg Vh Va Vb
      obtain ⟨Tg₁, Tg₂⟩ := Vg.delayA_typed
      obtain ⟨Th₁, Th₂⟩ := Vh.delayA_typed
      obtain ⟨Ta₁, Ta₂⟩ := Va.delayE_wf
      obtain ⟨Tb₁, Tb₂⟩ := Vb.delayE_wf
      have hg₂ : g₂.Closed := Tg₂.closedAt
      have hh₂ : h₂.Closed := Th₂.closedAt
      refine VRel.delayE_def.mpr
        ⟨.select hA' hB' (.appE (.delay Tg₁) Ta₁) (.appE (.delay Th₁) Tb₁),
         .appE (.delay (HasType.selMap hA hB hA' hB' Tg₂ Th₂)) (.select hA hB Ta₂ Tb₂),
         fun j hj τ W' T => ?_⟩
      obtain ⟨aga, -, persa⟩ := Va.delayE_obl hj τ W' T
      obtain ⟨agb, -, persb⟩ := Vb.delayE_obl hj τ W' T
      refine ⟨by simp only [MVal.tickedOn_select, MVal.tickedOn_appE, aga, agb],
        fun e₁ e₂ hτ htk => ?_,
        ih j hj (Vg.delayA_obl hj τ W' T).2 (Vh.delayA_obl hj τ W' T).2 persa persb⟩
      subst hτ
      simp only [TickEv.ev₁, TickEv.ev₂, MVal.tickedOn_some, MVal.ticked] at aga agb
      simp only [MVal.ticked_select, MVal.appE, MVal.delay, Term.ticked] at htk
      obtain ⟨Tb₁', Tb₂'⟩ := persb.delayE_wf
      cases hta : a₁.val.ticked W'.ε₁.now e₁.chan <;> cases htb : b₁.val.ticked W'.ε₁.now e₁.chan
      · simp [hta, htb] at htk
      · -- only `b` ticks
        obtain ⟨b₁', b₂', W₁, B₁, B₂, Vb', T₁, hle₁⟩ := Vb.delayE_adv hj T htb
        obtain ⟨d₁, d₂, W₂, RH₁, RH₂, X₁, Vd⟩ := VRel.app_delayed (Vh.delayA_obl hj _ _ T₁).1 Vb'
        refine ⟨_, _, W₂, hle₁.trans X₁,
          .select2 (by simpa using htb)
            (by simp [hta]) (.appE B₁ RH₁),
          .appE (.select2 (by simpa [← agb] using htb) (by simp [← aga, hta]) B₂)
            (Eval.selMap_right hg₂ hh₂ RH₂), ?_⟩
        exact VRel.in1 (VRel.in2 Vd)
      · -- only `a` ticks
        obtain ⟨a₁', a₂', W₁, A₁, A₂, Va', T₁, hle₁⟩ := Va.delayE_adv hj T hta
        obtain ⟨c₁, c₂, W₂, RG₁, RG₂, X₁, Vc⟩ := VRel.app_delayed (Vg.delayA_obl_typed hj T₁).1 Va'
        refine ⟨_, _, W₂, hle₁.trans X₁,
          .select1 (by simpa using hta)
            (by simp [htb]) (.appE A₁ RG₁),
          .appE (.select1 (by simpa [← aga] using hta) (by simp [← agb, htb]) A₂)
            (Eval.selMap_left hg₂ hh₂ RG₂), ?_⟩
        exact VRel.in1 (VRel.in1 Vc)
      · -- both tick: `a` advances first, on both sides, …
        obtain ⟨a₁', a₂', W₁, A₁, A₂, Va', T₁, hle₁⟩ := Va.delayE_adv hj T hta
        obtain ⟨Ta₁', Ta₂'⟩ := Va'.typed hA
        -- … the right machine advances `b` there, alone …
        obtain ⟨-, advb₁, persb₁⟩ := Vb.delayE_obl hj _ W₁ T₁
        obtain ⟨Tb₁₁, Tb₂₁⟩ := persb₁.delayE_wf
        have htb₁ : b₁.val.ticked W₁.ε₁.now e₁.chan = true :=
          (HasType.ticked_Sub Tb₁' hle₁.now₁).symm.trans htb
        obtain ⟨-, b₂z, Wbz, -, -, B₂z, -⟩ := advb₁ e₁ e₂ rfl htb₁
        have XP₁ : World.Ext j W₁ (W₁.onlyR Wbz.ε₂) :=
          World.Ext.advR T₁.wf (T₁.wf₂ rfl) Tb₂₁ B₂z
        have TP : Tick j W (.both e₁ e₂) (W₁.onlyR Wbz.ε₂) := T₁.ext XP₁ .done B₂z.extend
        -- … both apply `g`: the left in `W₁`, the right after `b` has advanced …
        obtain ⟨c₁, c₂, Wg, RG₁, RG₂, XG, Vc⟩ :=
          VRel.app_delayed (Vg.delayA_obl_typed hj TP).1 (Va'.mono XP₁.toLe)
        -- … then `b` advances, on the left after `g`, on the right after `a` …
        have XP₂ : World.Ext j W₁ (W₁.onlyL Wg.ε₁) :=
          World.Ext.onlyL T₁.wf (.app (Vg.delayA_obl_typed hj T₁).2.1 Ta₁') RG₁
        have T₂ : Tick j W (.both e₁ e₂) (W₁.onlyL Wg.ε₁) := T₁.ext XP₂ RG₁.extend .done
        obtain ⟨-, advb', -⟩ := Vb.delayE_obl hj _ _ T₂
        have htb' : b₁.val.ticked (W₁.onlyL Wg.ε₁).ε₁.now e₁.chan = true :=
          (HasType.ticked_Sub Tb₁₁ XP₂.now₁).symm.trans htb₁
        obtain ⟨b₁', b₂', Wb, Xb, B₁, B₂, Vb'⟩ := advb' e₁ e₂ rfl htb'
        have d := Adv.determ B₂z B₂
        simp only [Prod.mk.injEq] at d
        obtain ⟨rfl, hε⟩ := d
        -- … the two results join …
        obtain ⟨J, eJ₁, eJ₂, hgJ, hbJ, XJ⟩ :=
          World.Ext.cross (P := W₁) (A := Wg) (B := Wb) (by rw [← hε]; exact XG) Xb
        have RG₂' : (Term.app g₂ a₂'.val, Wb.ε₂) ⇓ (c₂, Wg.ε₂) := by
          have h : (Term.app g₂ a₂'.val, Wbz.ε₂) ⇓ (c₂, Wg.ε₂) := RG₂
          rwa [hε] at h
        have TJ : Tick j W (.both e₁ e₂) J :=
          T₁.ext XJ (by rw [eJ₁]; exact RG₁.extend.trans B₁.extend)
            (by rw [eJ₂]; exact (B₂.extend : Extend W₁.ε₂ Wb.ε₂).trans RG₂'.extend)
        -- … and both apply `h`, the left after `b` advanced, the right after `g`
        obtain ⟨d₁, d₂, W₄, RH₁, RH₂, X₄, Vd⟩ := VRel.app_delayed (Vh.delayA_obl hj _ _ TJ).1 (Vb'.mono hbJ)
        rw [eJ₁] at RH₁
        rw [eJ₂] at RH₂
        have advL : (((MVal.delay g₁).appE a₁).select ((MVal.delay h₁).appE b₁), W'.ε₁) [e₁]⇘
            (MVal.in2 (MVal.pair c₁ d₁), W₄.ε₁) :=
          .select3 (by simpa using hta)
            (by simpa using htb)
            (.appE A₁ RG₁) (.appE B₁ RH₁)
        have advR : ((MVal.delay (Term.selMap g₂ h₂)).appE (a₂.select b₂), W'.ε₂) [e₂]⇘
            (MVal.in2 (MVal.pair c₂ d₂), W₄.ε₂) :=
          .appE (.select3 (by simpa [← aga] using hta) (by simpa [← agb] using htb) A₂ B₂)
            (Eval.selMap_both hg₂ hh₂ RG₂' RH₂)
        exact ⟨_, _, W₄, hle₁.trans (XJ.trans X₄), advL, advR,
          VRel.in2 (VRel.pair (Vc.mono (hgJ.trans X₄.toLe)) Vd)⟩

/-- **Naturality of `select`.** -/
theorem LogEq.select_appE {Δ Γ i A B A' B' g h a b} (hA : A.Closed) (hB : B.Closed)
    (hA' : A'.Closed) (hB' : B'.Closed) (hΓ : Ctx.Closed Γ) (Tg : Γ ⊢[Δ] g ⦂ A ⟶ A')
    (Th : Γ ⊢[Δ] h ⦂ B ⟶ B') (Ta : Γ ⊢[Δ] a ⦂ Ⓔ A) (Tb : Γ ⊢[Δ] b ⦂ Ⓔ B) :
    LogEq Δ Γ i (select (appE (Term.delay g) a) (appE (Term.delay h) b))
      (appE (Term.delay (Term.selMap g h)) (select a b)) (Ⓔ ((A' ⨁ B') ⨁ (A' ⨂ B'))) := by
  intro j hj W hW hΔ γ₁ γ₂ Cr
  obtain ⟨_, _, Vg⟩ := delay_rel (.delay Tg) hΓ hW hΔ Cr
  obtain ⟨_, _, Vh⟩ := delay_rel (.delay Th) hΓ hW hΔ Cr
  obtain ⟨a₁, a₂, W₁, Ra₁, Ra₂, X₁, Va⟩ := run_refl Ta hΓ hW hΔ Cr
  obtain ⟨b₁, b₂, W₂, Rb₁, Rb₂, X₂, Vb⟩ :=
    run_refl Tb hΓ X₁.wf (hΔ.mono X₁.toLe) (Cr.mono X₁.toLe)
  have hs : (appE (Term.delay (Term.selMap g h)) (select a b)).subs γ₂ 0 =
      appE (Term.delay (Term.selMap (g.subs γ₂ 0) (h.subs γ₂ 0)))
        (select (a.subs γ₂ 0) (b.subs γ₂ 0)) := by
    simp only [Term.subs, Term.selMap_subs Cr.closedR]
  rw [hs]
  have hle := X₁.toLe.trans X₂.toLe
  exact TRel.intro (.select (.appE (.value IsMValue.delay) Ra₁) (.appE (.value IsMValue.delay) Rb₁))
    (.appE (.value IsMValue.delay) (.select Ra₂ Rb₂)) (X₁.trans X₂)
    (VRel.select_appE hA hB hA' hB' (Vg.mono hle) (Vh.mono hle) (Va.mono X₂.toLe) Vb)

end Equality
