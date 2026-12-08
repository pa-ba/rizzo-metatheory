import Rizzo.Equality.Reflexivity
import Rizzo.Equality.Theory

/-!
Operational interchangeability: `Conv Γ s t` says that under every closing
substitution by machine values, in every environment, `s` and `t` evaluate to the same
value and environment. It proves computation rules valid without the logical relation,
by reflexivity for the common result.
-/

open Term

namespace Equality

/-- A closing substitution: closed machine values, one per variable of `Γ`. -/
structure Closing (Γ : Ctx) (γ : List Term) : Prop where
  length : γ.length = Γ.length
  value : ∀ u ∈ γ, IsMValue u
  closed : ∀ u ∈ γ, u.Closed

/-- `s` and `t` are *operationally interchangeable* in `Γ`. -/
def Conv (Γ : Ctx) (s t : Term) : Prop :=
  ∀ γ, Closing Γ γ → ∀ (ε : Env) (v : MVal) (ε' : Env),
    ((s.subs γ 0, ε) ⇓ (v, ε') ↔ (t.subs γ 0, ε) ⇓ (v, ε'))

-----------------------------------
-- The rules `Conv` accounts for --
-----------------------------------

/-- Unfolding a `fix`: the machine's `Eval.fix`, transported along `Term.inst_subs`. -/
theorem Conv.fix_unfold {Γ : Ctx} {t : Term} : t.ClosedAt (Γ.length + 1) →
    Conv Γ (Term.fix t) (t.inst 0 (Term.delay (Term.fix t))) := by
  intro ht
  intro γ hγ ε v ε'
  have hct : t.ClosedAt (0 + γ.length + 1) := by
    rw [hγ.length]; exact ht.mono (by omega)
  have hu' : (Term.delay (Term.fix (t.subs γ 1))).Closed :=
    Term.ClosedAt.subs (t := t) hγ.closed (i := 1) (by rw [hγ.length]; exact ht.mono (by omega))
  have key : (t.inst 0 (Term.delay (Term.fix t))).subs γ 0
      = (t.subs γ 1).subs [Term.delay (Term.fix (t.subs γ 1))] 0 := by
    rw [Term.inst_subs hγ.closed hu' hct rfl, Term.subs_subs_closed hγ.closed]
  rw [key]
  constructor
  · intro R
    cases R with
    | value V => cases V
    | fix R' => exact R'
  · intro R; exact Eval.fix R

/-- `delay s ⊛ delay t` and `delay (s t)` give the same value in the same environment. -/
theorem Conv.appA_delay {Γ s t} :
    Conv Γ (appA (Term.delay s) (Term.delay t)) (Term.delay (app s t)) := by
  intro γ hγ ε v ε'
  constructor
  · intro R
    cases R with
    | value V => cases V
    | appA R₁ R₂ =>
        obtain ⟨e₁, rfl⟩ := Eval.IsValue_rfl IsMValue.delay R₁
        obtain ⟨e₂, rfl⟩ := Eval.IsValue_rfl IsMValue.delay R₂
        injection e₁ with e₁
        injection e₂ with e₂
        subst e₁; subst e₂
        exact Eval.value IsMValue.delay
  · intro R
    cases R with
    | value V => exact Eval.appA (Eval.value IsMValue.delay) (Eval.value IsMValue.delay)

end Equality

/-- A substituted variable evaluates only if it is a machine value: a variable the
substitution does not reach is stuck. -/
lemma Term.var_subs_eval_isMValue {x} {γ : List Term} (hγ : ∀ u ∈ γ, IsMValue u) {ε} {w : MVal}
    {ε'} : ((Term.var x).subs γ 0, ε) ⇓ (w, ε') → IsMValue ((Term.var x).subs γ 0) := by
  intro R
  by_cases h : x < γ.length
  · have e : (Term.var x).subs γ 0 = γ[x] := by simp [Term.subs, h]
    rw [e]; exact hγ _ (List.getElem_mem h)
  · have e : (Term.var x).subs γ 0 = Term.var x := by simp [Term.subs, h]
    rw [e] at R; cases R with | value V => cases V

namespace Equality

/-- `let x = a :: d in let h = head x in c` and `let x = a :: d in let h = a in c`, for
a variable `a`: `head x` reads back `a`'s value, which is `a` itself. -/
theorem Conv.head_let {Γ : Ctx} {A x c d} : (Term.var x).ClosedAt Γ.length →
    Conv Γ (app (lam (app (lam c) (head x₀))) (sig A (Term.var x) d))
      (app (lam (app (lam c) (Term.var (x + 1)))) (sig A (Term.var x) d)) := by
  intro ha
  show Conv Γ _ (app (lam (app (lam c) ((Term.var x).shift 0))) (sig A (Term.var x) d))
  intro γ hγ ε v ε'
  have hP : ∀ {ε w ε'}, ((Term.var x).subs γ 0, ε) ⇓ (w, ε') →
      IsMValue ((Term.var x).subs γ 0) := Term.var_subs_eval_isMValue hγ.value
  generalize Term.var x = a at ha hP ⊢
  have ha' : (a.subs γ 0).Closed :=
    Term.ClosedAt.subs (t := a) hγ.closed (i := 0) (by rw [hγ.length]; simpa using ha)
  have e : (a.shift 0).subs γ 1 = a.subs γ 0 := by
    rw [Term.subs_shift hγ.closed, ha'.shift]
  simp only [Term.subs, e, show (0 : Nat) < 1 from Nat.one_pos, dite_true]
  constructor
  · intro R
    obtain ⟨_, _, R₂, R₃⟩ := Eval.app_lam_inv R
    cases R₂ with
    | value V => cases V
    | sig Ra Rd =>
      obtain ⟨ea, rfl⟩ := Eval.IsValue_rfl (hP Ra) Ra
      refine .app (.value IsMValue.lam) (.sig Ra Rd) ?_
      simp only [Term.sub, Term.subs] at R₃ ⊢
      obtain ⟨_, _, R₅, R₆⟩ := Eval.app_lam_inv R₃
      cases R₅ with
      | value V => cases V
      | head R₇ L =>
        obtain ⟨e₇, rfl⟩ := Eval.IsValue_rfl IsMValue.loc R₇
        injection e₇ with e₇
        subst e₇
        rw [Option.mem_def.mp (Store.lookup_insert _ _ _ _)] at L
        cases L
        refine .app (.value IsMValue.lam) ?_ R₆
        rw [ha'.subs, ← ea]
        exact .value (Subtype.property _)
  · intro R
    obtain ⟨_, _, R₂, R₃⟩ := Eval.app_lam_inv R
    cases R₂ with
    | value V => cases V
    | sig Ra Rd =>
      have Va := hP Ra
      obtain ⟨ea, rfl⟩ := Eval.IsValue_rfl Va Ra
      refine .app (.value IsMValue.lam) (.sig Ra Rd) ?_
      simp only [Term.sub, Term.subs] at R₃ ⊢
      obtain ⟨_, _, R₅, R₆⟩ := Eval.app_lam_inv R₃
      rw [ha'.subs] at R₅
      obtain ⟨e₅, rfl⟩ := Eval.IsValue_rfl Va R₅
      refine .app (.value IsMValue.lam) (.head (.value IsMValue.loc)
        (Store.lookup_insert _ _ _ (Store.alloc_fresh _))) ?_
      convert R₆ using 3
      exact ea.trans e₅.symm

-----------------------------------
-- In the relation               --
-----------------------------------

lemma CRel.closingL {i Γ W γ₁ γ₂} : CRel i Γ W γ₁ γ₂ → Closing Γ γ₁ :=
  fun C => ⟨C.length, C.isMValueL, C.closedL⟩

/-- **An interchangeable pair is related**, by reflexivity for one side. -/
theorem Conv.logEq {Δ Γ i s t A} : Conv Γ s t → Γ ⊢[Δ] t ⦂ A → Ctx.Closed Γ →
    LogEq Δ Γ i s t A := by
  intro hc T hΓ
  intro j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨v₁, v₂, W', R₁, R₂, X, V⟩ := (reflexivity i T hΓ j hj W hW hΔ γ₁ γ₂ C).elim
  exact TRel.intro ((hc γ₁ C.closingL _ _ _).mpr R₁) R₂ X V

/-- `case (in1 u) b₁ b₂` evaluates as `(λ b₁) u` does. -/
theorem Conv.case1 {Γ u b₁ b₂} : Conv Γ (Term.case (in1 u) b₁ b₂) (app (lam b₁) u) := by
  intro γ hγ ε v ε'
  simp only [Term.subs]
  constructor
  · intro R
    cases R with
    | value V => cases V
    | case1 R₁ R₂ =>
        obtain ⟨_, e, R₁⟩ := Eval.in1_inv R₁
        exact .app (.value IsMValue.lam) (MVal.in1_inj e ▸ R₁) R₂
    | case2 R₁ _ => cases R₁
  · intro R
    obtain ⟨_, _, R₂, R₃⟩ := Eval.app_lam_inv R
    exact .case1 (.in1 R₂) R₃

theorem Conv.case2 {Γ u b₁ b₂} : Conv Γ (Term.case (in2 u) b₁ b₂) (app (lam b₂) u) := by
  intro γ hγ ε v ε'
  simp only [Term.subs]
  constructor
  · intro R
    cases R with
    | value V => cases V
    | case2 R₁ R₂ =>
        obtain ⟨_, e, R₁⟩ := Eval.in2_inv R₁
        exact .app (.value IsMValue.lam) (MVal.in2_inj e ▸ R₁) R₂
    | case1 R₁ _ => cases R₁
  · intro R
    obtain ⟨_, _, R₂, R₃⟩ := Eval.app_lam_inv R
    exact .case2 (.in2 R₂) R₃

/-- **`case` of an injection is a `let` of its payload.** -/
theorem LogEq.case_in1 {Δ Γ i A₁ B u b₁ b₂} : A₁.Closed → Ctx.Closed Γ → Γ ⊢[Δ] u ⦂ A₁ →
    (A₁ :: Γ) ⊢[Δ] b₁ ⦂ B →
    LogEq Δ Γ i (Term.case (Term.in1 u) b₁ b₂) (Term.app (Term.lam b₁) u) B :=
  fun hA₁ hΓ Tu Tb₁ => Conv.logEq Conv.case1 (.app (.lam hA₁ Tb₁) Tu) hΓ

/-- …and likewise of `in2 u`. -/
theorem LogEq.case_in2 {Δ Γ i A₂ B u b₁ b₂} : A₂.Closed → Ctx.Closed Γ → Γ ⊢[Δ] u ⦂ A₂ →
    (A₂ :: Γ) ⊢[Δ] b₂ ⦂ B →
    LogEq Δ Γ i (Term.case (Term.in2 u) b₁ b₂) (Term.app (Term.lam b₂) u) B :=
  fun hA₂ hΓ Tu Tb₂ => Conv.logEq Conv.case2 (.app (.lam hA₂ Tb₂) Tu) hΓ

theorem LogEq.fix_unfold {Δ Γ i A t} : A.Closed → Ctx.Closed Γ → (Ⓐ A :: Γ) ⊢[Δ] t ⦂ A →
    LogEq Δ Γ i (Term.fix t) (t.inst 0 (Term.delay (Term.fix t))) A :=
  fun hA hΓ T => Conv.logEq (Conv.fix_unfold (by simpa using T.closedAt))
    (HasType.inst (Γ₁ := []) T (.delay (.fix hA T))) hΓ

theorem LogEq.appA_delay {Δ Γ i A B s t} : Ctx.Closed Γ → Γ ⊢[Δ] s ⦂ A ⟶ B → Γ ⊢[Δ] t ⦂ A →
    LogEq Δ Γ i (appA (Term.delay s) (Term.delay t)) (Term.delay (app s t)) (Ⓐ B) :=
  fun hΓ Ts Tt => Conv.logEq Conv.appA_delay (.delay (.app Ts Tt)) hΓ

/-- **The head of a signal allocated now.** -/
theorem LogEq.head_let {Δ Γ i A B x c d} : A.Closed → Ctx.Closed Γ → (A :: .sig A :: Γ) ⊢[Δ] c ⦂ B →
    Γ ⊢[Δ] Term.var x ⦂ A → Γ ⊢[Δ] d ⦂ Ⓔ (.sig A) →
    LogEq Δ Γ i
      (Term.app (Term.lam (Term.app (Term.lam c) (Term.head x₀))) (Term.sig A (Term.var x) d))
      (Term.app (Term.lam (Term.app (Term.lam c) (Term.var (x + 1)))) (Term.sig A (Term.var x) d))
      B :=
  fun hA hΓ Tc Ta Td => Conv.logEq (Conv.head_let Ta.closedAt)
    (.app (.lam (.sig hA) (.app (.lam hA Tc) Ta.shift0)) (.sig Ta Td)) hΓ

/-- **`recur` on a `cons`** is the machine's `Eval.recur`; the right side only puts the
step function (a value) first. -/
theorem Conv.recur_cons {Γ : Ctx} {A B} {s u : Term} : s.ClosedAt (Γ.length + 1) →
    Conv Γ (Term.recur A B s (Term.cons A u))
      (app (lam s) (app (app (Term.fmap₁ A (μ A) (μ A ⨂ B)) (Term.recurStep A B s)) u)) := by
  intro hs
  intro γ hγ ε v ε'
  have hs' : (s.subs γ 1).ClosedAt 1 :=
    Term.ClosedAt.subs (t := s) hγ.closed (i := 1) (by rw [hγ.length]; exact hs.mono (by omega))
  have e₁ : (s.shift 1).subs γ 2 = s.subs γ 1 := by
    rw [Term.subs_shift_le hγ.closed (c := 1) (m := 1) le_rfl, hs'.shift_eq le_rfl]
  have eR : (app (lam s) (app (app (Term.fmap₁ A (μ A) (μ A ⨂ B)) (Term.recurStep A B s)) u)).subs
        γ 0 =
      app (lam (s.subs γ 1)) (app (app (Term.fmap₁ A (μ A) (μ A ⨂ B))
        (Term.lam (Term.pair (Term.var 0) (Term.recur A B (s.subs γ 1) (Term.var 0)))))
        (u.subs γ 0)) := by
    simp [Term.subs, Term.recurStep, e₁]
  rw [eR]
  let g : MVal := ⟨Term.lam (Term.pair (Term.var 0) (Term.recur A B (s.subs γ 1) (Term.var 0))),
    IsMValue.lam⟩
  have hg : g.val.Closed := ⟨Nat.zero_lt_one, hs'.mono (by omega), Nat.zero_lt_one⟩
  obtain ⟨body, hbody⟩ := Term.fmap_nlam A [μ A] [μ A ⨂ B]
  have hgl : ∀ fn ∈ [g], fn.val.Closed := by
    intro fn hfn; simp only [List.mem_singleton] at hfn; subst hfn; exact hg
  constructor
  · intro R
    cases R with
    | value V => cases V
    | @recur _ _ _ v₀ ε₀ _ _ w ε₂ _ _ R₀ R₁ R₂ =>
        obtain ⟨v₀', e, Ru⟩ := Eval.cons_inv R₀
        simp only [MVal.cons, Subtype.mk.injEq, Term.cons.injEq, true_and] at e
        obtain rfl : v₀ = v₀' := Subtype.ext e
        change (((Term.fmap A [μ A] [μ A ⨂ B]).apps ([g].map Subtype.val)).app v₀.val, ε₀) ⇓ (w, ε₂)
          at R₁
        obtain ⟨y, ε₁, Ry, Rb⟩ := Eval.fmap_apps_app_inv hbody rfl hgl R₁
        obtain ⟨hy, rfl⟩ := Eval.IsValue_rfl v₀.2 Ry
        obtain rfl : y = v₀ := Subtype.ext hy
        exact Eval.app (.value IsMValue.lam) (Eval.fmap_apps_app hbody rfl hgl Ru Rb) R₂
  · intro R
    obtain ⟨_, _, R₂, R₃⟩ := Eval.app_lam_inv R
    change (((Term.fmap A [μ A] [μ A ⨂ B]).apps ([g].map Subtype.val)).app (u.subs γ 0), ε) ⇓ _
      at R₂
    obtain ⟨y, ε₁, Ry, Rb⟩ := Eval.fmap_apps_app_inv hbody rfl hgl R₂
    refine Eval.recur (Eval.cons Ry) ?_ R₃
    exact Eval.fmap_apps_app hbody rfl hgl (.value y.2) Rb

/-- **`recur` on a `cons`**, in the relation. -/
theorem LogEq.recur_cons {Δ Γ i A B s u} : (μ A).Closed → B.Closed → Ctx.Closed Γ →
    (A.sub (μ A ⨂ B) :: Γ) ⊢[Δ] s ⦂ B → Γ ⊢[Δ] u ⦂ A.sub (μ A) →
    LogEq Δ Γ i (Term.recur A B s (Term.cons A u))
      (Term.app (Term.lam s)
        (Term.app (Term.app (Term.fmap₁ A (μ A) (μ A ⨂ B)) (Term.recurStep A B s)) u))
      B := by
  intro hA hB hΓ Ts Tu
  exact Conv.logEq (Conv.recur_cons (by simpa using Ts.closedAt)) (.recurCons hA hB Ts Tu) hΓ

/-- `(case s of x . t₁; y . t₂) u` evaluates as `case s of x . t₁ u; y . t₂ u`, `u`
weakened under the binders. -/
theorem Conv.app_case {Γ : Ctx} {s t₁ t₂ u : Term} : u.ClosedAt Γ.length →
    Conv Γ (app (case s t₁ t₂) u) (case s (app t₁ (u.shift 0)) (app t₂ (u.shift 0))) := by
  intro hu
  intro γ hγ ε v ε'
  have hu' : (u.subs γ 0).Closed :=
    Term.ClosedAt.subs (t := u) hγ.closed (i := 0) (by rw [hγ.length]; simpa using hu)
  have e : (u.shift 0).subs γ 1 = u.subs γ 0 := by
    rw [Term.subs_shift hγ.closed, hu'.shift]
  have e' : ∀ {t a : Term}, (app t (u.subs γ 0)).sub a = app (t.sub a) (u.subs γ 0) := by
    intro t a; simp only [Term.sub, Term.subs, hu'.subs]
  simp only [Term.subs, e]
  constructor
  · intro R
    cases R with
    | value V => cases V
    | app R₁ R₂ R₃ =>
        cases R₁ with
        | case1 Rs Rt => exact .case1 Rs (e' ▸ .app Rt R₂ R₃)
        | case2 Rs Rt => exact .case2 Rs (e' ▸ .app Rt R₂ R₃)
  · intro R
    cases R with
    | value V => cases V
    | case1 Rs R' =>
        rw [e'] at R'
        cases R' with
        | value V => cases V
        | app Rt R₂ R₃ => exact .app (.case1 Rs Rt) R₂ R₃
    | case2 Rs R' =>
        rw [e'] at R'
        cases R' with
        | value V => cases V
        | app Rt R₂ R₃ => exact .app (.case2 Rs Rt) R₂ R₃

/-- **An application moves into the branches of a `case`**, for any `s`, `t₁`, `t₂`, `u`. -/
theorem LogEq.app_case {Δ Γ i A₁ A₂ A B s t₁ t₂ u} (hA₁ : A₁.Closed) (hA₂ : A₂.Closed)
    (hΓ : Ctx.Closed Γ) (Ts : Γ ⊢[Δ] s ⦂ A₁ ⨁ A₂) (Tt₁ : (A₁ :: Γ) ⊢[Δ] t₁ ⦂ A ⟶ B)
    (Tt₂ : (A₂ :: Γ) ⊢[Δ] t₂ ⦂ A ⟶ B) (Tu : Γ ⊢[Δ] u ⦂ A) :
    LogEq Δ Γ i (Term.app (Term.case s t₁ t₂) u)
      (Term.case s (Term.app t₁ (u.shift 0)) (Term.app t₂ (u.shift 0))) B :=
  Conv.logEq (Conv.app_case Tu.closedAt)
    (.case hA₁ hA₂ Ts (.app Tt₁ Tu.shift0) (.app Tt₂ Tu.shift0)) hΓ

end Equality
