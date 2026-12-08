import Rizzo.Semantics

/-!
Inverting the machine's evaluation, and running eliminations at values.
-/

open Term

------------------------------------
-- Injectivity of the constructors --
------------------------------------

lemma MVal.lam_inj {t t' : Term} : MVal.lam t = MVal.lam t' → t = t' := by
  intro h
  have := congrArg Subtype.val h
  simpa [MVal.lam] using this

lemma MVal.in1_inj {v w : MVal} : v.in1 = w.in1 → v = w := by
  intro E; cases v; cases w; cases E; rfl

lemma MVal.in2_inj {v w : MVal} : v.in2 = w.in2 → v = w := by
  intro E; cases v; cases w; cases E; rfl

lemma MVal.pair_inj {a c a' c' : MVal} (h : MVal.pair a c = MVal.pair a' c') :
    a = a' ∧ c = c' := by
  simp only [MVal.pair, Subtype.mk.injEq, Term.pair.injEq] at h
  exact ⟨Subtype.ext h.1, Subtype.ext h.2⟩

lemma MVal.cons_inj {A A' : Typ} {v w : MVal} (h : MVal.cons A v = MVal.cons A' w) :
    v = w := by
  simp only [MVal.cons, Subtype.mk.injEq, Term.cons.injEq] at h
  exact Subtype.ext h.2

------------------------------
-- Inverting the evaluation --
------------------------------

/-- A value evaluates to itself, and nowhere else. -/
lemma Eval.value_inv {v w : MVal} {ε ε' : Env} (R : (v.val, ε) ⇓ (w, ε')) : v = w ∧ ε = ε' := by
  obtain ⟨h, rfl⟩ := Eval.IsValue_rfl v.property R
  exact ⟨(Subtype.ext h).symm, rfl⟩

/-- Evaluating an injection evaluates its payload. -/
lemma Eval.in1_inv {t : Term} {w : MVal} {ε ε' : Env} (R : (Term.in1 t, ε) ⇓ (w, ε')) :
    ∃ v : MVal, w = MVal.in1 v ∧ (t, ε) ⇓ (v, ε') := by
  cases R with
  | value V => cases V with | in1 V => exact ⟨⟨t, V⟩, rfl, .value V⟩
  | in1 R => exact ⟨_, rfl, R⟩

lemma Eval.in2_inv {t : Term} {w : MVal} {ε ε' : Env} (R : (Term.in2 t, ε) ⇓ (w, ε')) :
    ∃ v : MVal, w = MVal.in2 v ∧ (t, ε) ⇓ (v, ε') := by
  cases R with
  | value V => cases V with | in2 V => exact ⟨⟨t, V⟩, rfl, .value V⟩
  | in2 R => exact ⟨_, rfl, R⟩

lemma Eval.cons_inv {A : Typ} {t : Term} {w : MVal} {ε ε' : Env}
    (R : (Term.cons A t, ε) ⇓ (w, ε')) : ∃ v : MVal, w = MVal.cons A v ∧ (t, ε) ⇓ (v, ε') := by
  cases R with
  | value V =>
      cases V with | cons V => exact ⟨⟨t, V⟩, rfl, .value V⟩
  | cons R => exact ⟨_, rfl, R⟩

lemma Eval.pr1_pair_inv {a b y : MVal} {ε ε' : Env}
    (R : (Term.pr1 (MVal.pair a b).val, ε) ⇓ (y, ε')) : a = y ∧ ε = ε' := by
  cases R with
  | value V => cases V
  | pr1 R =>
      obtain ⟨h, rfl⟩ := Eval.value_inv (v := MVal.pair a b) R
      exact ⟨(MVal.pair_inj h).1, rfl⟩

lemma Eval.pr2_pair_inv {a b y : MVal} {ε ε' : Env}
    (R : (Term.pr2 (MVal.pair a b).val, ε) ⇓ (y, ε')) : b = y ∧ ε = ε' := by
  cases R with
  | value V => cases V
  | pr2 R =>
      obtain ⟨h, rfl⟩ := Eval.value_inv (v := MVal.pair a b) R
      exact ⟨(MVal.pair_inj h).2, rfl⟩

/-- Evaluating an application whose argument is a value. -/
lemma Eval.app_val_inv {f : Term} {a : MVal} {ε ε'} {c : MVal} :
    (Term.app f a.val, ε) ⇓ (c, ε') →
      ∃ f' ε₁, (f, ε) ⇓ (MVal.lam f', ε₁) ∧ (f'.sub a.val, ε₁) ⇓ (c, ε') := by
  intro R
  cases R with
  | value V => cases V
  | app R₁ R₂ R₃ =>
      obtain ⟨e, rfl⟩ := Eval.IsValue_rfl a.property R₂
      rw [e] at R₃
      exact ⟨_, _, R₁, R₃⟩

/-- Evaluating a β-redex: the argument, then the body with its value. -/
lemma Eval.app_lam_inv {b u : Term} {v : MVal} {ε ε' : Env}
    (R : (Term.app (Term.lam b) u, ε) ⇓ (v, ε')) :
    ∃ (a : MVal) (ε₁ : Env), (u, ε) ⇓ (a, ε₁) ∧ (b.sub a.val, ε₁) ⇓ (v, ε') := by
  cases R with
  | value V => cases V
  | app R₁ R₂ R₃ =>
      obtain ⟨e, rfl⟩ := Eval.IsValue_rfl IsMValue.lam R₁
      simp only [MVal.lam, Term.lam.injEq] at e
      subst e
      exact ⟨_, _, R₂, R₃⟩

-----------------------------
-- Eliminations at values  --
-----------------------------

/-- β with a value as argument: only the elimination takes a step. -/
lemma Eval.app_lam_val {s u : Term} {ε ε' : Env} {v : MVal} (hu : IsMValue u)
    (R : (s.sub u, ε) ⇓ (v, ε')) : (Term.app (Term.lam s) u, ε) ⇓ (v, ε') :=
  .app (.value IsMValue.lam) (.value hu) R

lemma Eval.case_in1_val {u t₁ t₂ : Term} {ε ε' : Env} {v : MVal} (hu : IsMValue u)
    (R : (t₁.sub u, ε) ⇓ (v, ε')) : (Term.case (Term.in1 u) t₁ t₂, ε) ⇓ (v, ε') :=
  .case1 (u := ⟨u, hu⟩) (.value (IsMValue.in1 hu)) R

lemma Eval.case_in2_val {u t₁ t₂ : Term} {ε ε' : Env} {v : MVal} (hu : IsMValue u)
    (R : (t₂.sub u, ε) ⇓ (v, ε')) : (Term.case (Term.in2 u) t₁ t₂, ε) ⇓ (v, ε') :=
  .case2 (u := ⟨u, hu⟩) (.value (IsMValue.in2 hu)) R

lemma Eval.pr1_val {x y : Term} {ε : Env} (hx : IsMValue x) (hy : IsMValue y) :
    (Term.pr1 (Term.pair x y), ε) ⇓ (⟨x, hx⟩, ε) :=
  .pr1 (v := ⟨y, hy⟩) (.value (IsMValue.pair hx hy))

lemma Eval.pr2_val {x y : Term} {ε : Env} (hx : IsMValue x) (hy : IsMValue y) :
    (Term.pr2 (Term.pair x y), ε) ⇓ (⟨y, hy⟩, ε) :=
  .pr2 (u := ⟨x, hx⟩) (.value (IsMValue.pair hx hy))

/-- A `fix` of a `λ` unfolds to the `λ`, its recursive call delayed. -/
lemma Eval.fix_lam {t u : Term} {ε : Env} : (Term.lam t).sub (.delay (.fix (.lam t))) = .lam u →
    (Term.fix (Term.lam t), ε) ⇓ (MVal.lam u, ε) :=
  fun h => .fix (h ▸ .value IsMValue.lam)

/-- `recur F B s t` runs `t` to `c`, then as `recur F B s c`. -/
lemma Eval.recur_of_value {F B : Typ} {s t : Term} {c u : MVal} {ε ε' ε'' : Env}
    (Rt : (t, ε) ⇓ (c, ε')) (R : (Term.recur F B s c.val, ε') ⇓ (u, ε'')) :
    (Term.recur F B s t, ε) ⇓ (u, ε'') := by
  cases R with
  | value h => cases h
  | recur R₀ R₁ R₂ =>
      obtain ⟨h, rfl⟩ := Eval.IsValue_rfl c.2 R₀
      exact .recur (by rw [Subtype.ext h]; exact Rt) R₁ R₂

/-- β with a value as argument, under a closing substitution. -/
lemma Eval.lam_val {t : Term} {u δ ε ε'} {w : MVal} :
    (∀ v ∈ δ, v.Closed) → IsMValue u → (t.subs (u :: δ) 0, ε) ⇓ (w, ε') →
    (Term.app ((Term.lam t).subs δ 0) u, ε) ⇓ (w, ε') := by
  intro hδ hu R
  simp only [Term.subs]
  refine Eval.app_lam_val hu ?_
  rw [Term.sub, Term.subs_subs_closed hδ]
  exact R

/-- `case x₀ of …` closed with `in1 u` for `x₀` runs the first branch at `u`. -/
lemma Eval.case_lam_in1 {t₁ t₂ u δ ε ε'} {w : MVal} :
    (∀ v ∈ δ, v.Closed) → IsMValue u → u.Closed →
    (t₁.subs (u :: Term.in1 u :: δ) 0, ε) ⇓ (w, ε') →
    ((Term.case x₀ t₁ t₂).subs (Term.in1 u :: δ) 0, ε) ⇓ (w, ε') := by
  intro hδ hu huc R
  have h1 : (Term.in1 u).Closed := by simpa [Term.Closed, Term.ClosedAt] using huc
  simp only [Term.subs, Nat.lt_irrefl, dite_false, Nat.sub_self]
  refine Eval.case_in1_val hu ?_
  rw [Term.sub, Term.subs_subs_closed (List.forall_mem_cons.2 ⟨h1, hδ⟩)]
  exact R

/-- `case x₀ of …` closed with `in2 u` for `x₀` runs the second branch at `u`. -/
lemma Eval.case_lam_in2 {t₁ t₂ u δ ε ε'} {w : MVal} :
    (∀ v ∈ δ, v.Closed) → IsMValue u → u.Closed →
    (t₂.subs (u :: Term.in2 u :: δ) 0, ε) ⇓ (w, ε') →
    ((Term.case x₀ t₁ t₂).subs (Term.in2 u :: δ) 0, ε) ⇓ (w, ε') := by
  intro hδ hu huc R
  have h1 : (Term.in2 u).Closed := by simpa [Term.Closed, Term.ClosedAt] using huc
  simp only [Term.subs, Nat.lt_irrefl, dite_false, Nat.sub_self]
  refine Eval.case_in2_val hu ?_
  rw [Term.sub, Term.subs_subs_closed (List.forall_mem_cons.2 ⟨h1, hδ⟩)]
  exact R
