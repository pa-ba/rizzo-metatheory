import Rizzo.Equality.Syntax

/-!
The duplicability of an application by its head, as the paper defines it without counting
arguments; these equations show it agrees with `Term.dup`. Nothing uses them.
-/

open Term

theorem Term.dup_apps_shift {f : Term} {as : List Term} {c n} :
    (f.apps (as.map (·.shift c))).dup n = (f.apps as).dup n := by
  induction as using List.reverseRecOn generalizing n with
  | nil => rfl
  | append_singleton as a ih =>
    simp only [List.map_append, List.map_cons, List.map_nil, Term.apps_concat, Term.dup, ih,
      Term.dup_shift]

/-! ### The duplicability of `h t₁ … tₙ` by its head `h` -/

/-- `(λ x . t) t₁ t₂ … tₙ`: the lesser of the duplicabilities of `t₁` and `t t₂ … tₙ`. -/
theorem Term.dup_apps_lam {b a as} :
    ((lam b).apps (a :: as)).dup 0
      = min (a.dup 0) ((b.apps (as.map (·.shift 0))).dup 0) := by
  rw [Term.dup_apps_shift]
  suffices ∀ n, ((lam b).apps (a :: as)).dup n = min (a.dup 0) ((b.apps as).dup n) from
    this 0
  induction as using List.reverseRecOn with
  | nil =>
    intro n
    simp only [Term.apps, Term.dup]
    exact min_comm _ _
  | append_singleton as c ih =>
    intro n
    rw [← List.cons_append, Term.apps_concat, Term.apps_concat]
    simp only [Term.dup, ih]
    exact min_assoc _ _ _

/-- `(case s of x . t₁; y . t₂) a₁ … aₙ`: the least duplicability of `s`,
`t₁ a₁ … aₙ`, `t₂ a₁ … aₙ`. -/
theorem Term.dup_apps_case {s b₁ b₂ as} :
    ((case s b₁ b₂).apps as).dup 0
      = min (s.dup 0) (min ((b₁.apps (as.map (·.shift 0))).dup 0)
          ((b₂.apps (as.map (·.shift 0))).dup 0)) := by
  rw [Term.dup_apps_shift, Term.dup_apps_shift]
  suffices ∀ n, ((case s b₁ b₂).apps as).dup n
      = min (s.dup 0) (min ((b₁.apps as).dup n) ((b₂.apps as).dup n)) from
    this 0
  induction as using List.reverseRecOn with
  | nil => intro n; simp only [Term.apps, Term.dup]
  | append_singleton as c ih =>
    intro n
    simp only [Term.apps_concat, Term.dup, ih]
    rw [min_assoc, inf_inf_distrib_right]

/-- `(fix x . t) a₁ … aₙ`: the duplicability of `t a₁ … aₙ`. -/
theorem Term.dup_apps_fix {b as} :
    ((fix b).apps as).dup 0 = (b.apps (as.map (·.shift 0))).dup 0 := by
  rw [Term.dup_apps_shift]
  suffices ∀ n, ((fix b).apps as).dup n = (b.apps as).dup n from this 0
  induction as using List.reverseRecOn with
  | nil => intro n; simp only [Term.apps, Term.dup]
  | append_singleton as c ih =>
    intro n
    simp only [Term.apps_concat, Term.dup, ih]

/-- `h a₁ … aₙ`, `n > 0`, for any other head: dup `1`. -/
theorem Term.dup_apps_other {h a as} :
    (∀ b, h ≠ lam b) → (∀ s b₁ b₂, h ≠ case s b₁ b₂) → (∀ b, h ≠ fix b) →
    (∀ s t, h ≠ app s t) → (h.apps (a :: as)).dup 0 = .one := by
  intro hl hc hf ha
  have h1 : ∀ n, h.dup (n + 1) = .one := by
    intro n
    cases h <;> first
      | rfl
      | exact absurd rfl (hl _)
      | exact absurd rfl (hc _ _ _)
      | exact absurd rfl (hf _)
      | exact absurd rfl (ha _ _)
  suffices ∀ n, (h.apps (a :: as)).dup n = .one from this 0
  induction as using List.reverseRecOn with
  | nil =>
    intro n
    simp only [Term.apps, Term.dup, h1]
    exact min_eq_left Term.one_le_dup
  | append_singleton as c ih =>
    intro n
    rw [← List.cons_append, Term.apps_concat]
    simp only [Term.dup, ih]
    exact min_eq_left Term.one_le_dup
