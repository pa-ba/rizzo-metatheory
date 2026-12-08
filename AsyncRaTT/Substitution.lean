import AsyncRaTT.Terms

/-!
Scoping of terms and substitution of closed terms for variables.
-/

namespace AsyncRaTT

open Term

-------------
-- Scoping --
-------------

mutual

/-- All free variables of `t` are smaller than `n`. -/
def Term.ClosedAt (n : Nat) : Term → Prop
  | var x => x < n
  | unit | zero | never | wait _ | loc _ => True
  | suc t | pr1 t | pr2 t | in1 t | in2 t | adv t | advA t | box t | unbox t | into _ t | out t =>
    t.ClosedAt n
  | recNat _ s t u => s.ClosedAt n ∧ t.ClosedAt (n + 2) ∧ u.ClosedAt n
  | lam t | fix t | dfix t => t.ClosedAt (n + 1)
  | app s t | pair s t | select s t => s.ClosedAt n ∧ t.ClosedAt n
  | case t t₁ t₂ => t.ClosedAt n ∧ t₁.ClosedAt (n + 1) ∧ t₂.ClosedAt (n + 1)
  | letin s t => s.ClosedAt n ∧ t.ClosedAt (n + 1)
  | delay θ t => θ.ClosedAt n ∧ t.ClosedAt n

def ClockExp.ClosedAt (n : Nat) : ClockExp → Prop
  | .cl t => t.ClosedAt n
  | .union θ θ' => θ.ClosedAt n ∧ θ'.ClosedAt n

end

/-- Closed terms. -/
abbrev Term.Closed (t : Term) : Prop := t.ClosedAt 0

------------------
-- Substitution --
------------------

/-
`t.subst γ i` replaces variable `i + j` with `γ[j]`. The terms in `γ` are
meant to be closed, so they are not shifted under binders.
-/

mutual

def Term.subst (γ : List Term) (i : Nat) : Term → Term
  | var x => if x < i then var x else if h : x - i < γ.length then γ[x - i] else var x
  | unit => unit
  | zero => zero
  | suc t => suc (t.subst γ i)
  | recNat A s t u => recNat A (s.subst γ i) (t.subst γ (i + 2)) (u.subst γ i)
  | lam t => lam (t.subst γ (i + 1))
  | app s t => app (s.subst γ i) (t.subst γ i)
  | pair s t => pair (s.subst γ i) (t.subst γ i)
  | pr1 t => pr1 (t.subst γ i)
  | pr2 t => pr2 (t.subst γ i)
  | in1 t => in1 (t.subst γ i)
  | in2 t => in2 (t.subst γ i)
  | case t t₁ t₂ => case (t.subst γ i) (t₁.subst γ (i + 1)) (t₂.subst γ (i + 1))
  | letin s t => letin (s.subst γ i) (t.subst γ (i + 1))
  | delay θ t => delay (θ.subst γ i) (t.subst γ i)
  | adv t => adv (t.subst γ i)
  | advA t => advA (t.subst γ i)
  | select s t => select (s.subst γ i) (t.subst γ i)
  | never => never
  | wait κ => wait κ
  | box t => box (t.subst γ i)
  | unbox t => unbox (t.subst γ i)
  | fix t => fix (t.subst γ (i + 1))
  | into A t => into A (t.subst γ i)
  | out t => out (t.subst γ i)
  | loc l => loc l
  | dfix t => dfix (t.subst γ (i + 1))

def ClockExp.subst (γ : List Term) (i : Nat) : ClockExp → ClockExp
  | .cl t => .cl (t.subst γ i)
  | .union θ θ' => .union (θ.subst γ i) (θ'.subst γ i)

end

------------------------------
-- Properties of `ClosedAt` --
------------------------------

theorem Term.ClosedAt.mono {t : Term} : t.ClosedAt n → n ≤ m → t.ClosedAt m := by
  induction t using Term.rec
    (motive_2 := fun θ => ∀ {n m}, θ.ClosedAt n → n ≤ m → θ.ClosedAt m) generalizing n m <;>
    intros <;> simp only [Term.ClosedAt, ClockExp.ClosedAt] at * <;> (try casesm* _ ∧ _) <;>
    (repeat' apply And.intro) <;> first | trivial | omega | (apply_assumption <;> first | assumption | omega)

theorem Term.subst_closedAt {t : Term} : t.ClosedAt i → t.subst γ i = t := by
  intro C
  induction t using Term.rec
    (motive_2 := fun θ => ∀ {i}, θ.ClosedAt i → θ.subst γ i = θ) generalizing i <;>
    simp_all [Term.ClosedAt, ClockExp.ClosedAt, Term.subst, ClockExp.subst]

/-- Substituting into a closed term has no effect. -/
theorem Term.Closed.subst {t : Term} : t.Closed → t.subst γ i = t :=
  fun C => Term.subst_closedAt (C.mono (Nat.zero_le i))

/-- Substituting closed terms for all variables at or above `i` closes a term at `i`. -/
theorem Term.ClosedAt.subst {t : Term} :
    (∀ v ∈ γ, v.Closed) → t.ClosedAt (i + γ.length) → (t.subst γ i).ClosedAt i := by
  intro hγ C
  induction t using Term.rec
    (motive_2 := fun θ => ∀ {i}, θ.ClosedAt (i + γ.length) → (θ.subst γ i).ClosedAt i)
    generalizing i <;>
    simp only [Term.ClosedAt, ClockExp.ClosedAt, Term.subst, ClockExp.subst] at * <;>
    try grind
  case var x =>
    split
    · simpa [Term.ClosedAt]
    · split
      · exact (hγ _ (List.getElem_mem _)).mono (Nat.zero_le _)
      · omega

/-- Substituting values for variables in a value yields a value. -/
theorem Term.IsValue.subst {t : Term} {γ : List Term} : (∀ u ∈ γ, u.IsValue) →
    ∀ {i}, t.IsValue → (t.subst γ i).IsValue := by
  intro hγ
  induction t using Term.rec (motive_2 := fun _ => True) with
  | var x =>
    intro i _
    simp only [Term.subst]
    split
    · trivial
    · split
      · exact hγ _ (List.getElem_mem _)
      · trivial
  | unit | zero | never | wait | loc | lam | box | dfix => intro i _; trivial
  | suc t ih | in1 t ih | in2 t ih | into A t ih => intro i hv; exact ih hv
  | pair s t ih₁ ih₂ => intro i hv; exact ⟨ih₁ hv.1, ih₂ hv.2⟩
  | cl | union => trivial
  | _ => intro i hv; exact absurd hv (by simp [Term.IsValue])

lemma Term.subst_var_zero {γ : List Term} {k t} : γ[k]? = some t → (Term.var k).subst γ 0 = t := by
  intro h; obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp h; simp [Term.subst, hk]

theorem Term.subst_nil {t : Term} : ∀ {j}, t.subst [] j = t := by
  intro j
  induction t using Term.rec (motive_2 := fun θ => ∀ {j}, θ.subst [] j = θ) generalizing j <;>
    simp_all [Term.subst, ClockExp.subst]

/-- Substituting closed `γ` at `j + δ.length`, then `δ` at `j`, is substituting `δ ++ γ`. -/
theorem Term.subst_append_closed {t : Term} {γ : List Term} : (∀ v ∈ γ, v.Closed) →
    ∀ {δ : List Term} {j}, (t.subst γ (j + δ.length)).subst δ j = t.subst (δ ++ γ) j := by
  intro hγ
  induction t using Term.rec (motive_2 := fun θ => ∀ {δ : List Term} {j},
      (θ.subst γ (j + δ.length)).subst δ j = θ.subst (δ ++ γ) j) <;>
    (try intro δ j) <;> simp only [Term.subst, ClockExp.subst] <;>
    (try simp only [show j + δ.length + 1 = j + 1 + δ.length by omega,
      show j + δ.length + 2 = j + 2 + δ.length by omega]) <;> try grind
  case var x =>
    by_cases h₁ : x < j
    · simp [Term.subst, h₁, show x < j + δ.length by omega]
    by_cases h₂ : x < j + δ.length
    · simp [Term.subst, h₁, h₂, show x - j < δ.length by omega, List.getElem_append_left]; omega
    by_cases h₃ : x - (j + δ.length) < γ.length
    · have hmem : γ[x - (j + δ.length)] ∈ γ := List.getElem_mem h₃
      simp only [h₂, h₃, ite_false, dite_eq_left, (hγ _ hmem).subst]
      simp only [h₁, ite_false, List.length_append,
        show x - j < δ.length + γ.length by omega, dite_eq_left]
      rw [List.getElem_append_right (by omega)]
      congr 1; omega
    · simp [Term.subst, h₁, h₂, h₃, show ¬ x - j < δ.length by omega,
        show ¬ x - j < δ.length + γ.length by omega]

/-- Substituting `γ` at `i + 1`, then `v` at `i`, is substituting `v :: γ` at `i`. -/
theorem Term.subst_subst {t : Term} : (∀ v ∈ γ, v.Closed) →
    (t.subst γ (i + 1)).subst [v] i = t.subst (v :: γ) i :=
  fun hγ => Term.subst_append_closed hγ (δ := [v])

lemma Ren.lift_lt {ρ : Nat → Nat} {n n'} : (∀ x, x < n → ρ x < n') →
    ∀ x, x < n + 1 → Ren.lift ρ x < n' + 1 := by
  intro h
  intro x hx
  cases x with
  | zero => simp [Ren.lift]
  | succ x => simp only [Ren.lift]; have := h x (by omega); omega

/-- Renaming maps a scoped term to a scoped term. -/
theorem Term.rename_closedAt {t : Term} :
    ∀ {ρ : Nat → Nat} {n n' : Nat}, t.ClosedAt n → (∀ x, x < n → ρ x < n') →
      (t.rename ρ).ClosedAt n' := by
  induction t using Term.rec
    (motive_2 := fun θ => ∀ {ρ : Nat → Nat} {n n' : Nat}, θ.ClosedAt n →
      (∀ x, x < n → ρ x < n') → (θ.rename ρ).ClosedAt n') <;>
    intros <;> rename_i ρ n n' C h <;>
    simp only [Term.ClosedAt, ClockExp.ClosedAt, Term.rename, ClockExp.rename] at * <;>
    (try casesm* _ ∧ _) <;> (repeat' apply And.intro) <;>
    first
      | exact h _ C
      | trivial
      | (apply_assumption <;> first
          | assumption
          | exact Ren.lift_lt h
          | exact Ren.lift_lt (Ren.lift_lt h))

/-- The shift by `k` lifted under `i` binders. -/
theorem Ren.repeat_lift_add {i k x} :
    Nat.repeat Ren.lift i (· + k) x = if x < i then x else x + k := by
  induction i generalizing x with
  | zero => simp [Nat.repeat]
  | succ i ih =>
    cases x with
    | zero => simp [Nat.repeat, Ren.lift]
    | succ x => simp only [Nat.repeat, Ren.lift, ih]; split <;> split <;> omega

theorem Term.rename_subst {t : Term} :
    t.ClosedAt (i + (γ.length - k)) → k ≤ γ.length →
    (t.rename (Nat.repeat Ren.lift i (· + k))).subst γ i = t.subst (γ.drop k) i := by
  intro C hk
  induction t using Term.rec
    (motive_2 := fun θ => ∀ {i}, θ.ClosedAt (i + (γ.length - k)) →
      (θ.rename (Nat.repeat Ren.lift i (· + k))).subst γ i = θ.subst (γ.drop k) i)
    generalizing i <;>
    simp only [Term.ClosedAt, ClockExp.ClosedAt, Term.rename, ClockExp.rename, Term.subst,
      ClockExp.subst] at * <;> (try casesm* _ ∧ _)
  case var x =>
    rw [Ren.repeat_lift_add]
    by_cases h : x < i
    · simp [h]
    · have h₁ : x + k - i < γ.length := by omega
      have h₂ : x - i < γ.length - k := by omega
      simp [h, h₁, h₂, show ¬ x + k < i by omega, show k + (x - i) = x + k - i by omega]
  all_goals
    congr 1 <;> first
      | rfl
      | (apply_assumption
         first
          | assumption
          | exact Term.ClosedAt.mono (by assumption) (by omega))


/-- `Term.rename_subst` at `i = 0`. -/
theorem Term.rename_add_subst {t : Term} {γ : List Term} {k} :
    t.ClosedAt (γ.length - k) → k ≤ γ.length →
    (t.rename (· + k)).subst γ 0 = t.subst (γ.drop k) 0 :=
  fun C hk => Term.rename_subst (i := 0) (by simpa using C) hk

end AsyncRaTT
