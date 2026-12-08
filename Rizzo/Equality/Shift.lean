import Rizzo.Substitution

/-!
Weakening (`Term.shift`) and single substitution (`Term.inst`) of terms, their
interplay with closedness, the machine's `Term.subs` and typing, and their iterations.
-/

open Term

-------------------------
-- Weakening of a term --
-------------------------

/-- `shift c t` weakens `t` by a variable inserted at position `c`. -/
@[simp]
def Term.shift (c : Nat) (t : Term) : Term :=
  match t with
  | unit => unit
  | pair t1 t2 => pair (t1.shift c) (t2.shift c)
  | in1 t' => in1 (t'.shift c)
  | in2 t' => in2 (t'.shift c)
  | lam u => lam (u.shift (c + 1))
  | app t1 t2 => app (t1.shift c) (t2.shift c)
  | case t1 t2 t3 => case (t1.shift c) (t2.shift (c + 1)) (t3.shift (c + 1))
  | pr1 t' => pr1 (t'.shift c)
  | pr2 t' => pr2 (t'.shift c)
  | delay t' => delay (t'.shift c)
  | never => never
  | wait t' => wait (t'.shift c)
  | watch t' => watch (t'.shift c)
  | newchan A => newchan A
  | chan κ => chan κ
  | select t1 t2 => select (t1.shift c) (t2.shift c)
  | appE t1 t2 => appE (t1.shift c) (t2.shift c)
  | appA t1 t2 => appA (t1.shift c) (t2.shift c)
  | head t' => head (t'.shift c)
  | tail t' => tail (t'.shift c)
  | sig A t1 t2 => sig A (t1.shift c) (t2.shift c)
  | cons A t' => cons A (t'.shift c)
  | recur F B t1 t2 => recur F B (t1.shift (c + 1)) (t2.shift c)
  | var x => if x < c then var x else var (x + 1)
  | loc l => loc l
  | fix u => fix (u.shift (c + 1))

/-- Weakening past all free variables has no effect. -/
theorem Term.shift_closedAt {t : Term} : ∀ {c}, t.ClosedAt c → t.shift c = t := by
  induction t <;> intro c C <;> simp_all [Term.ClosedAt, Term.shift]

theorem Term.ClosedAt.shift_eq {t : Term} : t.ClosedAt n → n ≤ c → t.shift c = t :=
  fun C h => Term.shift_closedAt (C.mono h)

lemma Term.Closed.shift {t : Term} : t.Closed → t.shift c = t :=
  fun C => C.shift_eq (Nat.zero_le c)

/-- Weakening pushes the free variables of `t` at most one place up. -/
theorem Term.ClosedAt.shift {t : Term} : ∀ {n c}, t.ClosedAt n → (t.shift c).ClosedAt (n + 1) := by
  induction t <;> intro n c C <;> simp_all [Term.ClosedAt, Term.shift]
  case var x => split <;> simp only [Term.ClosedAt] <;> omega

/-- Weakening at `c` commutes with substituting closed terms from an offset `≥ c`. -/
theorem Term.subs_shift_le {γ : List Term} : (∀ v ∈ γ, v.Closed) →
    ∀ {t : Term} {c m}, c ≤ m → (t.shift c).subs γ (m + 1) = (t.subs γ m).shift c := by
  intro hγ
  intro t
  induction t <;> intro c m hcm <;> simp only [Term.shift, Term.subs] <;>
    try (congr 1 <;> (apply_assumption <;> omega))
  case var x =>
    by_cases h₁ : x < c
    · simp [h₁, show x < m by omega, show x < m + 1 by omega]
    by_cases h₂ : x < m
    · simp [h₁, h₂, show x + 1 < m + 1 by omega]
    · have h₃ : ¬ x + 1 < m + 1 := by omega
      by_cases h₄ : x - m < γ.length
      · have hmem : γ[x - m] ∈ γ := List.getElem_mem h₄
        simp [h₁, h₂, h₃, h₄, show x + 1 - (m + 1) = x - m by omega, (hγ _ hmem).shift]
      · simp [h₁, h₂, h₃, h₄, show x + 1 - (m + 1) = x - m by omega, Term.shift]

/-- `Term.subs_shift_le` at offset `c`. -/
theorem Term.subs_shift {γ : List Term} (hγ : ∀ v ∈ γ, v.Closed) {t : Term} {c} :
    (t.shift c).subs γ (c + 1) = (t.subs γ c).shift c :=
  Term.subs_shift_le hγ le_rfl

/-- Weakening of typing: a variable may be inserted anywhere in the context. -/
lemma HasType.shift : ∀ {Γ₁ : Ctx} {t A},
    (Γ₁ ++ Γ₂) ⊢[Δ, H] t ⦂ A → (Γ₁ ++ B :: Γ₂) ⊢[Δ, H] t.shift Γ₁.length ⦂ A := by
  intro Γ₁ t
  induction t generalizing Γ₁ <;> intro A T <;> simp only [Term.shift]
  case lam ih => cases T with | lam W T' => exact HasType.lam W (ih (Γ₁ := _ :: Γ₁) T')
  case fix ih => cases T with | fix W T' => exact HasType.fix W (ih (Γ₁ := _ :: Γ₁) T')
  case case ih ih₁ ih₂ =>
    cases T with | case W₁ W₂ T₀ T₁ T₂ =>
    exact HasType.case W₁ W₂ (ih T₀) (ih₁ (Γ₁ := _ :: Γ₁) T₁) (ih₂ (Γ₁ := _ :: Γ₁) T₂)
  case recur ih₁ ih₂ =>
    cases T with | recur W₁ W₂ T₁ T₂ => exact HasType.recur W₁ W₂ (ih₁ (Γ₁ := _ :: Γ₁) T₁) (ih₂ T₂)
  case var x =>
    cases T with | var L =>
    by_cases h : x < Γ₁.length
    · rw [ite_eq_left h]
      rw [List.getElem?_append_left h] at L
      exact HasType.var (by rw [List.getElem?_append_left h]; exact L)
    · rw [ite_eq_right h]
      rw [List.getElem?_append_right (by omega)] at L
      exact HasType.var (by
        rw [List.getElem?_append_right (by omega),
          show x + 1 - Γ₁.length = (x - Γ₁.length) + 1 by omega, List.getElem?_cons_succ]
        exact L)
  all_goals (cases T; constructor <;> first | assumption | (apply_assumption; assumption))

lemma HasType.shift0 : Γ ⊢[Δ, H] t ⦂ A → (B :: Γ) ⊢[Δ, H] t.shift 0 ⦂ A :=
  fun T => HasType.shift (Γ₁ := []) T

------------------------------------------
-- Single substitution for one variable --
------------------------------------------

/-- `t.inst k u`: capture-avoiding substitution of `u` for variable `k`, decrementing
the variables above. Unlike `Term.subs` (closed terms, variables above left alone), it
is correct in an open context; the two agree where the machine uses them. -/
@[simp]
def Term.inst : Term → Nat → Term → Term
  | var x, k, u => if x < k then var x else if x = k then u else var (x - 1)
  | unit, _, _ => unit
  | never, _, _ => never
  | newchan A, _, _ => newchan A
  | chan κ, _, _ => chan κ
  | loc l, _, _ => loc l
  | pair s t, k, u => pair (s.inst k u) (t.inst k u)
  | app s t, k, u => app (s.inst k u) (t.inst k u)
  | select s t, k, u => select (s.inst k u) (t.inst k u)
  | appE s t, k, u => appE (s.inst k u) (t.inst k u)
  | appA s t, k, u => appA (s.inst k u) (t.inst k u)
  | sig A s t, k, u => sig A (s.inst k u) (t.inst k u)
  | in1 t, k, u => in1 (t.inst k u)
  | in2 t, k, u => in2 (t.inst k u)
  | pr1 t, k, u => pr1 (t.inst k u)
  | pr2 t, k, u => pr2 (t.inst k u)
  | delay t, k, u => delay (t.inst k u)
  | wait t, k, u => wait (t.inst k u)
  | watch t, k, u => watch (t.inst k u)
  | head t, k, u => head (t.inst k u)
  | tail t, k, u => tail (t.inst k u)
  | cons A t, k, u => cons A (t.inst k u)
  | case t t₁ t₂, k, u =>
      case (t.inst k u) (t₁.inst (k + 1) (u.shift 0)) (t₂.inst (k + 1) (u.shift 0))
  | recur F B s t, k, u => recur F B (s.inst (k + 1) (u.shift 0)) (t.inst k u)
  | lam t, k, u => lam (t.inst (k + 1) (u.shift 0))
  | fix t, k, u => fix (t.inst (k + 1) (u.shift 0))

/-- On a body closed at the binder and a closed argument, `inst` is `Term.subs`. -/
theorem Term.inst_eq_subs {u : Term} : u.Closed →
    ∀ {t : Term} {k}, t.ClosedAt (k + 1) → t.inst k u = t.subs [u] k := by
  intro hu t
  induction t <;> intro k C <;>
    simp only [Term.ClosedAt] at C <;> (try casesm* _ ∧ _) <;>
    simp only [Term.inst, Term.subs, hu.shift] <;>
    try (congr 1 <;> (apply_assumption; assumption))
  case var x =>
    by_cases h₁ : x < k
    · simp [h₁]
    · have h₂ : x = k := by omega
      simp [h₂]

/-- Substituting for a variable past all free variables has no effect. -/
theorem Term.inst_closedAt {t : Term} : ∀ {k u}, t.ClosedAt k → t.inst k u = t := by
  induction t <;> intro k u C <;> simp_all [Term.ClosedAt, Term.inst]

lemma Term.Closed.inst {t : Term} {k u} : t.Closed → t.inst k u = t :=
  fun C => Term.inst_closedAt (C.mono (Nat.zero_le k))

/-- Substituting for the variable a weakening made room for undoes the weakening. -/
@[simp] theorem Term.inst_shift {t : Term} : ∀ {k u}, (t.shift k).inst k u = t := by
  induction t <;> intro k u <;> simp_all [Term.shift, Term.inst]
  case var x =>
    by_cases h : x < k
    · simp [h]
    · rw [ite_eq_right h]
      simp only [Term.inst, ite_eq_right (show ¬ x + 1 < k by omega),
        ite_eq_right (show ¬ x + 1 = k by omega), Nat.add_sub_cancel]

/-- Weakening past `k` and then substituting `var k` for `k` undoes the weakening: a
context variable abstracted as a fresh one. -/
@[simp] theorem Term.shift_inst_var {t : Term} : ∀ {k}, (t.shift (k + 1)).inst k (var k) = t := by
  induction t <;> intro k <;> simp_all [Term.shift, Term.inst]
  case var x =>
    by_cases h : x < k + 1
    · rw [ite_eq_left h]
      by_cases h' : x < k
      · simp [h']
      · simp [show x = k by omega]
    · rw [ite_eq_right h]
      simp [show ¬ x + 1 < k by omega, show x + 1 ≠ k by omega]

/-- Two weakenings commute (`c ≤ d`). -/
theorem Term.shift_shift {t : Term} : ∀ {c d}, c ≤ d →
    (t.shift c).shift (d + 1) = (t.shift d).shift c := by
  induction t <;> intro c d h <;> simp only [Term.shift] <;>
    (try simp_all only [Nat.add_le_add_iff_right])
  case var x =>
    by_cases h₁ : x < c
    · simp [h₁, show x < d by omega, show x < d + 1 by omega]
    · by_cases h₂ : x < d
      · simp [h₁, h₂, show x + 1 < d + 1 by omega]
      · simp [h₁, h₂, show ¬ x + 1 < d + 1 by omega, show ¬ x + 1 < c by omega]

/-- Weakening commutes with a substitution for a variable below the weakened position. -/
theorem Term.shift_inst {s : Term} : ∀ {k c e}, k ≤ c →
    (s.inst k e).shift c = (s.shift (c + 1)).inst k (e.shift c) := by
  induction s <;> intro k c e h <;> simp only [Term.shift, Term.inst] <;>
    (try simp_all only [Nat.add_le_add_iff_right, Term.shift_shift (Nat.zero_le _)])
  case var x =>
    by_cases h₁ : x < k
    · simp [h₁, show x < c + 1 by omega, show x < c by omega]
    · by_cases h₂ : x = k
      · subst h₂; simp [show x < c + 1 by omega]
      · by_cases h₃ : x < c + 1
        · simp [h₁, h₂, h₃, show x - 1 < c by omega]
        · simp [h₁, h₂, h₃, show ¬ x - 1 < c by omega, show ¬ x + 1 < k by omega,
            show x + 1 ≠ k by omega]; omega

/-- A term weakened past variable `1` does not use it. -/
theorem Term.inst_shift_shift {t e u : Term} : e.shift 1 = e →
    (((t.shift 1).shift 1).inst 0 e).inst 1 u = (t.shift 1).inst 0 e := by
  intro he
  have h : ((t.shift 1).shift 1).inst 0 e = ((t.shift 1).inst 0 e).shift 1 := by
    rw [Term.shift_inst (Nat.zero_le 1), he, Term.shift_shift (le_refl 1)]
  rw [h, Term.inst_shift]

/-- Typing of a single substitution. -/
lemma HasType.inst : ∀ {Γ₁ : Ctx} {b B u},
    (Γ₁ ++ A :: Γ₂) ⊢[Δ, H] b ⦂ B → (Γ₁ ++ Γ₂) ⊢[Δ, H] u ⦂ A →
    (Γ₁ ++ Γ₂) ⊢[Δ, H] b.inst Γ₁.length u ⦂ B := by
  intro Γ₁ b
  induction b generalizing Γ₁ <;> intro B u T Tu <;> simp only [Term.inst]
  case lam ih =>
    cases T with | lam W T' => exact HasType.lam W (ih (Γ₁ := _ :: Γ₁) T' Tu.shift0)
  case fix ih =>
    cases T with | fix W T' => exact HasType.fix W (ih (Γ₁ := _ :: Γ₁) T' Tu.shift0)
  case case ih ih₁ ih₂ =>
    cases T with | case W₁ W₂ T₀ T₁ T₂ =>
    exact HasType.case W₁ W₂ (ih T₀ Tu)
      (ih₁ (Γ₁ := _ :: Γ₁) T₁ Tu.shift0) (ih₂ (Γ₁ := _ :: Γ₁) T₂ Tu.shift0)
  case recur ih₁ ih₂ =>
    cases T with | recur W₁ W₂ T₁ T₂ =>
    exact HasType.recur W₁ W₂ (ih₁ (Γ₁ := _ :: Γ₁) T₁ Tu.shift0) (ih₂ T₂ Tu)
  case var x =>
    cases T with | var L =>
    by_cases h : x < Γ₁.length
    · rw [ite_eq_left h]
      rw [List.getElem?_append_left h] at L
      exact HasType.var (by rw [List.getElem?_append_left h]; exact L)
    by_cases h' : x = Γ₁.length
    · subst h'
      rw [ite_eq_right h, ite_eq_left rfl]
      rw [List.getElem?_append_right (by omega), Nat.sub_self, List.getElem?_cons_zero] at L
      cases L
      exact Tu
    · rw [ite_eq_right h, ite_eq_right h']
      rw [List.getElem?_append_right (by omega),
        show x - Γ₁.length = (x - Γ₁.length - 1) + 1 by omega, List.getElem?_cons_succ] at L
      exact HasType.var (by
        rw [List.getElem?_append_right (by omega),
          show x - 1 - Γ₁.length = x - Γ₁.length - 1 by omega]
        exact L)
  all_goals (cases T; constructor <;> first | assumption | (apply_assumption <;> assumption))

/-- Instantiating and then closing is closing with the instance in front. -/
theorem Term.inst_subs {γ : List Term} (hγ : ∀ v ∈ γ, v.Closed) {u' : Term} :
    u'.Closed → ∀ {t u : Term} {k : Nat}, t.ClosedAt (k + γ.length + 1) → u.subs γ k = u' →
      (t.inst k u).subs γ k = t.subs (u' :: γ) k := by
  intro hu' t
  induction t <;> intro u k C hu <;>
    simp only [Term.ClosedAt] at C <;> simp only [Term.inst, Term.subs]
  case var x =>
    by_cases h₁ : x < k
    · simp [h₁]
    by_cases h₂ : x = k
    · subst h₂; simp [hu]
    · obtain ⟨n, rfl⟩ : ∃ n, x = k + n + 1 := ⟨x - k - 1, by omega⟩
      have hlen : n < γ.length := by omega
      simp [h₂, show ¬ (k + n + 1 < k) by omega, show k + n + 1 - 1 = k + n by omega,
        show ¬ (k + n < k) by omega, show k + n - k = n by omega,
        show k + n + 1 - k = n + 1 by omega, hlen]
  all_goals
    (try (have hu2 : (u.shift 0).subs γ (k + 1) = u' := by
            rw [Term.subs_shift_le hγ (Nat.zero_le _), hu, hu'.shift]))
  all_goals
    first
      | rfl
      | (congr 1 <;>
          (apply_assumption <;> first
            | exact hu
            | exact hu2
            | exact C
            | exact C.1
            | exact C.2
            | exact C.2.1
            | exact C.2.2
            | exact C.mono (by omega)
            | exact C.1.mono (by omega)
            | exact C.2.1.mono (by omega)
            | exact C.2.2.mono (by omega)))

-------------------------------------
-- Weakening by several variables  --
-------------------------------------

/-- `t.shiftN n` weakens `t` by `n` variables at the front. -/
def Term.shiftN : Nat → Term → Term
  | 0, t => t
  | n + 1, t => (Term.shiftN n t).shift 0

@[simp] lemma Term.shiftN_zero {t} : Term.shiftN 0 t = t := rfl

@[simp] lemma Term.shiftN_succ {n t} : Term.shiftN (n + 1) t = (Term.shiftN n t).shift 0 := rfl

lemma HasType.shiftN {H Δ Γ A} {t : Term} :
    ∀ (Γ' : Ctx), (Γ ⊢[Δ, H] t ⦂ A) → (Γ' ++ Γ) ⊢[Δ, H] t.shiftN Γ'.length ⦂ A
  | [], T => T
  | _ :: Γ', T => (HasType.shiftN Γ' T).shift0

---------------------------------
-- Simultaneous substitution   --
---------------------------------

/-- `t.substs σ` substitutes `σ[k]` for variable `k` of `t` (a context of `|σ|`
variables) as iterated single substitutions, each term weakened past the variables
still to be substituted. -/
def Term.substs : List Term → Term → Term
  | [], t => t
  | u :: σ, t => Term.substs σ (t.inst 0 (u.shiftN σ.length))

@[simp] lemma Term.substs_nil {t} : Term.substs [] t = t := rfl

@[simp] lemma Term.substs_cons {u : Term} {σ : List Term} {t : Term} :
    Term.substs (u :: σ) t = Term.substs σ (t.inst 0 (u.shiftN σ.length)) := rfl
