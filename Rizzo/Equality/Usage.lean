import Mathlib.Data.Nat.Basic
import Mathlib.Order.Basic

/-!
The usage of a variable, `0 < 1 < ω < Ω`, and its algebra.
-/

-----------------------------
-- The usage of a variable --
-----------------------------

/-- How often and when evaluation uses a variable: not at all, at most once now, any
number of times now (`many`, `ω`), or possibly later (`thunk`, `Ω`). -/
inductive Usage where
  | zero | one | many | thunk
  deriving DecidableEq, Repr

namespace Usage

def rank : Usage → Nat
  | zero => 0
  | one => 1
  | many => 2
  | thunk => 3

instance instLE : LE Usage := ⟨fun u v => u.rank ≤ v.rank⟩

instance (u v : Usage) : Decidable (u ≤ v) := inferInstanceAs (Decidable (u.rank ≤ v.rank))

instance decidableForall {P : Usage → Prop} [DecidablePred P] : Decidable (∀ u, P u) :=
  decidable_of_iff (P .zero ∧ P .one ∧ P .many ∧ P .thunk)
    ⟨fun ⟨a, b, c, d⟩ u => by cases u <;> assumption, fun h => ⟨h _, h _, h _, h _⟩⟩

/-- The usage in two computations that both run: `0 + u = u`,
`1 + 1 = 1 + ω = ω + ω = ω`, and `u + Ω = Ω`. -/
def add : Usage → Usage → Usage
  | zero, v => v
  | u, zero => u
  | thunk, _ => thunk
  | _, thunk => thunk
  | _, _ => many

instance : Add Usage := ⟨add⟩

/-- The usage in the one of two computations that runs. -/
instance : Max Usage := ⟨fun u v => if u ≤ v then v else u⟩

/-- Combines the duplicabilities of a term's parts. -/
instance : Min Usage := ⟨fun u v => if u ≤ v then u else v⟩

/-- `≤`, `max` and `min` are those of the ranks. -/
instance instLinearOrder : LinearOrder Usage :=
  LinearOrder.lift rank (by intro a b h; cases a <;> cases b <;> first | rfl | cases h)
    (by decide) (by decide)

/-- The usage in a computation that may run at a later tick: `Ω` unless `0`. -/
def later : Usage → Usage
  | zero => zero
  | _ => thunk

/-- The usage in the step of a `recur`: `u + u` if it runs only now (`now`, e.g. a
strongly polynomial functor), else `u.later`. -/
def steps (now : Prop) [Decidable now] (u : Usage) : Usage := if now then u + u else u.later

@[simp] theorem le_refl (u : Usage) : u ≤ u := Nat.le_refl _

theorem le_trans {u v w : Usage} : u ≤ v → v ≤ w → u ≤ w := Nat.le_trans

theorem le_of_eq_of_le {u v w : Usage} (h : u = v) (hv : v ≤ w) : u ≤ w := h ▸ hv

/-- `≤` by `Nat.ble`, for the kernel to decide. -/
theorem le_of_ble {u v : Usage} : Nat.ble u.rank v.rank = true → u ≤ v :=
  fun h => Nat.le_of_ble_eq_true h

theorem add_eq_zero {u v} : u + v = zero ↔ u = zero ∧ v = zero := by
  revert u v; decide

theorem max_eq_zero {u v} : max u v = zero ↔ u = zero ∧ v = zero := by
  revert u v; decide

theorem later_eq_zero {u : Usage} : u.later = zero ↔ u = zero := by
  revert u; decide

@[simp] theorem add_le_zero {u v} : u + v ≤ zero ↔ u ≤ zero ∧ v ≤ zero := by
  revert u v; decide

@[simp] theorem max_le_zero {u v} : max u v ≤ zero ↔ u ≤ zero ∧ v ≤ zero := by
  revert u v; decide

@[simp] theorem later_le_zero {u : Usage} : u.later ≤ zero ↔ u ≤ zero := by
  revert u; decide

@[simp] theorem ite_one_zero_le_zero {p : Prop} [Decidable p] :
    (if p then one else zero) ≤ zero ↔ ¬p := by
  by_cases h : p
  · simp only [h, ite_true, not_true_eq_false, iff_false]; decide
  · simp only [h, ite_false, not_false_eq_true, iff_true]; decide

theorem add_le_one {u v} : u + v ≤ one ↔ (u ≤ one ∧ v ≤ zero) ∨ (u ≤ zero ∧ v ≤ one) := by
  revert u v; decide

theorem add_le_many {u v} : u + v ≤ many ↔ u ≤ many ∧ v ≤ many := by
  revert u v; decide

theorem later_add_le_many {u v : Usage} : u.later + v ≤ many ↔ u ≤ zero ∧ v ≤ many := by
  revert u v; decide

theorem add_max_le_one {u v w} :
    u + max v w ≤ one ↔ (u ≤ one ∧ v ≤ zero ∧ w ≤ zero) ∨ (u ≤ zero ∧ v ≤ one ∧ w ≤ one) := by
  revert u v w; decide

theorem add_max_le_many {u v w} : u + max v w ≤ many ↔ u ≤ many ∧ v ≤ many ∧ w ≤ many := by
  revert u v w; decide

theorem later_le_zero_of_le_one {u : Usage} : u.later ≤ one → u.later ≤ zero := by
  revert u; decide

theorem later_le_zero_of_le_many {u : Usage} : u.later ≤ many → u.later ≤ zero := by
  revert u; decide

theorem add_le_add {u v u' v' : Usage} : u ≤ u' → v ≤ v' → u + v ≤ u' + v' := by
  revert u v u' v'; decide

theorem max_le_max {u v u' v' : Usage} : u ≤ u' → v ≤ v' → max u v ≤ max u' v' := by
  revert u v u' v'; decide

theorem later_le_later {u v : Usage} : u ≤ v → u.later ≤ v.later := by
  revert u v; decide

theorem steps_pos {p : Prop} [Decidable p] {u} : p → steps p u = u + u := fun h => ite_eq_left h

theorem steps_neg {p : Prop} [Decidable p] {u : Usage} : ¬p → steps p u = u.later := fun h =>
    ite_eq_right h

theorem steps_eq_zero {p : Prop} [Decidable p] {u} : steps p u = zero ↔ u = zero := by
  unfold steps; split <;> cases u <;> decide

@[simp] theorem steps_le_zero {p : Prop} [Decidable p] {u} : steps p u ≤ zero ↔ u ≤ zero := by
  unfold steps; split <;> cases u <;> decide

theorem steps_le_later {p : Prop} [Decidable p] {u : Usage} : steps p u ≤ u.later := by
  unfold steps; split <;> cases u <;> decide

theorem steps_le_add {p : Prop} [Decidable p] {u v : Usage} (h : p) (hu : u ≤ v) :
    steps p u ≤ v + v := by
  rw [steps_pos h]; exact add_le_add hu hu

theorem steps_le_later_of {p : Prop} [Decidable p] {u v : Usage} (hu : u ≤ v) :
    steps p u ≤ v.later :=
  le_trans steps_le_later (later_le_later hu)

theorem steps_add_le_one {p : Prop} [Decidable p] {u v} :
    steps p u + v ≤ one ↔ u ≤ zero ∧ v ≤ one := by
  unfold steps; split <;> cases u <;> cases v <;> decide

theorem add_self_le_many {u} : u + u ≤ many ↔ u ≤ many := by revert u; decide

theorem le_thunk (u : Usage) : u ≤ thunk := by revert u; decide

theorem thunk_le_iff {u} : thunk ≤ u ↔ u = thunk := by revert u; decide

theorem le_many_iff {u} : u ≤ many ↔ u ≠ thunk := by revert u; decide

theorem many_le_iff {u} : many ≤ u ↔ ¬ u ≤ one := by revert u; decide

theorem max_eq_thunk {u v} : max u v = thunk ↔ u = thunk ∨ v = thunk := by
  revert u v; decide

theorem min_eq_thunk {u v} : min u v = thunk ↔ u = thunk ∧ v = thunk := by
  revert u v; decide

theorem min_le_min {u v u' v' : Usage} : u ≤ u' → v ≤ v' → min u v ≤ min u' v' := by
  revert u v u' v'; decide

theorem le_of_le_of_eq {u v w : Usage} (hv : u ≤ v) (h : w = v) : u ≤ w := h ▸ hv

end Usage
