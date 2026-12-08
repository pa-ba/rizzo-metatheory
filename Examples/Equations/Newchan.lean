import Rizzo.Equality.Calc

/-!
Laws about the allocation of channels. None needs a rule about `newchan`:
the allocation laws are β for a variable used at most once, and now
(`beta`), so they hold of any computation in place of `newchan`.
The function variable `k` stands for any body.
-/

open Term Typ EqCalc

variable {Δ : ChanCtx}

namespace Equality

-- from here on `case`, `fix` and `recur` are keywords
open RizzoNotation

-----------------------------------
-- Allocations                   --
-----------------------------------

/-- `let c = newchan in y = y`. -/
theorem newchan_drop {A B : Typ} : A.Closed → [y : B] ⊢[Δ] (let c = newchan {A} in y) = y ⦂ B := by
  intro hA
  eq_calc y ⊢
      let c = newchan {A} in y
    = { beta }
      y

/-- `let c = newchan in k c = k newchan`. -/
theorem newchan_float {A B : Typ} : A.Closed →
    [k : Typ.chan A ⟶ B] ⊢[Δ] (let c = newchan {A} in k c) = k (newchan {A}) ⦂ B := by
  intro hA
  eq_calc k ⊢
      let c = newchan {A} in k c
    = { beta }
      k (newchan {A})

/-- `let c = newchan in wait c = wait newchan`. -/
theorem newchan_wait {A : Typ} : A.Closed →
    ⊢[Δ] [rz| let c = newchan {A} in wait c] = [rz| wait (newchan {A})] ⦂ Ⓔ A := by
  intro hA
  eq_calc ⊢
      let c = newchan {A} in wait c
    = { beta }
      wait (newchan {A})

/-- `let a = newchan in let b = newchan in k a b
= let b = newchan in let a = newchan in k a b`. -/
theorem newchan_swap {A B C : Typ} : A.Closed → B.Closed →
    [k : Typ.chan A ⟶ Typ.chan B ⟶ C] ⊢[Δ]
      (let a = newchan {A} in let b = newchan {B} in k a b) =
        (let b = newchan {B} in let a = newchan {A} in k a b) ⦂ C := by
  intro hA hB
  eq_calc k ⊢
      let a = newchan {A} in let b = newchan {B} in k a b
    = { beta }
      k (newchan {A}) (newchan {B})
    = { beta }
      let b = newchan {B} in let a = newchan {A} in k a b

/-- `let b = newchan in let a = newchan in (a, b) = (newchan, newchan)`. -/
theorem newchan_pair {A B : Typ} : A.Closed → B.Closed →
    ⊢[Δ] [rz| let b = newchan {B} in let a = newchan {A} in (a, b)] =
      [rz| (newchan {A}, newchan {B})] ⦂ Typ.chan A ⨂ Typ.chan B := by
  intro hA hB
  eq_calc ⊢
      let b = newchan {B} in let a = newchan {A} in (a, b)
    = { beta }
      (newchan {A}, newchan {B})

-----------------------------------
-- Duplication at a value type   --
-----------------------------------

/-- `let x = k unit in (x, x) = (k unit, k unit)` at a value type, by
`beta_value`; it fails at a channel type (`appDup_not_derivable`). -/
theorem dup_value {A : Typ} : A.Closed → A.IsValueType →
    [k : 𝟭 ⟶ A] ⊢[Δ] (let x = k unit in (x, x)) = (k unit, k unit) ⦂ A ⨂ A := by
  intro hA hD
  eq_calc k ⊢
      let x = k unit in (x, x)
    = { beta_value }
      (k unit, k unit)

end Equality
