import AsyncRaTT.Types
import Mathlib.Data.Finset.Defs

/-!
The syntax of Async RaTT terms (Fig. 2 of the Async RaTT paper) and
renaming of variables.
-/

namespace AsyncRaTT

abbrev Chan := Nat

/-- Heap locations; a location carries its clock `cl(l)`, a finite set of channels. -/
structure Loc : Type where
  clock : Finset Chan
  idx : Nat
deriving DecidableEq

----------------------------------------------------
-- The syntax of Async RaTT terms                 --
-- (s, t and θ in Fig. 2)                         --
----------------------------------------------------

/-
De Bruijn indices. Unlike the paper, `into` and `recNat` carry type
annotations (needed by the translation to Rizzo), and there are no pull
channels (no `read`). `loc` and `dfix` are untypable, for the semantics only.
-/

mutual

inductive Term : Type where
  | var : Nat → Term
  | unit : Term
  | zero : Term
  | suc : Term → Term
  /-- `recNat A s t u` is `rec_Nat(s, x y. t, u)` of result type `A`;
  in `t`, `y` is `var 0` and `x` is `var 1`. -/
  | recNat : Typ → Term → Term → Term → Term
  | lam : Term → Term
  | app : Term → Term → Term
  | pair : Term → Term → Term
  | pr1 : Term → Term
  | pr2 : Term → Term
  | in1 : Term → Term
  | in2 : Term → Term
  | case : Term → Term → Term → Term
  /-- `letin s t` is `let x = s in t`. -/
  | letin : Term → Term → Term
  /-- `delay θ t` is `delay_θ t`. -/
  | delay : ClockExp → Term → Term
  | adv : Term → Term
  /-- `advA t` is `adv∀ t`. -/
  | advA : Term → Term
  | select : Term → Term → Term
  | never : Term
  | wait : Chan → Term
  | box : Term → Term
  | unbox : Term → Term
  | fix : Term → Term
  /-- `into A t` constructs a signal of type `Sig A`. -/
  | into : Typ → Term → Term
  | out : Term → Term
  /-- A heap location (only used by the operational semantics). -/
  | loc : Loc → Term
  /-- `dfix t` is `dfix x.t`, where `x` is `var 0` (only used by the
  operational semantics). -/
  | dfix : Term → Term

/-- Clock expressions. -/
inductive ClockExp : Type where
  /-- The clock expression `cl(t)`. -/
  | cl : Term → ClockExp
  /-- The clock expression `θ ⊔ θ'`. -/
  | union : ClockExp → ClockExp → ClockExp

end

open Term

------------
-- Values --
------------

def Term.IsValue : Term → Prop
  | var _ | unit | zero | lam _ | wait _ | box _ | loc _ | dfix _ => True
  | suc v | in1 v | in2 v | into _ v => v.IsValue
  | pair v w => v.IsValue ∧ w.IsValue
  | _ => False

--------------
-- Renaming --
--------------

/-- Lift a renaming under a binder. -/
def Ren.lift (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => ρ n + 1

mutual

def Term.rename (ρ : Nat → Nat) : Term → Term
  | var x => var (ρ x)
  | unit => unit
  | zero => zero
  | suc t => suc (t.rename ρ)
  | recNat A s t u => recNat A (s.rename ρ) (t.rename (Ren.lift (Ren.lift ρ))) (u.rename ρ)
  | lam t => lam (t.rename (Ren.lift ρ))
  | app s t => app (s.rename ρ) (t.rename ρ)
  | pair s t => pair (s.rename ρ) (t.rename ρ)
  | pr1 t => pr1 (t.rename ρ)
  | pr2 t => pr2 (t.rename ρ)
  | in1 t => in1 (t.rename ρ)
  | in2 t => in2 (t.rename ρ)
  | case t t1 t2 => case (t.rename ρ) (t1.rename (Ren.lift ρ)) (t2.rename (Ren.lift ρ))
  | letin s t => letin (s.rename ρ) (t.rename (Ren.lift ρ))
  | delay θ t => delay (θ.rename ρ) (t.rename ρ)
  | adv t => adv (t.rename ρ)
  | advA t => advA (t.rename ρ)
  | select s t => select (s.rename ρ) (t.rename ρ)
  | never => never
  | wait κ => wait κ
  | box t => box (t.rename ρ)
  | unbox t => unbox (t.rename ρ)
  | fix t => fix (t.rename (Ren.lift ρ))
  | into A t => into A (t.rename ρ)
  | out t => out (t.rename ρ)
  | loc l => loc l
  | dfix t => dfix (t.rename (Ren.lift ρ))

def ClockExp.rename (ρ : Nat → Nat) : ClockExp → ClockExp
  | .cl t => .cl (t.rename ρ)
  | .union θ θ' => .union (θ.rename ρ) (θ'.rename ρ)

end

end AsyncRaTT
