import Examples.WellTyped.Programs
import Rizzo.Util.Machine

/-!
Shared definitions for the example machine executions.
-/

open Term RizzoNotation

---------------------------------------
-- Runtime numerals used as payloads --
---------------------------------------

/-- `0, 1, 2, 3, 5 : Nat` as runtime values. -/
abbrev n0 : MVal := ⟨Term.zero, by is_value⟩
abbrev n1 : MVal := ⟨Term.succ Term.zero, by is_value⟩
abbrev n2 : MVal := ⟨Term.succ (Term.succ Term.zero), by is_value⟩
abbrev n3 : MVal := ⟨Term.succ (Term.succ (Term.succ Term.zero)), by is_value⟩
abbrev n5 : MVal :=
  ⟨Term.succ (Term.succ (Term.succ (Term.succ (Term.succ Term.zero)))), by is_value⟩

-----------------------------------
-- The shared `sig[wait κ]` tail --
-----------------------------------

valdef sigTail (D : Typ) (κ : Chan) : MVal :=
  delay ((λ f a . a ::{D} (f (wait (chan κ)))) (mkSig {D})) ⧁ wait (chan κ)

/-- Two input channels of type `Nat`. -/
def Δ_nats : ChanCtx :=
  ((∅ : ChanCtx).concat κ₁ NatTy (by fresh_loc)).concat κ₂ NatTy (by fresh_loc)
