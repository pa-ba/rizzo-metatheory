import Examples.Machine.Common

/-!
The `switch` example machine execution.
-/

open Term RizzoNotation

variable (Δ : ChanCtx)


---------------
-- init step --
---------------

valdef swTail : MVal :=
  delay ((λ r' y . case y of left z . r' z (~(sigTail NatTy κ₂).val)
                          | right d' . d'
                          | both _ d' . d')
          (~(Term.switch NatTy)))
    ⧁ select (tail (loc 1)) (~(sigTail NatTy κ₂).val)

def η_switch₀ : Heap :=
  ((∅ : Heap).concat 2 (mksig NatTy n0 false swTail) (by fresh_loc)).concat
    1 (mksig NatTy n0 false (sigTail NatTy κ₁)) (by fresh_loc)

theorem switch_init :
    (Term.switchProg, Δ) init⟹ (MVal.loc 2, η_switch₀, Δ) := by
  apply InitStep.init
  eval_refl

------------
-- step 1 --
------------

def η_switch₁ : Heap :=
  ((((∅ : Heap).concat 2 (mksig NatTy n1 true (MVal.tail 4)) (by fresh_loc)).concat
    4 (mksig NatTy n1 false swTail) (by fresh_loc)).concat
    1 (mksig NatTy n1 true (MVal.tail 3)) (by fresh_loc)).concat
    3 (mksig NatTy n1 false (sigTail NatTy κ₁)) (by fresh_loc)

theorem switch_react₁ :
    (MVal.loc 2, η_switch₀, Δ) [κ₁ ↦ n1]⟹ (MVal.loc 2, η_switch₁, Δ) := by
  react_refl η_switch₀

------------
-- step 2 --
------------

def η_switch₂ : Heap :=
  ((((((∅ : Heap).concat 2 (mksig NatTy n2 true (MVal.tail 6)) (by fresh_loc)).concat
    4 (mksig NatTy n2 true (MVal.tail 6)) (by fresh_loc)).concat
    6 (mksig NatTy n2 false swTail) (by fresh_loc)).concat
    1 (mksig NatTy n2 true (MVal.tail 5)) (by fresh_loc)).concat
    3 (mksig NatTy n2 true (MVal.tail 5)) (by fresh_loc)).concat
    5 (mksig NatTy n2 false (sigTail NatTy κ₁)) (by fresh_loc)

theorem switch_react₂ :
    (MVal.loc 2, η_switch₁, Δ) [κ₁ ↦ n2]⟹ (MVal.loc 2, η_switch₂, Δ) := by
  react_refl η_switch₁

------------
-- step 3 --
------------

def η_switch₃ : Heap :=
  (((((((∅ : Heap).concat 2 (mksig NatTy n5 true (MVal.tail 7)) (by fresh_loc)).concat
    4 (mksig NatTy n5 true (MVal.tail 7)) (by fresh_loc)).concat
    6 (mksig NatTy n5 true (MVal.tail 7)) (by fresh_loc)).concat
    7 (mksig NatTy n5 false (sigTail NatTy κ₂)) (by fresh_loc)).concat
    1 (mksig NatTy n2 false (MVal.tail 5)) (by fresh_loc)).concat
    3 (mksig NatTy n2 false (MVal.tail 5)) (by fresh_loc)).concat
    5 (mksig NatTy n2 false (sigTail NatTy κ₁)) (by fresh_loc)

theorem switch_react₃ :
    (MVal.loc 2, η_switch₂, Δ) [κ₂ ↦ n5]⟹ (MVal.loc 2, η_switch₃, Δ) := by
  react_refl η_switch₂

------------
-- step 4 --
------------

def η_switch₄ : Heap :=
  ((((((((∅ : Heap).concat 2 (mksig NatTy n5 false (MVal.tail 7)) (by fresh_loc)).concat
    4 (mksig NatTy n5 false (MVal.tail 7)) (by fresh_loc)).concat
    6 (mksig NatTy n5 false (MVal.tail 7)) (by fresh_loc)).concat
    7 (mksig NatTy n5 false (sigTail NatTy κ₂)) (by fresh_loc)).concat
    1 (mksig NatTy n3 true (MVal.tail 8)) (by fresh_loc)).concat
    3 (mksig NatTy n3 true (MVal.tail 8)) (by fresh_loc)).concat
    5 (mksig NatTy n3 true (MVal.tail 8)) (by fresh_loc)).concat
    8 (mksig NatTy n3 false (sigTail NatTy κ₁)) (by fresh_loc)

theorem switch_react₄ :
    (MVal.loc 2, η_switch₃, Δ) [κ₁ ↦ n3]⟹ (MVal.loc 2, η_switch₄, Δ) := by
  react_refl η_switch₃

-----------------------------
-- full reactive execution --
-----------------------------

/-- The whole run of the `switch` program on the events of the paper. -/
theorem switch_run :
    (Term.switchProg, Δ_nats)
      [ [κ₁ ↦ n3, κ₂ ↦ n5, κ₁ ↦ n2, κ₁ ↦ n1] ]⟹+ (MVal.loc 2, η_switch₄, Δ_nats) := by
  have e1 : ⊢[Δ_nats] (κ₁ ↦ n1) ⦂Event := ⟨NatTy, by rfl, by type_check⟩
  have e2 : ⊢[Δ_nats] (κ₁ ↦ n2) ⦂Event := ⟨NatTy, by rfl, by type_check⟩
  have e3 : ⊢[Δ_nats] (κ₂ ↦ n5) ⦂Event := ⟨NatTy, by rfl, by type_check⟩
  have e4 : ⊢[Δ_nats] (κ₁ ↦ n3) ⦂Event := ⟨NatTy, by rfl, by type_check⟩
  exact Steps.react (Steps.react (Steps.react (Steps.react
      (Steps.init (switch_init Δ_nats))
      e1 (switch_react₁ Δ_nats))
      e2 (switch_react₂ Δ_nats))
      e3 (switch_react₃ Δ_nats))
      e4 (switch_react₄ Δ_nats)
