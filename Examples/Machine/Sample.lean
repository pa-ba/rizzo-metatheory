import Examples.Machine.Common

/-!
The `sample` example machine execution.
-/

open Term RizzoNotation

variable (Δ : ChanCtx)

/-- `'a', 'b' : Char` as runtime values. -/
abbrev ca : MVal := ⟨Term.char 'a', Term.numeral_isMValue _⟩
abbrev cb : MVal := ⟨Term.char 'b', Term.numeral_isMValue _⟩

/-- The input channels `κ₁ : Chan Nat` and `κ₂ : Chan Char`. -/
def Δ_sample : ChanCtx :=
  ((∅ : ChanCtx).concat κ₁ NatTy (by fresh_loc)).concat κ₂ CharTy (by fresh_loc)

---------------
-- init step --
---------------

valdef sampleTail : MVal :=
  delay ((λ g . g (λ b . (head (loc 2), b))) (map {CharTy ⨂ NatTy})) ⧁ tail (loc 1)

def η_sample₀ : Heap :=
  (((∅ : Heap).concat 3 (mksig (CharTy ⨂ NatTy) (MVal.pair ca n0) false sampleTail)
        (by fresh_loc)).concat
      2 (mksig CharTy ca false (sigTail CharTy κ₂)) (by fresh_loc)).concat
    1 (mksig NatTy n0 false (sigTail NatTy κ₁)) (by fresh_loc)

set_option maxRecDepth 2000 in
theorem sample_init :
    (Term.sampleProg, Δ) init⟹ (MVal.loc 3, η_sample₀, Δ) := by
  apply InitStep.init
  eval_refl

------------
-- step 1 --
------------

def η_sample₁ : Heap :=
  (((((∅ : Heap).concat 3 (mksig (CharTy ⨂ NatTy) (MVal.pair ca n1) true (MVal.tail 5))
        (by fresh_loc)).concat
      5 (mksig (CharTy ⨂ NatTy) (MVal.pair ca n1) false sampleTail) (by fresh_loc)).concat
      2 (mksig CharTy ca false (sigTail CharTy κ₂)) (by fresh_loc)).concat
      1 (mksig NatTy n1 true (MVal.tail 4)) (by fresh_loc)).concat
      4 (mksig NatTy n1 false (sigTail NatTy κ₁)) (by fresh_loc)

theorem sample_react₁ :
    (MVal.loc 3, η_sample₀, Δ) [κ₁ ↦ n1]⟹ (MVal.loc 3, η_sample₁, Δ) := by
  react_refl η_sample₀

------------
-- step 2 --
------------

def η_sample₂ : Heap :=
  ((((((∅ : Heap).concat 3 (mksig (CharTy ⨂ NatTy) (MVal.pair ca n1) false (MVal.tail 5))
        (by fresh_loc)).concat
      5 (mksig (CharTy ⨂ NatTy) (MVal.pair ca n1) false sampleTail) (by fresh_loc)).concat
      2 (mksig CharTy cb true (MVal.tail 6)) (by fresh_loc)).concat
      6 (mksig CharTy cb false (sigTail CharTy κ₂)) (by fresh_loc)).concat
      1 (mksig NatTy n1 false (MVal.tail 4)) (by fresh_loc)).concat
      4 (mksig NatTy n1 false (sigTail NatTy κ₁)) (by fresh_loc)

set_option maxRecDepth 2000 in
theorem sample_react₂ :
    (MVal.loc 3, η_sample₁, Δ) [κ₂ ↦ cb]⟹ (MVal.loc 3, η_sample₂, Δ) := by
  react_refl η_sample₁


------------
-- step 3 --
------------

def η_sample₃ : Heap :=
  ((((((((∅ : Heap).concat 3 (mksig (CharTy ⨂ NatTy) (MVal.pair cb n2) true (MVal.tail 8))
        (by fresh_loc)).concat
      5 (mksig (CharTy ⨂ NatTy) (MVal.pair cb n2) true (MVal.tail 8)) (by fresh_loc)).concat
      8 (mksig (CharTy ⨂ NatTy) (MVal.pair cb n2) false sampleTail) (by fresh_loc)).concat
      2 (mksig CharTy cb false (MVal.tail 6)) (by fresh_loc)).concat
      6 (mksig CharTy cb false (sigTail CharTy κ₂)) (by fresh_loc)).concat
      1 (mksig NatTy n2 true (MVal.tail 7)) (by fresh_loc)).concat
      4 (mksig NatTy n2 true (MVal.tail 7)) (by fresh_loc)).concat
      7 (mksig NatTy n2 false (sigTail NatTy κ₁)) (by fresh_loc)

theorem sample_react₃ :
    (MVal.loc 3, η_sample₂, Δ) [κ₁ ↦ n2]⟹ (MVal.loc 3, η_sample₃, Δ) := by
  react_refl η_sample₂

-----------------------------
-- full reactive execution --
-----------------------------

/-- The whole run of the `sample` program on the events of the paper. -/
theorem sample_run :
    (Term.sampleProg, Δ_sample)
      [ [κ₁ ↦ n2, κ₂ ↦ cb, κ₁ ↦ n1] ]⟹+ (MVal.loc 3, η_sample₃, Δ_sample) := by
  have e1 : ⊢[Δ_sample] (κ₁ ↦ n1) ⦂Event := ⟨NatTy, by rfl, by type_check⟩
  have e2 : ⊢[Δ_sample] (κ₂ ↦ cb) ⦂Event := ⟨CharTy, by rfl, by type_check⟩
  have e3 : ⊢[Δ_sample] (κ₁ ↦ n2) ⦂Event := ⟨NatTy, by rfl, by type_check⟩
  exact Steps.react (Steps.react (Steps.react
      (Steps.init (sample_init Δ_sample))
      e1 (sample_react₁ Δ_sample))
      e2 (sample_react₂ Δ_sample))
      e3 (sample_react₃ Δ_sample)
