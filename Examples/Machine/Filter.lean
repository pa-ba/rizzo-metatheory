import Examples.Machine.Common

/-!
The `filter` example machine execution
-/

open Term RizzoNotation

variable (Δ : ChanCtx)


---------------
-- init step --
---------------

/-- `map p ▹ xs` for the test `p` of `filter isEven`; `▹` evaluates `map p` now. -/
valdef mapMaybeTail : MVal :=
  delay (λ s . let x = head s in let xs = tail s in
      (λ x . if isEven x then just x else nothing) x ::{MaybeT NatTy}
        (delay (λ r' . r' (λ x . if isEven x then just x else nothing))
          ⊛ delay (map {MaybeT NatTy}) ⧁ xs))
    ⧁ sigTail NatTy κ₁

valdef mkSigWatch : MVal :=
  delay ((λ f a . a ::{NatTy} f (watch (loc 1))) (mkSig {NatTy})) ⧁ watch (loc 1)


def η_filter₀ : Heap :=
  ((∅ : Heap).concat 2 (mksig NatTy n0 false mkSigWatch)
      (by fresh_loc)).concat
    1 (mksig (MaybeT NatTy) (MVal.in2 MVal.unit) false mapMaybeTail)
      (by fresh_loc)

theorem filter_init :
    (Term.filterProg, Δ) init⟹ (MVal.loc 2, η_filter₀, Δ) := by
  apply InitStep.init
  eval_refl

------------
-- step 1 --
------------

valdef mapTailA : MVal :=
  delay ((λ g . g (λ x . if isEven x then just x else nothing)) (map {MaybeT NatTy}))
    ⧁ tail (loc 3)

def η_filter₁ : Heap :=
  ((((∅ : Heap).concat 2 (mksig NatTy n0 false mkSigWatch) (by fresh_loc)).concat
      1 (mksig (MaybeT NatTy) (MVal.in2 MVal.unit) true (MVal.tail 4)) (by fresh_loc)).concat
      4 (mksig (MaybeT NatTy) (MVal.in2 MVal.unit) false mapTailA) (by fresh_loc)).concat
      3 (mksig NatTy n1 false (sigTail NatTy κ₁)) (by fresh_loc)

theorem filter_react₁ :
    (MVal.loc 2, η_filter₀, Δ) [κ₁ ↦ n1]⟹ (MVal.loc 2, η_filter₁, Δ) := by
  react_refl η_filter₀

------------
-- step 2 --
------------

def η_filter₂ : Heap :=
  (((((((∅ : Heap).concat 2 (mksig NatTy n2 true (MVal.tail 7)) (by fresh_loc)).concat
      7 (mksig NatTy n2 false mkSigWatch) (by fresh_loc)).concat
      1 (mksig (MaybeT NatTy) (MVal.in1 n2) true (MVal.tail 6)) (by fresh_loc)).concat
      4 (mksig (MaybeT NatTy) (MVal.in1 n2) true (MVal.tail 6)) (by fresh_loc)).concat
      6 (mksig (MaybeT NatTy) (MVal.in1 n2) false mapTailA) (by fresh_loc)).concat
      3 (mksig NatTy n2 true (MVal.tail 5)) (by fresh_loc)).concat
      5 (mksig NatTy n2 false (sigTail NatTy κ₁)) (by fresh_loc)

theorem filter_react₂ :
    (MVal.loc 2, η_filter₁, Δ) [κ₁ ↦ n2]⟹ (MVal.loc 2, η_filter₂, Δ) := by
  react_refl η_filter₁

-----------------------------
-- full reactive execution --
-----------------------------

/-- The whole run of the `filter` program on the events of the paper. -/
theorem filter_run :
    (Term.filterProg, Δ_nats)
      [ [κ₁ ↦ n2, κ₁ ↦ n1] ]⟹+ (MVal.loc 2, η_filter₂, Δ_nats) := by
  have e1 : ⊢[Δ_nats] (κ₁ ↦ n1) ⦂Event := ⟨NatTy, by rfl, by type_check⟩
  have e2 : ⊢[Δ_nats] (κ₁ ↦ n2) ⦂Event := ⟨NatTy, by rfl, by type_check⟩
  exact Steps.react (Steps.react
      (Steps.init (filter_init Δ_nats))
      e1 (filter_react₁ Δ_nats))
      e2 (filter_react₂ Δ_nats)
