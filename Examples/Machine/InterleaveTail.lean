import Examples.Machine.TailSig
import Examples.Equations.Interleave

/-!
`interleave f (tail (s :: t)) u = interleave f t u` and its mirror are not
derivable: at `u := never` each gives `tail (s :: t) = t`, which is
refuted, since `never` is a unit of `interleave` at any event.
-/

open Term Typ EqCalc RizzoNotation

/-- `interleave f (tail (s :: t)) u = interleave f t u` is not derivable. -/
theorem interleave_tailL_not_derivable :
    [f : BoolT ⟶ BoolT ⟶ BoolT, s : BoolT, t : Ⓔ BoolT.sig, u : Ⓔ BoolT.sig] ⊬[Δ_heads]
      interleave f (tail (s :: t)) u = interleave f t u ⦂ Ⓔ BoolT.sig := by
  refine ⟨⟨by eq_tc, by eq_tc⟩, fun H => tailSig_not_derivable.not_derivable ?_⟩
  eq_calc ⊢
      tail (true :: ~Term.tailSigT)
    = { Equality.interleave_neverR }
      interleave (λ x y . x) (tail (true :: ~Term.tailSigT)) never
    = { H }
      interleave (λ x y . x) ~Term.tailSigT never
    = { Equality.interleave_neverR }
      ~Term.tailSigT

/-- `interleave f u (tail (s :: t)) = interleave f u t` is not derivable. -/
theorem interleave_tailR_not_derivable :
    [f : BoolT ⟶ BoolT ⟶ BoolT, s : BoolT, t : Ⓔ BoolT.sig, u : Ⓔ BoolT.sig] ⊬[Δ_heads]
      interleave f u (tail (s :: t)) = interleave f u t ⦂ Ⓔ BoolT.sig := by
  refine ⟨⟨by eq_tc, by eq_tc⟩, fun H => tailSig_not_derivable.not_derivable ?_⟩
  eq_calc ⊢
      tail (true :: ~Term.tailSigT)
    = { Equality.interleave_neverL }
      interleave (λ x y . x) never (tail (true :: ~Term.tailSigT))
    = { H }
      interleave (λ x y . x) never ~Term.tailSigT
    = { Equality.interleave_neverL }
      ~Term.tailSigT
