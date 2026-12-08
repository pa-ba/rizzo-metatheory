import Examples.Machine.TailSig

/-!
`mkSig` does not preserve owned equality: `mkSig e` keeps `e` past its first tick, so the
once-reading of `≗` does not pass through it. This is why `watch_map_mkSig` is stated under
`mkSig`.
-/

open Term Typ RizzoNotation

/-- Evaluates the hole now; after an event on `κ₂` watches its updates, showing the head
of the signal it then carries. -/
termdef Term.mkSigCtx (X : Term) : Term :=
  let x = ~X in
  false ::{BoolT} (delay (λ _ . true ::{BoolT} ((λ v . head v) ▹ tail x)) ⧁ wait (chan κ₂))

/-- The observer with its hole the variable `0`. -/
def Term.mkSigHole : Term := Term.mkSigCtx (Term.var 0)

/-- `q :: mkSig (tail (true :: t))`. -/
termdef Term.mkSigTailL : Term :=
  (false ::{BoolT} never) ::{BoolT.sig} mkSig {BoolT.sig} (tail (true ::{BoolT} ~Term.tailSigT))

/-- `q :: mkSig t`. -/
termdef Term.mkSigTailR : Term :=
  (false ::{BoolT} never) ::{BoolT.sig} mkSig {BoolT.sig} ~Term.tailSigT

/-- `q :: mkSig (tail (true :: t)) = q :: mkSig t` fails, although `tail (true :: t) ≗ t`:
the sides show `true` and `false`. So `mkSig (tail (true :: t)) ≗ mkSig t` is not
derivable. The events are `κ₁` (both `mkSig`s fire), `κ₂` (the observer starts watching), `κ₁`
(only `mkSig t` fires). -/
theorem mkSig_not_own_congr :
    Refuted Δ_heads [] Term.mkSigTailL Term.mkSigTailR BoolT.sig.sig := by
  exact .of_heads (k := Term.mkSigHole) (B := BoolT) (τ := τ_121) (h₁ := in1 unit)
    (h₂ := in2 unit)
    ⟨by type_check [Term.mkSigTailL, Term.tailSigT] using [HasType.mkSig],
     by type_check [Term.mkSigTailR, Term.tailSigT] using [HasType.mkSig]⟩
    (by simp only [Term.mkSigHole]; type_check [Term.mkSigCtx] using [HasType.fmapE])
