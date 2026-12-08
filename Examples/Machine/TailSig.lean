import Examples.Machine.HeadRuns

/-!
A counterexample to `tail (s :: t) = t`: a program that keeps the event
past its first tick sees `tail (s :: t)` stop (the signal `s :: t` is
updated once and never again) while `t` goes on ticking.
-/

open Term Typ RizzoNotation

---------------------
-- The two programs --
---------------------

/-- `t`: ticks on every event on `κ₁`, advancing to `false :: never`. -/
termdef Term.tailSigT : Term :=
  delay (λ _ . false ::{BoolT} never) ⧁ wait (chan κ₁)

/-- `tail (true :: t)`, which stops ticking after the first event. -/
termdef Term.tailTrue : Term := tail (true ::{BoolT} ~Term.tailSigT)

/-- Evaluates the hole now and makes it the tail after the first event. -/
termdef Term.tailSigCtx (X : Term) : Term :=
  let e = ~X in
  false ::{BoolT} (delay (λ _ . true ::{BoolT} e) ⧁ wait (chan κ₁))

/-- `tail (s :: t) = t` fails: after two events the sides show `true` and
`false`. -/
theorem tailSig_not_derivable :
    Refuted Δ_heads [] (Term.tailTrue) Term.tailSigT
      (Ⓔ BoolT.sig) := by
  exact .of_heads (k := Term.tailSigCtx (Term.var 0)) (B := BoolT) (τ := τ_two)
    (h₁ := in1 unit) (h₂ := in2 unit)
    ⟨by heads_tc [Term.tailTrue, Term.tailSigT], by heads_tc [Term.tailSigT]⟩ (by heads_tc [Term.tailSigCtx])

/-- `tailSigCtx` after taking the payload out of `μ (Ⓔ Sig Bool)`. -/
termdef Term.consTailSigCtx (X : Term) : Term :=
  Term.tailSigCtx (recur {Ⓔ BoolT.sig} {Ⓔ BoolT.sig} (p . p) ~X)

/-- `cons (tail (s :: t)) = cons t` fails at `μ α. Ⓔ (Sig Bool)`: a context
taking the payload out first tells the sides apart as before. -/
theorem consTailSig_not_derivable :
    Refuted Δ_heads []
      (Term.cons (Ⓔ BoolT.sig) (Term.tailTrue))
      (Term.cons (Ⓔ BoolT.sig) Term.tailSigT)
      (μ (Ⓔ BoolT.sig)) := by
  exact .of_heads (k := Term.consTailSigCtx (Term.var 0)) (B := BoolT) (τ := τ_two)
    (h₁ := in1 unit) (h₂ := in2 unit)
    ⟨by heads_tc [Term.tailTrue, Term.tailSigT], by heads_tc [Term.tailSigT]⟩
    (by heads_tc [Term.consTailSigCtx, Term.tailSigCtx])

/-- `tailSigCtx` after taking the head of the signal in the hole. -/
termdef Term.headTailSigCtx (X : Term) : Term :=
  Term.tailSigCtx (head ~X)

/-- `(tail (s :: t)) :: u = t :: u` fails: `::` with heads equal under
ownership is a congruence of `≗` only (`own_sig`), not of `=`, since `head`
reads the head at any later time. -/
theorem headTailSig_not_derivable :
    Refuted Δ_heads []
      (Term.sig (Ⓔ BoolT.sig) (Term.tailTrue) never)
      (Term.sig (Ⓔ BoolT.sig) Term.tailSigT never)
      ((Ⓔ BoolT.sig).sig) := by
  exact .of_heads (k := Term.headTailSigCtx (Term.var 0)) (B := BoolT) (τ := τ_two)
    (h₁ := in1 unit) (h₂ := in2 unit)
    ⟨by heads_tc [Term.tailTrue, Term.tailSigT], by heads_tc [Term.tailSigT]⟩
    (by heads_tc [Term.headTailSigCtx, Term.tailSigCtx])
