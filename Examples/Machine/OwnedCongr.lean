import Examples.Machine.MkSigOwned

/-!
Positions where `≗` has no congruence rule. At each, the two sides of a hypothetical
congruence are `tail (true :: t)` and `t` (owned-equal by `tail_sig`) under derivable owned
congruences, and the receiver of that position holds its value past a tick, as
`tailSigCtx` does. Cons or `eq_of_own` turns the hypothetical conclusion into an equation
that a run refutes.
-/

open Term Typ RizzoNotation

/-- Holds its argument as the tail of a second signal after an event on `κ₁`. -/
termdef Term.holdLater : Term :=
  λ x . false ::{BoolT} (delay (λ _ . true ::{BoolT} x) ⧁ wait (chan κ₁))

lemma HasType.holdLater {Γ Δ} : 𝟭 ∈ Δ.lookup κ₁ →
    Γ ⊢[Δ] Term.holdLater ⦂ Ⓔ BoolT.sig ⟶ BoolT.sig := by
  intro hκ
  type_check [Term.holdLater]

-----------------------------------
-- The argument of `⊛`           --
-----------------------------------

/-- `delay f ⊛ delay u` with `f = λ x _ . holdLater x`. -/
termdef Term.appAOf (U : Term) : Term :=
  delay (λ x _ . ~Term.holdLater x) ⊛ delay ~U

/-- Runs the hole at the first event on `κ₁`. -/
termdef Term.appACtx (X : Term) : Term := false ::{BoolT} (~X ⧁ wait (chan κ₁))

/-- No congruence at the argument of `⊛`: `delay (tail (true :: t)) ≗ delay t` (Own-Delay,
Tail), yet `delay f ⊛ delay (tail (true :: t)) = delay f ⊛ delay t`, which `eq_of_own` would
give at the `Ⓔ`-free type, fails. -/
theorem appA_arg_not_own_congr :
    Refuted Δ_heads [] (Term.appAOf Term.tailTrue)
      (Term.appAOf Term.tailSigT) (Ⓐ (𝟭 ⟶ BoolT.sig)) := by
  exact .of_heads (k := Term.appACtx (Term.var 0)) (B := BoolT) (τ := τ_three) (h₁ := in1 unit)
    (h₂ := in2 unit)
    ⟨by heads_tc [Term.appAOf, Term.tailSigT] using [HasType.holdLater],
      by heads_tc [Term.appAOf, Term.tailSigT] using [HasType.holdLater]⟩
    (by heads_tc [Term.appACtx])

-----------------------------------
-- The function of `⧁`           --
-----------------------------------

/-- `q :: (delay holdLater ⧁ (delay (λ _ . u) ⧁ wait κ₁))`. -/
termdef Term.appEFnOf (U : Term) : Term :=
  false ::{BoolT} (delay ~Term.holdLater ⧁ (delay (λ _ . ~U) ⧁ wait (chan κ₁)))

/-- No congruence at the function of `⧁`: `delay (λ _ . tail (true :: t)) ≗ delay (λ _ . t)`
(Own-Delay, own_lam, Tail), but the delivered value is bound by the next consumer; under
`delay holdLater ⧁ ·` (own_appE) and Cons the conclusion gives this equation, which fails. -/
theorem appE_fn_not_own_congr :
    Refuted Δ_heads [] (Term.appEFnOf Term.tailTrue)
      (Term.appEFnOf Term.tailSigT) BoolT.sig := by
  exact .of_heads (k := Term.var 0) (B := BoolT) (τ := τ_three) (h₁ := in1 unit) (h₂ := in2 unit)
    ⟨by heads_tc [Term.appEFnOf, Term.tailSigT] using [HasType.holdLater],
     by heads_tc [Term.appEFnOf, Term.tailSigT] using [HasType.holdLater]⟩ (by heads_tc)

-----------------------------------
-- The body of `fix`             --
-----------------------------------

/-- `q :: fix r . tail (true :: (delay f ⊛ r ⧁ wait κ₁))`, `f = λ x _ . holdLater x`. -/
termdef Term.fixTailL : Term :=
  false ::{BoolT}
    (fix r . tail (true ::{BoolT} (delay (λ x _ . ~Term.holdLater x) ⊛ r ⧁ wait (chan κ₁))))

/-- `q :: fix r . delay f ⊛ r ⧁ wait κ₁`. -/
termdef Term.fixTailR : Term :=
  false ::{BoolT} (fix r . delay (λ x _ . ~Term.holdLater x) ⊛ r ⧁ wait (chan κ₁))

/-- No congruence at the body of `fix`: `tail (true :: s) ≗ s` (Tail) with `r` free in `s`,
but `r` stands for the term itself, whose next unfolding `s` holds past a tick; Cons gives
`q :: fix r . tail (true :: s) = q :: fix r . s`, which fails. -/
theorem fix_body_not_own_congr :
    Refuted Δ_heads [] Term.fixTailL Term.fixTailR BoolT.sig := by
  exact .of_heads (k := Term.var 0) (B := BoolT) (τ := τ_three) (h₁ := in1 unit) (h₂ := in2 unit)
    ⟨by heads_tc [Term.fixTailL] using [HasType.holdLater],
     by heads_tc [Term.fixTailR] using [HasType.holdLater]⟩ (by heads_tc)

-----------------------------------
-- The step of `recur`           --
-----------------------------------

/-- The step at `μ α . 𝟭 ⨁ α`: `t` at the bottom, above it the result below held past a
tick. -/
termdef Term.recStep : Term :=
  case ~(Term.var 0) of
    in1 u . ~Term.tailSigT
  | in2 q . delay (λ _ . true ::{BoolT} pr2 q) ⧁ wait (chan κ₁)

/-- Two layers. -/
termdef Term.twoLayers : Term := cons {𝟭 ⨁ α₀} (in2 (cons {𝟭 ⨁ α₀} (in1 unit)))

/-- `q :: recur (p . tail (true :: recStep)) twoLayers`. -/
termdef Term.recTailL : Term :=
  false ::{BoolT} (recur {𝟭 ⨁ α₀} {Ⓔ BoolT.sig} (p . tail (true ::{BoolT} ~Term.recStep))
    ~Term.twoLayers)

/-- `q :: recur (p . recStep) twoLayers`. -/
termdef Term.recTailR : Term :=
  false ::{BoolT} (recur {𝟭 ⨁ α₀} {Ⓔ BoolT.sig} (p . ~Term.recStep) ~Term.twoLayers)

/-- No congruence at the step of `recur`: `tail (true :: s) ≗ s` (Tail), but the result of
the layer below is an argument of the step, here held past a tick; Cons gives
`q :: recur (p . tail (true :: s)) n = q :: recur (p . s) n`, which fails at two layers. -/
theorem recur_step_not_own_congr :
    Refuted Δ_heads [] Term.recTailL Term.recTailR BoolT.sig := by
  exact .of_heads (k := Term.var 0) (B := BoolT) (τ := τ_two) (h₁ := in1 unit)
    (h₂ := in2 unit)
    ⟨by heads_tc [Term.recTailL, Term.recStep, Term.twoLayers, Term.tailSigT],
     by heads_tc [Term.recTailR, Term.recStep, Term.twoLayers, Term.tailSigT]⟩ (by heads_tc)

---------------------------------------------
-- Reductions to the argument of `app`     --
---------------------------------------------

/-- `q :: mkSig x` with `x` the variable `0`, the body of the three reductions. -/
termdef Term.mkSigBody : Term :=
  (false ::{BoolT} never) ::{BoolT.sig} mkSig {BoolT.sig} ~(Term.var 0)

/-- `let x = u in q :: mkSig x`. -/
termdef Term.letMkSig (U : Term) : Term := let x = ~U in ~Term.mkSigBody

/-- `case in1 u of in1 x . q :: mkSig x | in2 y . q :: mkSig never`. -/
termdef Term.caseMkSig (U : Term) : Term :=
  case in1 ~U of
    in1 x . ~Term.mkSigBody
  | in2 y . (false ::{BoolT} never) ::{BoolT.sig} mkSig {BoolT.sig} never

/-- `recur (p . q :: mkSig p) (cons u)` at the constant functor `Ⓔ (Sig Bool)`. -/
termdef Term.recurMkSig (U : Term) : Term :=
  recur {Ⓔ BoolT.sig} {BoolT.sig.sig} (p . ~Term.mkSigBody) (cons {Ⓔ BoolT.sig} ~U)

/-- No congruence at the right-hand side of `let`: it is the argument of an application, so
from `tail (true :: t) ≗ t` it gives `let x = tail (true :: t) in q :: mkSig x = …` (Own-Elim),
which β turns into the equation of `mkSig_not_own_congr`. -/
theorem let_rhs_not_own_congr :
    Refuted Δ_heads [] (Term.letMkSig Term.tailTrue)
      (Term.letMkSig Term.tailSigT) BoolT.sig.sig := by
  refine mkSig_not_own_congr.of_eq ?_ ?_
  · simp only [Term.letMkSig, Term.mkSigBody, Term.mkSigTailL]
    eq_step [beta]
  · simp only [Term.letMkSig, Term.mkSigBody, Term.mkSigTailR]
    eq_step [beta]

/-- No congruence at the scrutinee of `case`: from `in1 (tail (true :: t)) ≗ in1 t` (own_in1,
Tail) it gives an equation (Own-Elim) that case_in1 and β turn into the equation of
`mkSig_not_own_congr`. -/
theorem case_scrut_not_own_congr :
    Refuted Δ_heads [] (Term.caseMkSig Term.tailTrue)
      (Term.caseMkSig Term.tailSigT) BoolT.sig.sig := by
  refine mkSig_not_own_congr.of_eq ?_ ?_
  · simp only [Term.caseMkSig, Term.mkSigBody, Term.mkSigTailL]
    eq_calc ⊢
        case in1 (tail (true ::{BoolT} ~Term.tailSigT)) of
          in1 x . (false ::{BoolT} never) ::{BoolT.sig} mkSig {BoolT.sig} x
        | in2 y . (false ::{BoolT} never) ::{BoolT.sig} mkSig {BoolT.sig} never
      = { case_in1 }
        (λ x . (false ::{BoolT} never) ::{BoolT.sig} mkSig {BoolT.sig} x)
          (tail (true ::{BoolT} ~Term.tailSigT))
      = { beta }
        (false ::{BoolT} never) ::{BoolT.sig} mkSig {BoolT.sig}
          (tail (true ::{BoolT} ~Term.tailSigT))
  · simp only [Term.caseMkSig, Term.mkSigBody, Term.mkSigTailR]
    eq_calc ⊢
        case in1 ~Term.tailSigT of
          in1 x . (false ::{BoolT} never) ::{BoolT.sig} mkSig {BoolT.sig} x
        | in2 y . (false ::{BoolT} never) ::{BoolT.sig} mkSig {BoolT.sig} never
      = { case_in1 }
        (λ x . (false ::{BoolT} never) ::{BoolT.sig} mkSig {BoolT.sig} x) ~Term.tailSigT
      = { beta }
        (false ::{BoolT} never) ::{BoolT.sig} mkSig {BoolT.sig} ~Term.tailSigT

/-- No congruence at the argument of `recur`: from `cons (tail (true :: t)) ≗ cons t`
(own_cons, Tail) it gives an equation (Own-Elim) that recur_cons, `fmap` at the closed
functor and β turn into the equation of `mkSig_not_own_congr`. -/
theorem recur_arg_not_own_congr :
    Refuted Δ_heads [] (Term.recurMkSig Term.tailTrue)
      (Term.recurMkSig Term.tailSigT) BoolT.sig.sig := by
  refine mkSig_not_own_congr.of_eq ?_ ?_
  · simp only [Term.recurMkSig, Term.mkSigBody, Term.mkSigTailL]
    eq_calc ⊢
        recur {Ⓔ BoolT.sig} {BoolT.sig.sig}
          (p . (false ::{BoolT} never) ::{BoolT.sig} mkSig {BoolT.sig} p)
          (cons {Ⓔ BoolT.sig} (tail (true ::{BoolT} ~Term.tailSigT)))
      = { recur_cons }
        (λ p . (false ::{BoolT} never) ::{BoolT.sig} mkSig {BoolT.sig} p)
          ((λ f x . x) ~(Term.recurStep (Ⓔ BoolT.sig) BoolT.sig.sig Term.mkSigBody)
            (tail (true ::{BoolT} ~Term.tailSigT)))
      = { beta }
        (false ::{BoolT} never) ::{BoolT.sig} mkSig {BoolT.sig}
          (tail (true ::{BoolT} ~Term.tailSigT))
  · simp only [Term.recurMkSig, Term.mkSigBody, Term.mkSigTailR]
    eq_calc ⊢
        recur {Ⓔ BoolT.sig} {BoolT.sig.sig}
          (p . (false ::{BoolT} never) ::{BoolT.sig} mkSig {BoolT.sig} p)
          (cons {Ⓔ BoolT.sig} ~Term.tailSigT)
      = { recur_cons }
        (λ p . (false ::{BoolT} never) ::{BoolT.sig} mkSig {BoolT.sig} p)
          ((λ f x . x) ~(Term.recurStep (Ⓔ BoolT.sig) BoolT.sig.sig Term.mkSigBody)
            ~Term.tailSigT)
      = { beta }
        (false ::{BoolT} never) ::{BoolT.sig} mkSig {BoolT.sig} ~Term.tailSigT
