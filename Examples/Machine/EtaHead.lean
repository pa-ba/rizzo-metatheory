import Examples.Machine.HeadRuns

/-!
A counterexample to function extensionality as a rule of the theory: its
premise holds between `f (head xs)` and its η-expansion, but the two are
told apart, since the application reads the heap once and the expansion
each time it is applied (Fig. 26 of the paper).
-/

open Term Typ RizzoNotation

---------------------------------------
-- A function and its η-expansion    --
---------------------------------------

/-- `f (head xs)` for `f = λ n . λ _ . n`: not stable, and not reduced by
`beta` since `f` uses its argument under a `λ`. -/
def Term.etaHeadS : Term := app (lam (lam (var 1))) (head x₀)

/-- Its η-expansion `λ y . f (head xs) y`, as `eta` builds it. -/
def Term.etaHeadT : Term := lam (app (etaHeadS.shift 0) x₀)

lemma HasType.etaHeadS {Δ} : [BoolT.sig] ⊢[Δ] Term.etaHeadS ⦂ 𝟭 ⟶ BoolT := by
  type_check [Term.etaHeadS]

---------------------
-- The program     --
---------------------

/-- `xs`: `false`, and `true` from the first event on `κ₁` on. -/
termdef Term.etaHeadXs : Term :=
  false ::{BoolT} (delay (λ _ . true ::{BoolT} never) ⧁ wait (chan κ₁))

/-- Binds the hole as `g` now and applies it on the first event on `κ₁`. -/
termdef Term.etaHeadK : Term :=
  λ g . false ::{BoolT} (delay (λ _ . g unit ::{BoolT} never) ⧁ wait (chan κ₁))

/-- `let xs = etaHeadXs in etaHeadK ([·] xs)`, the hole being variable `0`. -/
def Term.etaHeadProg : Term := letIn etaHeadXs (app etaHeadK (app (var 1) (var 0)))

lemma HasType.etaHeadXs {Δ : ChanCtx} : 𝟭 ∈ Δ.lookup κ₁ → ⊢[Δ] Term.etaHeadXs ⦂ BoolT.sig := by
  intro hκ
  type_check [Term.etaHeadXs]

/-- `f (head xs) = λ y . f (head xs) y` fails: the sides show `false` and
`true` after one event on `κ₁`. -/
theorem etaHead_not_derivable :
    Refuted Δ_heads [BoolT.sig] Term.etaHeadS Term.etaHeadT (𝟭 ⟶ BoolT) := by
  exact .of_heads (k := Term.etaHeadProg) (B := BoolT) (τ := τ_one) (h₁ := in2 unit)
    (h₂ := in1 unit) ⟨HasType.etaHeadS, by heads_tc [Term.etaHeadT, Term.etaHeadS]⟩
    (by heads_tc [Term.etaHeadProg, Term.etaHeadXs, Term.etaHeadK])

/-- Function extensionality is not admissible: its premise holds for
`f (head xs)` and its η-expansion, its conclusion is refuted. -/
theorem funext_not_admissible :
    ¬ ∀ {Γ : Ctx} {s t : Term} {A B : Typ},
      ((A :: Γ) ⊢[Δ_heads] Term.app (s.shift 0) x₀ = Term.app (t.shift 0) x₀ ⦂ B) →
      (Γ ⊢[Δ_heads] s = t ⦂ A ⟶ B) :=
  fun ext => etaHead_not_derivable.not_derivable (ext
    (Equality.EqJ.etaExpand_app .unit HasType.etaHeadS))
