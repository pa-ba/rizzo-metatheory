import Examples.Machine.EtaHead

/-!
A counterexample to Later-Comp with `▹` taken literally,
`f ▹ (g ▹ d) = (λ x . f (g x)) ▹ d`, for an `f` that is not stable: the
left evaluates `f` now, the right each time `d` fires (cf. `EtaHead.lean`).
-/

open Term Typ RizzoNotation

termdef Term.laterCompK : Term := λ e . false ::{BoolT} (delay (λ b . b ::{BoolT} never) ⧁ e)

/-- `f ▹ (g ▹ d)`, for `f := etaHeadS`, `g := λ x . x` and `d := wait κ₁`. -/
def Term.laterCompL : Term :=
  app (app fmapE etaHeadS) (app (app fmapE (lam x₀)) (wait (chan κ₁)))

/-- `(λ x . f (g x)) ▹ d`: the right-hand side of Later-Comp, taken literally. -/
def Term.laterCompR : Term :=
  app (app fmapE (lam (app (etaHeadS.shift 0) (app ((lam x₀).shift 0) x₀)))) (wait (chan κ₁))

/-- `let xs = etaHeadXs in laterCompK ([·] xs)`, the hole being variable `0`. -/
def Term.laterCompProg : Term := letIn etaHeadXs (app laterCompK (app (var 1) (var 0)))

/-- The instance of the literal Later-Comp is not derivable. -/
theorem laterComp_not_derivable :
    Refuted Δ_heads [BoolT.sig] Term.laterCompL Term.laterCompR (Ⓔ BoolT) := by
  exact .of_heads (k := Term.laterCompProg) (B := BoolT) (τ := τ_one) (h₁ := in2 unit)
    (h₂ := in1 unit)
    ⟨by heads_tc [Term.laterCompL, Term.etaHeadS] using [HasType.fmapE],
      by heads_tc [Term.laterCompR, Term.etaHeadS] using [HasType.fmapE]⟩
    (by heads_tc [Term.laterCompProg, Term.etaHeadXs, Term.laterCompK])

/-- Later-Comp with `▹`, taken literally, is not admissible. -/
theorem laterComp_literal_not_admissible :
    ¬ ∀ {Γ : Ctx} {A B C : Typ} {f g d : Term}, A.Closed → B.Closed → C.Closed →
      (Γ ⊢[Δ_heads] f ⦂ B ⟶ C) → (Γ ⊢[Δ_heads] g ⦂ A ⟶ B) → (Γ ⊢[Δ_heads] d ⦂ Ⓔ A) →
      (Γ ⊢[Δ_heads] app (app fmapE f) (app (app fmapE g) d) =
        app (app fmapE (lam (app (f.shift 0) (app (g.shift 0) x₀)))) d ⦂ Ⓔ C) := by
  intro rule
  have hκ : 𝟭 ∈ Δ_heads.lookup κ₁ := by rfl
  exact laterComp_not_derivable.not_derivable (rule .unit .unit (.sum .unit .unit) HasType.etaHeadS
    (.lam .unit (.var rfl)) (.wait (.chan hκ)))
