import Rizzo.Equality.Theory

/-!
Derived rules for the calculational proofs: instantiating a lemma stated for variables by
terms that may replace them (`SubstCond`, as β asks), and unfolding.
-/

open Term

/-- Weakening keeps the duplicability at a type. -/
lemma Term.dupAt_shiftN {A : Typ} {u : Term} : ∀ {n}, (u.shiftN n).dupAt A = u.dupAt A
  | 0 => rfl
  | _ + 1 => Term.dupAt_shift.trans Term.dupAt_shiftN

/-- The usage of a variable `0` in a term next to weakened ones, against `1`. -/
macro "usage_shifted" : tactic => `(tactic|
  (simp (disch := omega) only [Term.usage, Term.usage_shift_le, Term.usage_shift_self,
    ite_true, Usage.later] <;> decide))

namespace Equality

/-- `u ⦂ T` may replace the variable `0` of `s` and `t`: both sides use it at
most the duplicability of `u` (`Term.dupAt`), as β asks. -/
def SubstCond (T : Typ) (u s t : Term) : Prop :=
  s.usage 0 false ≤ u.dupAt T ∧ t.usage 0 false ≤ u.dupAt T

lemma SubstCond.intro {T} {u s t : Term} :
    s.usage 0 false ≤ u.dupAt T →
    t.usage 0 false ≤ u.dupAt T → SubstCond T u s t :=
  And.intro

/-- The side conditions of `EqJ.instantiate`, variable by variable: each term
is typed and satisfies `SubstCond` after the earlier substitutions. -/
def SubstOK (Δ : ChanCtx) (Γ : Ctx) : Ctx → List Term → Term → Term → Prop
  | [], [], _, _ => True
  | T :: Γ₀, u :: σ, s, t => (Γ ⊢[Δ] u ⦂ T) ∧ SubstCond T u s t ∧
      SubstOK Δ Γ Γ₀ σ (s.inst 0 (u.shiftN σ.length)) (t.inst 0 (u.shiftN σ.length))
  | _, _, _, _ => False

lemma SubstOK.nil {Δ Γ s t} : SubstOK Δ Γ [] [] s t := trivial

/-- A variable replaced by a term that may replace it. -/
lemma SubstOK.cons {Δ Γ Γ₀ T u σ} {s t : Term} : (Γ ⊢[Δ] u ⦂ T) → SubstCond T u s t →
    SubstOK Δ Γ Γ₀ σ (s.inst 0 (u.shiftN σ.length)) (t.inst 0 (u.shiftN σ.length)) →
    SubstOK Δ Γ (T :: Γ₀) (u :: σ) s t :=
  fun Tu hc h => ⟨Tu, hc, h⟩

/-- A stable term may replace a variable wherever it is used. -/
lemma SubstOK.stable {Δ Γ Γ₀ T u σ} {s t : Term} : (Γ ⊢[Δ] u ⦂ T) → u.Stable 0 →
    SubstOK Δ Γ Γ₀ σ (s.inst 0 (u.shiftN σ.length)) (t.inst 0 (u.shiftN σ.length)) →
    SubstOK Δ Γ (T :: Γ₀) (u :: σ) s t :=
  fun Tu Su h => ⟨Tu, by rw [SubstCond, Su.dupAt]; exact ⟨Usage.le_thunk _, Usage.le_thunk _⟩, h⟩

lemma SubstOK.length {Δ Γ} : ∀ {Γ₀ : Ctx} {σ : List Term} {s t : Term},
    SubstOK Δ Γ Γ₀ σ s t → σ.length = Γ₀.length
  | [], [], _, _, _ => rfl
  | _ :: _, _ :: _, _, _, h => by
      simp only [SubstOK] at h
      simpa using SubstOK.length h.2.2
  | [], _ :: _, _, _, h => by simp [SubstOK] at h
  | _ :: _, [], _, _, h => by simp [SubstOK] at h

-----------------------------
-- The derived rules       --
-----------------------------

/-- One variable of `instantiate`: `EqJ.subst` at a weakened term. -/
theorem EqJ.substCond {Δ m Γ A T} {s t u : Term} {n} :
    T.Closed →
    EqJ Δ m (T :: Γ) s t A → (Γ ⊢[Δ] u.shiftN n ⦂ T) → SubstCond T u s t →
    EqJ Δ m Γ (s.inst 0 (u.shiftN n)) (t.inst 0 (u.shiftN n)) A := by
  intro hT h Tv hc
  rw [SubstCond, ← Term.dupAt_shiftN (n := n)] at hc
  exact EqJ.subst hT h Tv hc.1 hc.2

/-- `instantiate` for a lemma already weakened to the context of use. -/
theorem EqJ.instantiate_app {Δ m Γ A} : ∀ {Γ₀ : Ctx} {σ : List Term} {s t : Term},
    Ctx.Closed Γ₀ → EqJ Δ m (Γ₀ ++ Γ) s t A → SubstOK Δ Γ Γ₀ σ s t →
    EqJ Δ m Γ (s.substs σ) (t.substs σ) A
  | [], [], _, _, _, h, _ => h
  | T :: Γ₀, u :: σ, s, t, hΓ, h, hσ => by
      simp only [SubstOK] at hσ
      obtain ⟨Tu, hc, hσ⟩ := hσ
      have hT : T.Closed := hΓ (List.mem_cons_self ..)
      have hΓ' : Ctx.Closed Γ₀ := fun hB => hΓ (List.mem_cons_of_mem _ hB)
      have Tv : (Γ₀ ++ Γ) ⊢[Δ] u.shiftN σ.length ⦂ T := by
        rw [SubstOK.length hσ]; exact HasType.shiftN Γ₀ Tu
      simp only [Term.substs_cons]
      exact EqJ.instantiate_app hΓ' (EqJ.substCond hT h Tv hc) hσ
  | [], _ :: _, _, _, _, _, hσ => by simp [SubstOK] at hσ
  | _ :: _, [], _, _, _, _, hσ => by simp [SubstOK] at hσ

/-- **Instantiating a lemma stated for variables** by terms `σ` that may replace
them (`SubstOK`). -/
theorem EqJ.instantiate {Δ m Γ Γ₀ σ A} {s t : Term} : Ctx.Closed Γ₀ →
    EqJ Δ m Γ₀ s t A → SubstOK Δ Γ Γ₀ σ s t →
    EqJ Δ m Γ (s.substs σ) (t.substs σ) A :=
  fun hΓ h hσ => EqJ.instantiate_app hΓ h.weaken hσ

/-- **Instantiating with a `let`**: `l[u] = let x = u in r[x]`, where `u` may not
replace the variable but the left-hand side uses it at most once, now. -/
theorem EqJ.instantiate_let {Δ m Γ Γ₀ σ A T} {s t u : Term} : Ctx.Closed Γ₀ → T.Closed →
    EqJ Δ m Γ₀ s t A → SubstOK Δ (T :: Γ) Γ₀ σ s t → (Γ ⊢[Δ] u ⦂ T) →
    (s.substs σ).Affine 0 →
    EqJ Δ m Γ ((s.substs σ).inst 0 u) (Term.app (Term.lam (t.substs σ)) u) A := by
  intro hΓ₀ hT h hσ Tu hA
  have I := EqJ.instantiate hΓ₀ h hσ
  obtain ⟨TC, -⟩ := I.presupposition
  exact .trans (.ofEq (.sym (.beta_affine hT TC Tu hA))) (.letIn hT I Tu)

-------------------------------------------
-- Derived rules at terms                --
-------------------------------------------

/-- The second argument of `select`, through `select_comm`. -/
theorem EqJ.own_selectR {Δ Γ A B u t₁ t₂} : A.Closed → B.Closed → (Γ ⊢[Δ] u ⦂ Ⓔ A) →
    EqJ Δ .own Γ t₁ t₂ (Ⓔ B) →
    EqJ Δ .own Γ (Term.select u t₁) (Term.select u t₂) (Ⓔ ((A ⨁ B) ⨁ (A ⨂ B))) := by
  intro hA hB Tu h
  obtain ⟨T₁, T₂⟩ := h.presupposition
  exact .trans (.own_eq (.select_comm hA hB Tu T₁))
    (.trans (.own_appE (.delay (HasType.swap hA hB)) (.own_selectL hB hA h Tu))
      (.own_eq (.sym (.select_comm hA hB Tu T₂))))

/-- `head_let` at a stable term `a`. -/
theorem EqJ.head_let_stable {Δ Γ A B} {a c d : Term} : A.Closed →
    ((A :: .sig A :: Γ) ⊢[Δ] c ⦂ B) → (Γ ⊢[Δ] a ⦂ A) → (Γ ⊢[Δ] d ⦂ Ⓔ (.sig A)) → a.Stable 0 →
    Γ ⊢[Δ] Term.app (Term.lam (Term.app (Term.lam c) (Term.head x₀))) (Term.sig A a d) =
      Term.app (Term.lam (Term.app (Term.lam c) (a.shift 0))) (Term.sig A a d) ⦂ B := by
  intro hA Tc Ta Td hS
  simpa using EqJ.subst_stable hA (EqJ.head_let (Γ := A :: Γ) (x := 0) hA
    (HasType.shift (Γ₁ := [A, .sig A]) (B := A) Tc) (.var rfl) Td.shift0) Ta hS

/-- `case` of an injection as β, under β's side condition. -/
theorem EqJ.case_beta1 {Δ Γ A₁ A₂ B} {u b₁ b₂ : Term} : A₁.Closed → A₂.Closed →
    (Γ ⊢[Δ] u ⦂ A₁) → ((A₁ :: Γ) ⊢[Δ] b₁ ⦂ B) → ((A₂ :: Γ) ⊢[Δ] b₂ ⦂ B) →
    b₁.usage 0 false ≤ u.dupAt A₁ →
    Γ ⊢[Δ] Term.case (Term.in1 u) b₁ b₂ = b₁.inst 0 u ⦂ B := by
  intro hA₁ hA₂ Tu Tb₁ Tb₂ hg
  exact .trans (EqJ.case_in1 hA₁ hA₂ Tu Tb₁ Tb₂) (.beta hA₁ Tb₁ Tu hg)

theorem EqJ.case_beta2 {Δ Γ A₁ A₂ B} {u b₁ b₂ : Term} : A₁.Closed → A₂.Closed →
    (Γ ⊢[Δ] u ⦂ A₂) → ((A₁ :: Γ) ⊢[Δ] b₁ ⦂ B) → ((A₂ :: Γ) ⊢[Δ] b₂ ⦂ B) →
    b₂.usage 0 false ≤ u.dupAt A₂ →
    Γ ⊢[Δ] Term.case (Term.in2 u) b₁ b₂ = b₂.inst 0 u ⦂ B := by
  intro hA₁ hA₂ Tu Tb₁ Tb₂ hg
  exact .trans (EqJ.case_in2 hA₁ hA₂ Tu Tb₁ Tb₂) (.beta hA₂ Tb₂ Tu hg)

/-- `head (s :: t) = s`, for any terms. -/
theorem EqJ.head_sig {Δ Γ A s t} :
    A.Closed → (Γ ⊢[Δ] s ⦂ A) →
    (Γ ⊢[Δ] t ⦂ Ⓔ (.sig A)) → Γ ⊢[Δ] Term.head (Term.sig A s t) = s ⦂ A := by
  intro hA Ts Tt
  have Tt' : (A :: Γ) ⊢[Δ] t.shift 0 ⦂ Ⓔ (.sig A) := Tt.shift0
  have TS : (A :: Γ) ⊢[Δ] Term.sig A x₀ (t.shift 0) ⦂ .sig A := .sig (.var rfl) Tt'
  -- at a variable head, by `head_let`
  have Ea : (A :: Γ) ⊢[Δ] Term.head (Term.sig A x₀ (t.shift 0)) = x₀ ⦂ A := by
    have h₁ : (A :: Γ) ⊢[Δ] Term.app (Term.lam (Term.head x₀)) (Term.sig A x₀ (t.shift 0)) =
        Term.head (Term.sig A x₀ (t.shift 0)) ⦂ A := by
      exact EqJ.beta (.sig hA) (.head (.var rfl)) TS (by usage_tac)
    have h₂ : (.sig A :: A :: Γ) ⊢[Δ] Term.app (Term.lam x₀) (Term.head x₀) =
        Term.head x₀ ⦂ A := by
      exact EqJ.beta hA (.var rfl) (.head (.var rfl)) (by usage_tac)
    have h₃ : (A :: Γ) ⊢[Δ] Term.app (Term.lam (Term.app (Term.lam x₀) (Term.head x₀)))
        (Term.sig A x₀ (t.shift 0)) =
        Term.app (Term.lam (Term.app (Term.lam x₀) (Term.var 1))) (Term.sig A x₀ (t.shift 0)) ⦂ A :=
      EqJ.head_let hA (.var rfl) (.var rfl) Tt'
    have h₄ : (.sig A :: A :: Γ) ⊢[Δ] Term.app (Term.lam x₀) (Term.var 1) = Term.var 1 ⦂ A := by
      exact EqJ.beta_stable hA (.var rfl) (.var rfl) .var
    have h₅ : (A :: Γ) ⊢[Δ] Term.app (Term.lam (Term.var 1)) (Term.sig A x₀ (t.shift 0)) =
        x₀ ⦂ A := by
      exact EqJ.beta (.sig hA) (.var rfl) TS (by usage_tac)
    exact (h₁.sym.trans (.app (.lam (.sig hA) h₂.sym) (.refl TS))).trans
      (h₃.trans ((EqJ.app (.lam (.sig hA) h₄) (.refl TS)).trans h₅))
  -- `head (s :: t) = let a = s in head (a :: t)`
  have g₁ : Γ ⊢[Δ] Term.app (Term.lam (Term.head (Term.sig A x₀ (t.shift 0)))) s =
      Term.head (Term.sig A s t) ⦂ A := by
    simpa using EqJ.beta hA (.head TS) Ts
      (by usage_tac)
  have g₂ : Γ ⊢[Δ] Term.app (Term.lam x₀) s = s ⦂ A := by
    exact EqJ.beta hA (.var rfl) Ts (by usage_tac)
  exact g₁.sym.trans ((EqJ.app (.lam hA Ea) (.refl Ts)).trans g₂)

-------------------------------------
-- Unfolding a combinator          --
-------------------------------------

/-- `fix_unfold` with the typing of the fixed point as its premise. -/
theorem EqJ.fix_unfold_of {Δ Γ A} {t : Term} : (Γ ⊢[Δ] Term.fix t ⦂ A) →
    Γ ⊢[Δ] Term.fix t = t.inst 0 (Term.delay (Term.fix t)) ⦂ A := by
  intro T
  cases T with | fix W T' => exact .fix_unfold W T'

-------------------------------------
-- β with a test of a value type   --
-------------------------------------

/-- **β with a test of a value type**: `(λ y . (λ z . b) t) u = (λ z . b[u/y]) t[u/y]`,
for `t` (of a value type) and `b` each using `y` at most once, now. The test
recomputes the argument (`let_value`). -/
theorem EqJ.beta_obs {Δ Γ A D B} {b t u : Term} : A.Closed → D.Closed →
    ((A :: Γ) ⊢[Δ] t ⦂ D) → ((D :: A :: Γ) ⊢[Δ] b ⦂ B) → (Γ ⊢[Δ] u ⦂ A) → D.IsValueType →
    t.Affine 0 → b.Affine 1 →
    Γ ⊢[Δ] Term.app (Term.lam (Term.app (Term.lam b) t)) u =
      (Term.app (Term.lam b) t).inst 0 u ⦂ B := by
  intro hA hD Tt Tb Tu hDD ht hb
  have Tt' : (A :: A :: Γ) ⊢[Δ] t.shift 1 ⦂ D := HasType.shift (Γ₁ := [A]) Tt
  have h₁ := EqJ.let_value hA hD hDD Tt Tb Tu
  have h₂ : Γ ⊢[Δ] Term.app (Term.lam (Term.app (Term.lam b)
      (Term.app (Term.lam (t.shift 1)) (u.shift 0)))) u =
      Term.app (Term.lam (b.inst 1 (u.shift 0))) (Term.app (Term.lam t) u) ⦂ B := by
    simpa using EqJ.beta_affine hA (.app (.lam hD Tb) (.app (.lam hA Tt') Tu.shift0)) Tu
      (Usage.add_le_one.mpr (.inl ⟨hb, by simp [Term.usage, Term.usage_shift_self]⟩))
  have Tb' : Γ ⊢[Δ] Term.lam (b.inst 1 (u.shift 0)) ⦂ D ⟶ B :=
    .lam hD (HasType.inst (Γ₁ := [D]) Tb Tu.shift0)
  have h₃ := EqJ.app (.refl Tb') (EqJ.beta_affine hA Tt Tu ht)
  simp only [Term.inst]
  exact h₁.trans (h₂.trans h₃)

end Equality
