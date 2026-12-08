import AsyncRaTT.Context
import AsyncRaTT.Substitution

/-!
The type system of Async RaTT (Fig. 3 of the Async RaTT paper).
-/

namespace AsyncRaTT

/-
In `adv v` (and `select`), `v` is the value of the last tick's clock `cl(v)`,
typed before the tick and weakened by the `k` variables bound after it.
`adv∀` applies only to variables, the only values of type `Ⓐ A`.
-/

---------------------------------
-- Typing rules of Async RaTT  --
-- (Fig. 3)                    --
---------------------------------

mutual

inductive HasType (Δ : ChanCtx) : Ctx → Term → Typ → Prop where
  | var : Γ.lookup x = some (A, α) → (α = .now ∨ A.Stable) → HasType Δ Γ (.var x) A
  | unit : HasType Δ Γ .unit 𝟭
  | zero : HasType Δ Γ .zero .nat
  | suc : HasType Δ Γ t .nat → HasType Δ Γ (.suc t) .nat
  | recNat : HasType Δ Γ s A → HasType Δ ((Γ.var .nat).var A) t A → HasType Δ Γ u .nat →
      HasType Δ Γ (.recNat A s t u) A
  | lam : HasType Δ (Γ.var A) t B → HasType Δ Γ (.lam t) (A ⟶ B)
  | app : HasType Δ Γ s (A ⟶ B) → HasType Δ Γ t A → HasType Δ Γ (.app s t) B
  | pair : HasType Δ Γ s A → HasType Δ Γ t B → HasType Δ Γ (.pair s t) (A ⨂ B)
  | pr1 : HasType Δ Γ t (A ⨂ B) → HasType Δ Γ (.pr1 t) A
  | pr2 : HasType Δ Γ t (A ⨂ B) → HasType Δ Γ (.pr2 t) B
  | in1 : HasType Δ Γ t A → HasType Δ Γ (.in1 t) (A ⨁ B)
  | in2 : HasType Δ Γ t B → HasType Δ Γ (.in2 t) (A ⨁ B)
  | case : HasType Δ Γ t (A ⨁ B) → HasType Δ (Γ.var A) t₁ C → HasType Δ (Γ.var B) t₂ C →
      HasType Δ Γ (.case t t₁ t₂) C
  | letin : HasType Δ Γ s A → HasType Δ (Γ.var A) t B → HasType Δ Γ (.letin s t) B
  | delay : ClockTy Δ Γ θ T → HasType Δ (Γ.tick θ) t A → HasType Δ Γ (.delay θ t) (Ⓔ A)
  | never : HasType Δ Γ .never (Ⓔ A)
  | wait : Δ.lookup κ = some A → HasType Δ Γ (.wait κ) (Ⓔ A)
  | adv : Γ.LastTick Γ₀ (.cl v) k → v.IsValue → HasType Δ Γ₀ v (Ⓔ A) →
      t = v.rename (· + k) → HasType Δ Γ (.adv t) A
  | select : Γ.LastTick Γ₀ (.union (.cl v₁) (.cl v₂)) k → v₁.IsValue → v₂.IsValue →
      HasType Δ Γ₀ v₁ (Ⓔ A₁) → HasType Δ Γ₀ v₂ (Ⓔ A₂) →
      t₁ = v₁.rename (· + k) → t₂ = v₂.rename (· + k) →
      HasType Δ Γ (.select t₁ t₂) (A₁.selectTy A₂)
  | advA : Γ.lookup x = some (Ⓐ A, .tick) → HasType Δ Γ (.advA (.var x)) A
  | fix : HasType Δ (Γ.lock.var (Ⓐ A)) t A → HasType Δ Γ (.fix t) A
  | box : HasType Δ Γ.lock t A → HasType Δ Γ (.box t) (□ A)
  | unbox : HasType Δ Γ t (□ A) → HasType Δ Γ (.unbox t) A
  | into : HasType Δ Γ t (A ⨂ Ⓔ (.sig A)) → HasType Δ Γ (.into A t) (.sig A)
  | out : HasType Δ Γ t (.sig A) → HasType Δ Γ (.out t) (A ⨂ Ⓔ (.sig A))

/-- `θ` is well formed in `Γ` and a tick on it provides a value of type `A`
(`θ₁ ⊔ θ₂` provides the result of `select`). -/
inductive ClockTy (Δ : ChanCtx) : Ctx → ClockExp → Typ → Prop where
  | cl : v.IsValue → HasType Δ Γ v (Ⓔ A) → ClockTy Δ Γ (.cl v) A
  | union : ClockTy Δ Γ θ₁ A₁ → ClockTy Δ Γ θ₂ A₂ → ClockTy Δ Γ (.union θ₁ θ₂) (A₁.selectTy A₂)

end

-- `⊪` rather than `⊢`, so as not to overlap with Rizzo's notation

scoped notation:50 (name := has_type) Γ:60 " ⊪[" Δ "] " t:60 " ⦂ " A:30 => HasType Δ Γ t A
scoped notation:50 (name := has_type_cl) " ⊪[" Δ "] " t:60 " ⦂ " A:30 => HasType Δ Ctx.nil t A

----------------------
-- Basic properties --
----------------------

/-- Well-typed terms are scoped by the number of variables in the context. -/
theorem HasType.closedAt {Δ Γ t A} : HasType Δ Γ t A → t.ClosedAt Γ.length := by
  intro T
  induction T using HasType.rec (motive_2 := fun Γ θ _ _ => θ.ClosedAt Γ.length) with
  | var L _ => exact Ctx.lookup_lt L
  | advA L => exact Ctx.lookup_lt L
  | adv Lt V Tv he ih =>
    subst he
    exact Term.rename_closedAt ih (fun x hx => by rw [Lt.length]; omega)
  | select Lt V₁ V₂ T₁ T₂ he₁ he₂ ih₁ ih₂ =>
    subst he₁; subst he₂
    exact ⟨Term.rename_closedAt ih₁ (fun x hx => by rw [Lt.length]; omega),
      Term.rename_closedAt ih₂ (fun x hx => by rw [Lt.length]; omega)⟩
  | _ =>
    simp only [Term.ClosedAt, ClockExp.ClosedAt, Ctx.length] at * <;>
      (repeat' apply And.intro) <;> trivial

/-- The type `A` of a value of type `Ⓔ A` is unique. -/
lemma HasType.later_unique : HasType Δ Γ v (Ⓔ A) → HasType Δ Γ v (Ⓔ B) → v.IsValue →
    A = B := by
  intro T₁ T₂ V
  cases v <;> simp [Term.IsValue] at V <;> cases T₁ <;> cases T₂ <;> simp_all

/-- A well-typed term with closed terms substituted for the variables at
or above `i` is closed at `i`. -/
lemma HasType.subst_closedAt {Δ Γ t A} {γ : List Term} {i} : HasType Δ Γ t A → (∀ v ∈ γ, v.Closed) →
    Γ.length ≤ i + γ.length → (t.subst γ i).ClosedAt i :=
  fun T hγ h => Term.ClosedAt.subst hγ (T.closedAt.mono h)

lemma ClockTy.unique : ClockTy Δ Γ θ A → ClockTy Δ Γ θ B → A = B
  | .cl V T, .cl _ T' => T.later_unique T' V
  | .union C₁ C₂, .union C₁' C₂' => by rw [C₁.unique C₁', C₂.unique C₂']

end AsyncRaTT
