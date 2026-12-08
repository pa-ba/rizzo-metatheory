import Rizzo.Equality.Reflexivity

/-!
Chains of the relation (`LogEq.Plus`), in which the transitivity rule is valid. A chain is
pushed through a term former link by link, fixed arguments related by `reflexivity`.
-/

open Typ Term

namespace Equality

/-- A chain is pushed through a term former with two arguments. -/
lemma LogEq.Plus.map₂ {Δ Γ i A B C} {F : Term → Term → Term} (hΓ : Ctx.Closed Γ)
    (hF : ∀ {s₁ s₂ t₁ t₂}, Typed₂ Δ Γ s₁ s₂ A → Typed₂ Δ Γ t₁ t₂ B →
      LogEq Δ Γ i s₁ s₂ A → LogEq Δ Γ i t₁ t₂ B → LogEq Δ Γ i (F s₁ t₁) (F s₂ t₂) C)
    (hT : ∀ {s t}, (Γ ⊢[Δ] s ⦂ A) → (Γ ⊢[Δ] t ⦂ B) → (Γ ⊢[Δ] F s t ⦂ C)) {s₁ s₂ t₁ t₂} :
    Typed₂ Δ Γ s₁ s₂ A → Typed₂ Δ Γ t₁ t₂ B → LogEq.Plus Δ Γ i s₁ s₂ A → LogEq.Plus Δ Γ i t₁ t₂ B →
    LogEq.Plus Δ Γ i (F s₁ t₁) (F s₂ t₂) C := by
  intro ps pt hs ht
  have h₁ : LogEq.Plus Δ Γ i (F s₁ t₁) (F s₂ t₁) C :=
    hs.map (F := (F · t₁)) ps.left ps.right
      (fun T₁ T₂ h => hF ⟨T₁, T₂⟩ (.refl pt.left) h (reflexivity i pt.left hΓ))
      (fun T => hT T pt.left)
  have h₂ : LogEq.Plus Δ Γ i (F s₂ t₁) (F s₂ t₂) C :=
    ht.map (F := (F s₂ ·)) pt.left pt.right
      (fun T₁ T₂ h => hF (.refl ps.right) ⟨T₁, T₂⟩ (reflexivity i ps.right hΓ) h)
      (fun T => hT ps.right T)
  exact h₁.trans (hT ps.right pt.left) h₂

section Formers

variable {Δ : ChanCtx} {Γ : Ctx}

/-- One link as a chain, typed as a chain for the dot notation. -/
abbrev LogEq.Plus.one {i s t A} : LogEq Δ Γ i s t A → LogEq.Plus Δ Γ i s t A := fun l => .single l

lemma LogEq.Plus.watch' {i s t A} (Ts : Γ ⊢[Δ] s ⦂ .sig (A ⨁ 𝟭)) (Tt : Γ ⊢[Δ] t ⦂ .sig (A ⨁ 𝟭)) :
    LogEq.Plus Δ Γ i s t (.sig (A ⨁ 𝟭)) → LogEq.Plus Δ Γ i (Term.watch s) (Term.watch t) (Ⓔ A) :=
  fun h => h.map (F := Term.watch) Ts Tt (fun _ _ l => LogEqR.watch l) (fun T => .watch T)

lemma LogEq.Plus.lam' {i s t A B} (hA : A.Closed) (hΓ : Ctx.Closed Γ) (Ts : (A :: Γ) ⊢[Δ] s ⦂ B)
    (Tt : (A :: Γ) ⊢[Δ] t ⦂ B) :
    LogEq.Plus Δ (A :: Γ) i s t B → LogEq.Plus Δ Γ i (Term.lam s) (Term.lam t) (A ⟶ B) :=
  fun h => h.map (F := Term.lam) Ts Tt (fun T₁ T₂ l => LogEq.lam hA hΓ ⟨T₁, T₂⟩ l)
    (fun T => .lam hA T)

lemma LogEq.Plus.app_l {i s t u A B} (hΓ : Ctx.Closed Γ) (Ts : Γ ⊢[Δ] s ⦂ A ⟶ B)
    (Tt : Γ ⊢[Δ] t ⦂ A ⟶ B) (Tu : Γ ⊢[Δ] u ⦂ A) :
    LogEq.Plus Δ Γ i s t (A ⟶ B) → LogEq.Plus Δ Γ i (Term.app s u) (Term.app t u) B :=
  fun h => h.map (F := (Term.app · u)) Ts Tt
    (fun _ _ l => LogEqR.app (CRel.substRel hΓ) l (reflexivity _ Tu hΓ)) (fun T => .app T Tu)

lemma LogEq.Plus.app_r {i g s t A B} (hΓ : Ctx.Closed Γ) (Tg : Γ ⊢[Δ] g ⦂ A ⟶ B)
    (Ts : Γ ⊢[Δ] s ⦂ A) (Tt : Γ ⊢[Δ] t ⦂ A) :
    LogEq.Plus Δ Γ i s t A → LogEq.Plus Δ Γ i (Term.app g s) (Term.app g t) B :=
  fun h => h.map (F := Term.app g) Ts Tt
    (fun _ _ l => LogEqR.app (CRel.substRel hΓ) (reflexivity _ Tg hΓ) l) (fun T => .app Tg T)

lemma LogEq.Plus.appE_l {i s t d A B} (hΓ : Ctx.Closed Γ) (Ts : Γ ⊢[Δ] s ⦂ Ⓐ (A ⟶ B))
    (Tt : Γ ⊢[Δ] t ⦂ Ⓐ (A ⟶ B)) (Td : Γ ⊢[Δ] d ⦂ Ⓔ A) :
    LogEq.Plus Δ Γ i s t (Ⓐ (A ⟶ B)) → LogEq.Plus Δ Γ i (Term.appE s d) (Term.appE t d) (Ⓔ B) :=
  fun h => h.map (F := (Term.appE · d)) Ts Tt
    (fun _ _ l => LogEqR.appE (CRel.substRel hΓ) l (reflexivity _ Td hΓ)) (fun T => .appE T Td)

lemma LogEq.Plus.appE_r {i d s t A B} (hΓ : Ctx.Closed Γ) (Td : Γ ⊢[Δ] d ⦂ Ⓐ (A ⟶ B))
    (Ts : Γ ⊢[Δ] s ⦂ Ⓔ A) (Tt : Γ ⊢[Δ] t ⦂ Ⓔ A) :
    LogEq.Plus Δ Γ i s t (Ⓔ A) → LogEq.Plus Δ Γ i (Term.appE d s) (Term.appE d t) (Ⓔ B) :=
  fun h => h.map (F := Term.appE d) Ts Tt
    (fun _ _ l => LogEqR.appE (CRel.substRel hΓ) (reflexivity _ Td hΓ) l) (fun T => .appE Td T)

lemma LogEq.Plus.sig_l {i s t u A} (hΓ : Ctx.Closed Γ) (Ts : Γ ⊢[Δ] s ⦂ A) (Tt : Γ ⊢[Δ] t ⦂ A)
    (Tu : Γ ⊢[Δ] u ⦂ Ⓔ (.sig A)) :
    LogEq.Plus Δ Γ i s t A → LogEq.Plus Δ Γ i (Term.sig A s u) (Term.sig A t u) (.sig A) :=
  fun h => h.map (F := (Term.sig A · u)) Ts Tt
    (fun T₁ T₂ l => LogEqR.sig (CRel.substRel hΓ) ⟨T₁, T₂⟩ ⟨Tu, Tu⟩ l (reflexivity _ Tu hΓ))
    (fun T => .sig T Tu)

lemma LogEq.Plus.sig_r {i u s t A} (hΓ : Ctx.Closed Γ) (Tu : Γ ⊢[Δ] u ⦂ A)
    (Ts : Γ ⊢[Δ] s ⦂ Ⓔ (.sig A)) (Tt : Γ ⊢[Δ] t ⦂ Ⓔ (.sig A)) :
    LogEq.Plus Δ Γ i s t (Ⓔ (.sig A)) →
      LogEq.Plus Δ Γ i (Term.sig A u s) (Term.sig A u t) (.sig A) :=
  fun h => h.map (F := Term.sig A u) Ts Tt
    (fun T₁ T₂ l => LogEqR.sig (CRel.substRel hΓ) ⟨Tu, Tu⟩ ⟨T₁, T₂⟩ (reflexivity _ Tu hΓ) l)
    (fun T => .sig Tu T)

/-- A chain under `delay`, at the next index. -/
lemma LogEq.Plus.delay_succ {i s t A} (hΓ : Ctx.Closed Γ) (Ts : Γ ⊢[Δ] s ⦂ A) (Tt : Γ ⊢[Δ] t ⦂ A) :
    LogEq.Plus Δ Γ i s t A → LogEq.Plus Δ Γ (i + 1) (Term.delay s) (Term.delay t) (Ⓐ A) :=
  fun h => h.map (F := Term.delay) Ts Tt (fun T₁ T₂ l => LogEq.delay hΓ ⟨T₁, T₂⟩ l)
    (fun T => .delay T)

lemma LogEq.Plus.in1' {i s t A B} (hB : B.Closed) (Ts : Γ ⊢[Δ] s ⦂ A) (Tt : Γ ⊢[Δ] t ⦂ A) :
    LogEq.Plus Δ Γ i s t A → LogEq.Plus Δ Γ i (Term.in1 s) (Term.in1 t) (A ⨁ B) :=
  fun h => h.map (F := Term.in1) Ts Tt (fun _ _ l => LogEqR.in1 l) (fun T => .in1 hB T)

lemma LogEq.Plus.in2' {i s t A B} (hA : A.Closed) (Ts : Γ ⊢[Δ] s ⦂ B) (Tt : Γ ⊢[Δ] t ⦂ B) :
    LogEq.Plus Δ Γ i s t B → LogEq.Plus Δ Γ i (Term.in2 s) (Term.in2 t) (A ⨁ B) :=
  fun h => h.map (F := Term.in2) Ts Tt (fun _ _ l => LogEqR.in2 l) (fun T => .in2 hA T)

/-- A chain in the first branch of a `case`. -/
lemma LogEq.Plus.case₁ {i u b₁ b₁' b₂ A₁ A₂ B} (hA₁ : A₁.Closed) (hA₂ : A₂.Closed)
    (hΓ : Ctx.Closed Γ) (Tu : Γ ⊢[Δ] u ⦂ A₁ ⨁ A₂) (T₁ : (A₁ :: Γ) ⊢[Δ] b₁ ⦂ B)
    (T₁' : (A₁ :: Γ) ⊢[Δ] b₁' ⦂ B) (T₂ : (A₂ :: Γ) ⊢[Δ] b₂ ⦂ B) :
    LogEq.Plus Δ (A₁ :: Γ) i b₁ b₁' B → LogEq.Plus Δ Γ i (Term.case u b₁ b₂) (Term.case u b₁' b₂) B :=
  fun h => h.map (F := (Term.case u · b₂)) T₁ T₁'
    (fun _ _ l => LogEq.case hΓ (reflexivity _ Tu hΓ) l (reflexivity _ T₂ (hΓ.cons hA₂)))
    (fun T => .case hA₁ hA₂ Tu T T₂)

/-- A chain in the second branch of a `case`. -/
lemma LogEq.Plus.case₂ {i u b₁ b₂ b₂' A₁ A₂ B} (hA₁ : A₁.Closed) (hA₂ : A₂.Closed)
    (hΓ : Ctx.Closed Γ) (Tu : Γ ⊢[Δ] u ⦂ A₁ ⨁ A₂) (T₁ : (A₁ :: Γ) ⊢[Δ] b₁ ⦂ B)
    (T₂ : (A₂ :: Γ) ⊢[Δ] b₂ ⦂ B) (T₂' : (A₂ :: Γ) ⊢[Δ] b₂' ⦂ B) :
    LogEq.Plus Δ (A₂ :: Γ) i b₂ b₂' B → LogEq.Plus Δ Γ i (Term.case u b₁ b₂) (Term.case u b₁ b₂') B :=
  fun h => h.map (F := Term.case u b₁) T₂ T₂'
    (fun _ _ l => LogEq.case hΓ (reflexivity _ Tu hΓ) (reflexivity _ T₁ (hΓ.cons hA₁)) l)
    (fun T => .case hA₁ hA₂ Tu T₁ T)

end Formers

end Equality
