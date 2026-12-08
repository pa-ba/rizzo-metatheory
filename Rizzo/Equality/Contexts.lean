import Rizzo.Equality.Theory

/-!
Contexts with one hole. Plugging does not shift: the binders above the hole bind the plugged
term's free variables. The theory has a congruence rule for every term former, so it is closed
under contexts (`EqJ.plug_ctx`).
-/

open Typ Term

namespace Equality

/-- A term with one hole, `C` in `C[u]`. -/
inductive TermCtx where
  | hole : TermCtx
  | pairL : TermCtx → Term → TermCtx
  | pairR : Term → TermCtx → TermCtx
  | in1 : TermCtx → TermCtx
  | in2 : TermCtx → TermCtx
  | lam : TermCtx → TermCtx
  | appL : TermCtx → Term → TermCtx
  | appR : Term → TermCtx → TermCtx
  | case : TermCtx → Term → Term → TermCtx
  | caseL : Term → TermCtx → Term → TermCtx
  | caseR : Term → Term → TermCtx → TermCtx
  | pr1 : TermCtx → TermCtx
  | pr2 : TermCtx → TermCtx
  | delay : TermCtx → TermCtx
  | wait : TermCtx → TermCtx
  | selectL : TermCtx → Term → TermCtx
  | selectR : Term → TermCtx → TermCtx
  | appEL : TermCtx → Term → TermCtx
  | appER : Term → TermCtx → TermCtx
  | appAL : TermCtx → Term → TermCtx
  | appAR : Term → TermCtx → TermCtx
  | head : TermCtx → TermCtx
  | tail : TermCtx → TermCtx
  | sigL : Typ → TermCtx → Term → TermCtx
  | sigR : Typ → Term → TermCtx → TermCtx
  | cons : Typ → TermCtx → TermCtx
  | recurL : Typ → Typ → TermCtx → Term → TermCtx
  | recurR : Typ → Typ → Term → TermCtx → TermCtx
  | watch : TermCtx → TermCtx
  | fix : TermCtx → TermCtx

/-- `C.plug u` is `C[u]`, capturing `u`'s free variables. -/
def TermCtx.plug : TermCtx → Term → Term
  | hole, u => u
  | pairL C t, u => .pair (C.plug u) t
  | pairR s C, u => .pair s (C.plug u)
  | in1 C, u => .in1 (C.plug u)
  | in2 C, u => .in2 (C.plug u)
  | lam C, u => .lam (C.plug u)
  | appL C t, u => .app (C.plug u) t
  | appR s C, u => .app s (C.plug u)
  | case C b₁ b₂, u => .case (C.plug u) b₁ b₂
  | caseL t C b₂, u => .case t (C.plug u) b₂
  | caseR t b₁ C, u => .case t b₁ (C.plug u)
  | pr1 C, u => .pr1 (C.plug u)
  | pr2 C, u => .pr2 (C.plug u)
  | delay C, u => .delay (C.plug u)
  | wait C, u => .wait (C.plug u)
  | selectL C t, u => .select (C.plug u) t
  | selectR s C, u => .select s (C.plug u)
  | appEL C t, u => .appE (C.plug u) t
  | appER s C, u => .appE s (C.plug u)
  | appAL C t, u => .appA (C.plug u) t
  | appAR s C, u => .appA s (C.plug u)
  | head C, u => .head (C.plug u)
  | tail C, u => .tail (C.plug u)
  | sigL B C t, u => .sig B (C.plug u) t
  | sigR B s C, u => .sig B s (C.plug u)
  | cons F C, u => .cons F (C.plug u)
  | recurL F B C t, u => .recur F B (C.plug u) t
  | recurR F B s C, u => .recur F B s (C.plug u)
  | watch C, u => .watch (C.plug u)
  | fix C, u => .fix (C.plug u)

section
-- hygiene off: the notation names the inductive it is used to define
set_option hygiene false
local notation:50 "⊢[" Δ "] " C:60 " ⦂ " "(" Γh:60 " ⊢ " A:60 ")" " ⇾ " "(" Γ:60 " ⊢ " G:60 ")" =>
  TermCtx.Typed Δ Γh A Γ C G

/-- `⊢[Δ] C ⦂ (Γh ⊢ A) ⇾ (Γ ⊢ G)`: `C` has type `G` in `Γ` if its hole has type `A` in `Γh`.
The rules are those of `HasType`, at one argument. -/
inductive TermCtx.Typed (Δ : ChanCtx) (Γh : Ctx) (A : Typ) : Ctx → TermCtx → Typ → Prop where
  | hole : ⊢[Δ] .hole ⦂ (Γh ⊢ A) ⇾ (Γh ⊢ A)
  | pairL : ⊢[Δ] C ⦂ (Γh ⊢ A) ⇾ (Γ ⊢ B₁) → (Γ ⊢[Δ] t ⦂ B₂) →
      ⊢[Δ] .pairL C t ⦂ (Γh ⊢ A) ⇾ (Γ ⊢ B₁ ⨂ B₂)
  | pairR : (Γ ⊢[Δ] s ⦂ B₁) → ⊢[Δ] C ⦂ (Γh ⊢ A) ⇾ (Γ ⊢ B₂) →
      ⊢[Δ] .pairR s C ⦂ (Γh ⊢ A) ⇾ (Γ ⊢ B₁ ⨂ B₂)
  | in1 : B₂.Closed → ⊢[Δ] C ⦂ (Γh ⊢ A) ⇾ (Γ ⊢ B₁) → ⊢[Δ] .in1 C ⦂ (Γh ⊢ A) ⇾ (Γ ⊢ B₁ ⨁ B₂)
  | in2 : B₁.Closed → ⊢[Δ] C ⦂ (Γh ⊢ A) ⇾ (Γ ⊢ B₂) → ⊢[Δ] .in2 C ⦂ (Γh ⊢ A) ⇾ (Γ ⊢ B₁ ⨁ B₂)
  | lam : B₁.Closed → ⊢[Δ] C ⦂ (Γh ⊢ A) ⇾ (B₁ :: Γ ⊢ B₂) → ⊢[Δ] .lam C ⦂ (Γh ⊢ A) ⇾ (Γ ⊢ B₁ ⟶ B₂)
  | appL : ⊢[Δ] C ⦂ (Γh ⊢ A) ⇾ (Γ ⊢ B₁ ⟶ B₂) → (Γ ⊢[Δ] t ⦂ B₁) →
      ⊢[Δ] .appL C t ⦂ (Γh ⊢ A) ⇾ (Γ ⊢ B₂)
  | appR : (Γ ⊢[Δ] s ⦂ (B₁ ⟶ B₂)) → ⊢[Δ] C ⦂ (Γh ⊢ A) ⇾ (Γ ⊢ B₁) →
      ⊢[Δ] .appR s C ⦂ (Γh ⊢ A) ⇾ (Γ ⊢ B₂)
  | case : B₁.Closed → B₂.Closed → ⊢[Δ] C ⦂ (Γh ⊢ A) ⇾ (Γ ⊢ B₁ ⨁ B₂) → ((B₁ :: Γ) ⊢[Δ] b₁ ⦂ G) →
      ((B₂ :: Γ) ⊢[Δ] b₂ ⦂ G) → ⊢[Δ] .case C b₁ b₂ ⦂ (Γh ⊢ A) ⇾ (Γ ⊢ G)
  | caseL : B₁.Closed → B₂.Closed → (Γ ⊢[Δ] t ⦂ (B₁ ⨁ B₂)) → ⊢[Δ] C ⦂ (Γh ⊢ A) ⇾ (B₁ :: Γ ⊢ G) →
      ((B₂ :: Γ) ⊢[Δ] b₂ ⦂ G) → ⊢[Δ] .caseL t C b₂ ⦂ (Γh ⊢ A) ⇾ (Γ ⊢ G)
  | caseR : B₁.Closed → B₂.Closed → (Γ ⊢[Δ] t ⦂ (B₁ ⨁ B₂)) → ((B₁ :: Γ) ⊢[Δ] b₁ ⦂ G) →
      ⊢[Δ] C ⦂ (Γh ⊢ A) ⇾ (B₂ :: Γ ⊢ G) → ⊢[Δ] .caseR t b₁ C ⦂ (Γh ⊢ A) ⇾ (Γ ⊢ G)
  | pr1 : ⊢[Δ] C ⦂ (Γh ⊢ A) ⇾ (Γ ⊢ B₁ ⨂ B₂) → ⊢[Δ] .pr1 C ⦂ (Γh ⊢ A) ⇾ (Γ ⊢ B₁)
  | pr2 : ⊢[Δ] C ⦂ (Γh ⊢ A) ⇾ (Γ ⊢ B₁ ⨂ B₂) → ⊢[Δ] .pr2 C ⦂ (Γh ⊢ A) ⇾ (Γ ⊢ B₂)
  | delay : ⊢[Δ] C ⦂ (Γh ⊢ A) ⇾ (Γ ⊢ B) → ⊢[Δ] .delay C ⦂ (Γh ⊢ A) ⇾ (Γ ⊢ Ⓐ B)
  | wait : ⊢[Δ] C ⦂ (Γh ⊢ A) ⇾ (Γ ⊢ .chan B) → ⊢[Δ] .wait C ⦂ (Γh ⊢ A) ⇾ (Γ ⊢ Ⓔ B)
  | selectL : B₁.Closed → B₂.Closed → ⊢[Δ] C ⦂ (Γh ⊢ A) ⇾ (Γ ⊢ Ⓔ B₁) → (Γ ⊢[Δ] t ⦂ Ⓔ B₂) →
      ⊢[Δ] .selectL C t ⦂ (Γh ⊢ A) ⇾ (Γ ⊢ Ⓔ ((B₁ ⨁ B₂) ⨁ (B₁ ⨂ B₂)))
  | selectR : B₁.Closed → B₂.Closed → (Γ ⊢[Δ] s ⦂ Ⓔ B₁) → ⊢[Δ] C ⦂ (Γh ⊢ A) ⇾ (Γ ⊢ Ⓔ B₂) →
      ⊢[Δ] .selectR s C ⦂ (Γh ⊢ A) ⇾ (Γ ⊢ Ⓔ ((B₁ ⨁ B₂) ⨁ (B₁ ⨂ B₂)))
  | appEL : ⊢[Δ] C ⦂ (Γh ⊢ A) ⇾ (Γ ⊢ Ⓐ (B₁ ⟶ B₂)) → (Γ ⊢[Δ] t ⦂ Ⓔ B₁) →
      ⊢[Δ] .appEL C t ⦂ (Γh ⊢ A) ⇾ (Γ ⊢ Ⓔ B₂)
  | appER : (Γ ⊢[Δ] s ⦂ Ⓐ (B₁ ⟶ B₂)) → ⊢[Δ] C ⦂ (Γh ⊢ A) ⇾ (Γ ⊢ Ⓔ B₁) →
      ⊢[Δ] .appER s C ⦂ (Γh ⊢ A) ⇾ (Γ ⊢ Ⓔ B₂)
  | appAL : ⊢[Δ] C ⦂ (Γh ⊢ A) ⇾ (Γ ⊢ Ⓐ (B₁ ⟶ B₂)) → (Γ ⊢[Δ] t ⦂ Ⓐ B₁) →
      ⊢[Δ] .appAL C t ⦂ (Γh ⊢ A) ⇾ (Γ ⊢ Ⓐ B₂)
  | appAR : (Γ ⊢[Δ] s ⦂ Ⓐ (B₁ ⟶ B₂)) → ⊢[Δ] C ⦂ (Γh ⊢ A) ⇾ (Γ ⊢ Ⓐ B₁) →
      ⊢[Δ] .appAR s C ⦂ (Γh ⊢ A) ⇾ (Γ ⊢ Ⓐ B₂)
  | head : ⊢[Δ] C ⦂ (Γh ⊢ A) ⇾ (Γ ⊢ .sig B) → ⊢[Δ] .head C ⦂ (Γh ⊢ A) ⇾ (Γ ⊢ B)
  | tail : ⊢[Δ] C ⦂ (Γh ⊢ A) ⇾ (Γ ⊢ .sig B) → ⊢[Δ] .tail C ⦂ (Γh ⊢ A) ⇾ (Γ ⊢ Ⓔ (.sig B))
  | sigL : ⊢[Δ] C ⦂ (Γh ⊢ A) ⇾ (Γ ⊢ B) → (Γ ⊢[Δ] t ⦂ Ⓔ (.sig B)) →
      ⊢[Δ] .sigL B C t ⦂ (Γh ⊢ A) ⇾ (Γ ⊢ .sig B)
  | sigR : (Γ ⊢[Δ] s ⦂ B) → ⊢[Δ] C ⦂ (Γh ⊢ A) ⇾ (Γ ⊢ Ⓔ (.sig B)) →
      ⊢[Δ] .sigR B s C ⦂ (Γh ⊢ A) ⇾ (Γ ⊢ .sig B)
  | cons : (μ F).Closed → ⊢[Δ] C ⦂ (Γh ⊢ A) ⇾ (Γ ⊢ F.sub (μ F)) →
      ⊢[Δ] .cons F C ⦂ (Γh ⊢ A) ⇾ (Γ ⊢ μ F)
  | recurL : (μ F).Closed → B.Closed → ⊢[Δ] C ⦂ (Γh ⊢ A) ⇾ (F.sub ((μ F) ⨂ B) :: Γ ⊢ B) →
      (Γ ⊢[Δ] t ⦂ μ F) → ⊢[Δ] .recurL F B C t ⦂ (Γh ⊢ A) ⇾ (Γ ⊢ B)
  | recurR : (μ F).Closed → B.Closed → ((F.sub ((μ F) ⨂ B) :: Γ) ⊢[Δ] s ⦂ B) →
      ⊢[Δ] C ⦂ (Γh ⊢ A) ⇾ (Γ ⊢ μ F) → ⊢[Δ] .recurR F B s C ⦂ (Γh ⊢ A) ⇾ (Γ ⊢ B)
  | watch : ⊢[Δ] C ⦂ (Γh ⊢ A) ⇾ (Γ ⊢ .sig (B ⨁ 𝟭)) → ⊢[Δ] .watch C ⦂ (Γh ⊢ A) ⇾ (Γ ⊢ Ⓔ B)
  | fix : B.Closed → ⊢[Δ] C ⦂ (Γh ⊢ A) ⇾ (Ⓐ B :: Γ ⊢ B) → ⊢[Δ] .fix C ⦂ (Γh ⊢ A) ⇾ (Γ ⊢ B)

end

notation:50 (name := ctxTyped_notation)
  "⊢[" Δ "] " C:60 " ⦂ " "(" Γh:60 " ⊢ " A:60 ")" " ⇾ " "(" Γ:60 " ⊢ " G:60 ")" =>
  TermCtx.Typed Δ Γh A Γ C G

/-- **The theory is closed under contexts**, which may bind the equation's variables. -/
theorem EqJ.plug_ctx {Δ Γh s t A} (hst : Γh ⊢[Δ] s = t ⦂ A) {Γ C G} :
    ⊢[Δ] C ⦂ (Γh ⊢ A) ⇾ (Γ ⊢ G) → Γ ⊢[Δ] C.plug s = C.plug t ⦂ G := by
  intro TC
  induction TC with
  | hole => exact hst
  | pairL _ Tt ih => exact .pair ih (.refl Tt)
  | pairR Ts _ ih => exact .pair (.refl Ts) ih
  | in1 hB _ ih => exact .in1 hB ih
  | in2 hB _ ih => exact .in2 hB ih
  | lam hB _ ih => exact .lam hB ih
  | appL _ Tt ih => exact .app ih (.refl Tt)
  | appR Ts _ ih => exact .app (.refl Ts) ih
  | case h₁ h₂ _ T₁ T₂ ih => exact .case h₁ h₂ ih (.refl T₁) (.refl T₂)
  | caseL h₁ h₂ Tt _ T₂ ih => exact .case h₁ h₂ (.refl Tt) ih (.refl T₂)
  | caseR h₁ h₂ Tt T₁ _ ih => exact .case h₁ h₂ (.refl Tt) (.refl T₁) ih
  | pr1 _ ih => exact .pr1 ih
  | pr2 _ ih => exact .pr2 ih
  | delay _ ih => exact .delay ih
  | wait _ ih => exact .wait ih
  | selectL h₁ h₂ _ Tt ih => exact .select h₁ h₂ ih (.refl Tt)
  | selectR h₁ h₂ Ts _ ih => exact .select h₁ h₂ (.refl Ts) ih
  | appEL _ Tt ih => exact .appE ih (.refl Tt)
  | appER Ts _ ih => exact .appE (.refl Ts) ih
  | appAL _ Tt ih => exact .appA ih (.refl Tt)
  | appAR Ts _ ih => exact .appA (.refl Ts) ih
  | head _ ih => exact .head ih
  | tail _ ih => exact .tail ih
  | sigL _ Tt ih => exact .sig_eq ih (.refl Tt)
  | sigR Ts _ ih => exact .sig_eq (.refl Ts) ih
  | cons hF _ ih => exact .cons hF ih
  | recurL hF hB _ Tt ih => exact .recur hF hB ih (.refl Tt)
  | recurR hF hB Ts _ ih => exact .recur hF hB (.refl Ts) ih
  | watch _ ih => exact .watch ih
  | fix hB _ ih => exact .fix hB ih

end Equality
