import Rizzo.Equality.BetaStable
import Rizzo.Equality.Chains
import Rizzo.Equality.Symmetry
import Rizzo.Equality.Congr

/-!
β at a stable argument that applies functions or holds fixed points, as a
chain: reduce the argument to a stable value, take β there, and put the
argument back in place (`LogEq.Plus.congr_inst`).
-/

open Typ Term

namespace Equality

------------------------------------------
-- A stable term, reduced to a value    --
------------------------------------------

/-- **A stable value applied to a stable value** reduces by a chain to a
stable value of one argument fewer: β, moving the application into the
branches of `case`s (`LogEq.app_case`). -/
theorem _root_.Term.StableValAt.app {Δ i n} {f u : Term} :
    f.StableValAt (n + 1) → u.StableVal → ∀ {Γ A B}, (Γ ⊢[Δ] f ⦂ A ⟶ B) → (Γ ⊢[Δ] u ⦂ A) →
      Ctx.Closed Γ →
      ∃ t', t'.StableValAt n ∧ (Γ ⊢[Δ] t' ⦂ B) ∧ LogEq.Plus Δ Γ i (Term.app f u) t' B := by
  intro Sf Su
  generalize hm : n + 1 = m at Sf
  induction Sf generalizing n u with
  | val => cases hm
  | lam Sb =>
      cases hm
      intro Γ A B Tf Tu hΓ
      cases Tf with | lam hA Tb =>
      exact ⟨_, Sb.inst Su, HasType.inst (Γ₁ := []) Tb Tu,
        .single (LogEq.beta_stableVal hA hΓ Tb Tu Su)⟩
  | case Ss _ _ ih₁ ih₂ =>
      cases hm
      intro Γ A B Tf Tu hΓ
      cases Tf with | case hA₁ hA₂ Ts Tb₁ Tb₂ =>
      have hΓ₁ : Ctx.Closed (_ :: Γ) := hΓ.cons hA₁
      have hΓ₂ : Ctx.Closed (_ :: Γ) := hΓ.cons hA₂
      have Tu' : ∀ {C}, (C :: Γ) ⊢[Δ] u.shift 0 ⦂ A := Tu.shift0
      obtain ⟨b₁', Sb₁, Tb₁', hb₁⟩ := ih₁ Su.shift rfl Tb₁ Tu' hΓ₁
      obtain ⟨b₂', Sb₂, Tb₂', hb₂⟩ := ih₂ Su.shift rfl Tb₂ Tu' hΓ₂
      have h₁ := hb₁.case₁ hA₁ hA₂ hΓ Ts (.app Tb₁ Tu') Tb₁' (.app Tb₂ Tu')
      have h₂ := hb₂.case₂ hA₁ hA₂ hΓ Ts Tb₁' (.app Tb₂ Tu') Tb₂'
      exact ⟨_, Term.StableValAt.case' Ss Sb₁ Sb₂, .case hA₁ hA₂ Ts Tb₁' Tb₂',
        .step (LogEq.app_case hA₁ hA₂ hΓ Ts Tb₁ Tb₂ Tu)
          (.case hA₁ hA₂ Ts (.app Tb₁ Tu') (.app Tb₂ Tu'))
          (h₁.trans (.case hA₁ hA₂ Ts Tb₁' (.app Tb₂ Tu')) h₂)⟩

/-- **A stable term reduces to a stable value** (`λ`s and `case`s around one,
for `n` arguments) by a chain: β innermost first, and unfolding fixed points. -/
theorem _root_.Term.Stable.reduce {Δ i} {t : Term} {n} : t.Stable n →
    ∀ {Γ A}, (Γ ⊢[Δ] t ⦂ A) → Ctx.Closed Γ →
      ∃ t', t'.StableValAt n ∧ (Γ ⊢[Δ] t' ⦂ A) ∧ LogEq.Plus Δ Γ i t t' A := by
  intro S Γ A T hΓ
  have hrefl := reflBelow i
  induction S generalizing Γ A with
  | var => exact ⟨_, .val .var, T, .single (reflexivity i T hΓ)⟩
  | unit => exact ⟨_, .val .unit, T, .single (reflexivity i T hΓ)⟩
  | chan => exact ⟨_, .val .chan, T, .single (reflexivity i T hΓ)⟩
  | never => exact ⟨_, .val .never, T, .single (reflexivity i T hΓ)⟩
  | delay => exact ⟨_, .val .delay, T, .single (reflexivity i T hΓ)⟩
  | lam0 => exact ⟨_, .val .lam, T, .single (reflexivity i T hΓ)⟩
  | lam _ ih =>
      cases T with | lam hA Tb =>
      obtain ⟨b', Sb, Tb', hb⟩ := ih Tb (hΓ.cons hA)
      exact ⟨_, .lam Sb, .lam hA Tb', hb.lam' hA hΓ Tb Tb'⟩
  | app _ _ ihs iht =>
      cases T with | app Ts Tt =>
      obtain ⟨s', Ss, Ts', hs⟩ := ihs Ts hΓ
      obtain ⟨t', ⟨St⟩, Tt', ht⟩ := iht Tt hΓ
      have h₁ := LogEq.Plus.map₂ hΓ (fun _ _ hs ht => LogEqR.app (CRel.substRel hΓ) hs ht)
        (fun T₁ T₂ => .app T₁ T₂) ⟨Ts, Ts'⟩ ⟨Tt, Tt'⟩ hs ht
      obtain ⟨r, Sr, Tr, hr⟩ := Ss.app St Ts' Tt' hΓ
      exact ⟨r, Sr, Tr, h₁.trans (.app Ts' Tt') hr⟩
  -- reduce the body, then unfold: the variable becomes a `delay`, a stable value
  | fix _ ih =>
      cases T with | fix hA Tb =>
      obtain ⟨b', Sb, Tb', hb⟩ := ih Tb (hΓ.cons (.delayA hA))
      have h₁ : LogEq.Plus _ _ _ _ _ _ := hb.map Tb Tb'
        (fun T₁ T₂ h => LogEq.fix hA hΓ ⟨T₁, T₂⟩ h)
        (fun T => .fix hA T)
      exact ⟨_, Term.StableValAt.inst .delay Sb, HasType.inst (Γ₁ := []) Tb' (.delay (.fix hA Tb')),
        h₁.trans (.fix hA Tb') (.single (LogEq.fix_unfold hA hΓ Tb'))⟩
  | case _ _ _ ih ih₁ ih₂ =>
      cases T with | case hA₁ hA₂ Ts Tb₁ Tb₂ =>
      have hΓ₁ : Ctx.Closed (_ :: Γ) := hΓ.cons hA₁
      have hΓ₂ : Ctx.Closed (_ :: Γ) := hΓ.cons hA₂
      obtain ⟨s', ⟨Ss⟩, Ts', hs⟩ := ih Ts hΓ
      obtain ⟨b₁', Sb₁, Tb₁', hb₁⟩ := ih₁ Tb₁ hΓ₁
      obtain ⟨b₂', Sb₂, Tb₂', hb₂⟩ := ih₂ Tb₂ hΓ₂
      have h₀ : LogEq.Plus _ _ _ _ _ _ := hs.map (F := (Term.case · _ _)) Ts Ts'
        (fun _ _ h => LogEq.case hΓ h (reflexivity i Tb₁ hΓ₁) (reflexivity i Tb₂ hΓ₂))
        (fun T => .case hA₁ hA₂ T Tb₁ Tb₂)
      have h₁ := hb₁.case₁ hA₁ hA₂ hΓ Ts' Tb₁ Tb₁' Tb₂
      have h₂ := hb₂.case₂ hA₁ hA₂ hΓ Ts' Tb₁' Tb₂ Tb₂'
      exact ⟨_, Term.StableValAt.case' Ss Sb₁ Sb₂, .case hA₁ hA₂ Ts' Tb₁' Tb₂',
        (h₀.trans (.case hA₁ hA₂ Ts' Tb₁ Tb₂) h₁).trans (.case hA₁ hA₂ Ts' Tb₁' Tb₂) h₂⟩
  | in1 _ ih =>
      cases T with | in1 hB Tt =>
      obtain ⟨t', ⟨St⟩, Tt', h⟩ := ih Tt hΓ
      exact ⟨_, .val (.in1 St), .in1 hB Tt', h.in1' hB Tt Tt'⟩
  | in2 _ ih =>
      cases T with | in2 hA Tt =>
      obtain ⟨t', ⟨St⟩, Tt', h⟩ := ih Tt hΓ
      exact ⟨_, .val (.in2 St), .in2 hA Tt', h.in2' hA Tt Tt'⟩
  | cons _ ih =>
      cases T with | cons hF Tt =>
      obtain ⟨t', ⟨St⟩, Tt', h⟩ := ih Tt hΓ
      exact ⟨_, .val (.cons St), .cons hF Tt',
        h.map Tt Tt' (fun _ _ h => LogEqR.cons hF h) (fun T => .cons hF T)⟩
  | wait _ ih =>
      cases T with | wait Tt =>
      obtain ⟨t', ⟨St⟩, Tt', h⟩ := ih Tt hΓ
      exact ⟨_, .val (.wait St), .wait Tt',
        h.map Tt Tt' (fun _ _ h => LogEqR.wait h hrefl) (fun T => .wait T)⟩
  | tail _ ih =>
      cases T with | tail Tt =>
      obtain ⟨t', ⟨St⟩, Tt', h⟩ := ih Tt hΓ
      exact ⟨_, .val (.tail St), .tail Tt',
        h.map Tt Tt' (fun _ _ h => LogEqR.tail h) (fun T => .tail T)⟩
  | watch _ ih =>
      cases T with | watch Tt =>
      obtain ⟨t', ⟨St⟩, Tt', h⟩ := ih Tt hΓ
      exact ⟨_, .val (.watch St), .watch Tt', h.watch' Tt Tt'⟩
  | pair _ _ ihs iht =>
      cases T with | pair Ts Tt =>
      obtain ⟨s', ⟨Ss⟩, Ts', hs⟩ := ihs Ts hΓ
      obtain ⟨t', ⟨St⟩, Tt', ht⟩ := iht Tt hΓ
      exact ⟨_, .val (.pair Ss St), .pair Ts' Tt',
        LogEq.Plus.map₂ hΓ (fun _ _ hs ht => LogEqR.pair (CRel.substRel hΓ) hs ht)
          (fun T₁ T₂ => .pair T₁ T₂) ⟨Ts, Ts'⟩ ⟨Tt, Tt'⟩ hs ht⟩
  | select _ _ ihs iht =>
      cases T with | select hA hB Ts Tt =>
      obtain ⟨s', ⟨Ss⟩, Ts', hs⟩ := ihs Ts hΓ
      obtain ⟨t', ⟨St⟩, Tt', ht⟩ := iht Tt hΓ
      exact ⟨_, .val (.select Ss St), .select hA hB Ts' Tt',
        LogEq.Plus.map₂ hΓ (fun _ _ hs ht => LogEqR.select (CRel.substRel hΓ) hA hB hs ht)
          (fun T₁ T₂ => .select hA hB T₁ T₂) ⟨Ts, Ts'⟩ ⟨Tt, Tt'⟩ hs ht⟩
  | appE _ _ ihs iht =>
      cases T with | appE Ts Tt =>
      obtain ⟨s', ⟨Ss⟩, Ts', hs⟩ := ihs Ts hΓ
      obtain ⟨t', ⟨St⟩, Tt', ht⟩ := iht Tt hΓ
      exact ⟨_, .val (.appE Ss St), .appE Ts' Tt',
        LogEq.Plus.map₂ hΓ (fun _ _ hs ht => LogEqR.appE (CRel.substRel hΓ) hs ht)
          (fun T₁ T₂ => .appE T₁ T₂) ⟨Ts, Ts'⟩ ⟨Tt, Tt'⟩ hs ht⟩
  | pr1 _ ih =>
      cases T with | pr1 Tt =>
      obtain ⟨t', ⟨St⟩, Tt', h⟩ := ih Tt hΓ
      exact ⟨_, .val (.pr1 St), .pr1 Tt',
        h.map Tt Tt' (fun _ _ h => LogEqR.pr1 h) (fun T => .pr1 T)⟩
  | pr2 _ ih =>
      cases T with | pr2 Tt =>
      obtain ⟨t', ⟨St⟩, Tt', h⟩ := ih Tt hΓ
      exact ⟨_, .val (.pr2 St), .pr2 Tt',
        h.map Tt Tt' (fun _ _ h => LogEqR.pr2 h) (fun T => .pr2 T)⟩
  | appA _ _ ihs iht =>
      cases T with | appA Ts Tt =>
      obtain ⟨s', ⟨Ss⟩, Ts', hs⟩ := ihs Ts hΓ
      obtain ⟨t', ⟨St⟩, Tt', ht⟩ := iht Tt hΓ
      exact ⟨_, .val (.appA Ss St), .appA Ts' Tt',
        LogEq.Plus.map₂ hΓ (fun _ _ hs ht => LogEqR.appA (CRel.substRel hΓ) hs ht)
          (fun T₁ T₂ => .appA T₁ T₂) ⟨Ts, Ts'⟩ ⟨Tt, Tt'⟩ hs ht⟩
  | recur hF _ _ ihs iht =>
      cases T with | recur hA hB Ts Tt =>
      have hΓs : Ctx.Closed (_ :: Γ) :=
        hΓ.cons (Typ.Wf.sub (hA.mu_body.mono (by omega)) (Typ.Wf.prod hA hB))
      obtain ⟨s', ⟨Ss⟩, Ts', hs⟩ := ihs Ts hΓs
      obtain ⟨t', ⟨St⟩, Tt', ht⟩ := iht Tt hΓ
      have h₁ : LogEq.Plus _ _ _ _ _ _ := hs.map (F := (Term.recur _ _ · _)) Ts Ts'
        (fun T₁ T₂ h => LogEq.recur hA hB hΓ ⟨T₁, T₂⟩ h (reflexivity i Tt hΓ))
        (fun T => .recur hA hB T Tt)
      have h₂ : LogEq.Plus _ _ _ _ _ _ := ht.map (F := (Term.recur _ _ s' ·)) Tt Tt'
        (fun _ _ h => LogEq.recur hA hB hΓ (.refl Ts') (reflexivity i Ts' hΓs) h)
        (fun T => .recur hA hB Ts' T)
      exact ⟨_, .val (.recur hF Ss St), .recur hA hB Ts' Tt',
        h₁.trans (.recur hA hB Ts' Tt) h₂⟩
  -- `s :: never`: only the head reduces
  | sig _ ih =>
      cases T with | sig Ts Tn =>
      obtain ⟨s', ⟨Ss⟩, Ts', h⟩ := ih Ts hΓ
      exact ⟨_, .val (.sig Ss), .sig Ts' Tn, h.sig_l hΓ Ts Ts' Tn⟩

/-- **β at a stable argument**, the variable used anywhere: a chain. -/
theorem LogEq.Plus.beta_stable {Δ Γ i A B b u} : A.Closed → Ctx.Closed Γ → (A :: Γ) ⊢[Δ] b ⦂ B →
    Γ ⊢[Δ] u ⦂ A → u.Stable 0 → LogEq.Plus Δ Γ i (Term.app (Term.lam b) u) (b.inst 0 u) B := by
  intro hA hΓ Tb Tu S
  obtain ⟨u', ⟨Su⟩, Tu', hu⟩ := S.reduce (i := i) Tu hΓ
  have Tf : Γ ⊢[Δ] Term.lam b ⦂ A ⟶ B := .lam hA Tb
  have h₁ := hu.app_r hΓ Tf Tu Tu'
  have h₂ := LogEq.Plus.congr_inst hA hΓ Tb Tu' Tu (hu.symm Tu LogEq.symm)
  exact h₁.trans (.app Tf Tu')
    (.step (LogEq.beta_stableVal hA hΓ Tb Tu' Su) (HasType.inst (Γ₁ := []) Tb Tu') h₂)

end Equality
