import Rizzo.Equality.Renaming
import Rizzo.GarbageCollection

/-!
What the machine observes of a program, and the game in which two running
programs are compared; what a theory of equations is sound for. A result is
observed with its heap substituted in, up to everything at `⟶`, `Ⓐ` and `Ⓔ`,
and up to a renaming of the channels the two machines allocated. Also: safe
garbage collection does not change what is observed.
-/

open Typ Term

/-- Every event of `τ` is an event of the machine (`⊢[Δ] e ⦂Event`). -/
def Events.Wf (Δ : ChanCtx) (τ : List Event) : Prop := ∀ e ∈ τ, ⊢[Δ] e ⦂Event

namespace Equality

---------------------
-- The observation --
---------------------

/-- **The observation up to a renaming `ρ` of channels**: equality of results of
type `A` up to everything at `⟶`, `Ⓐ` or `Ⓔ` (so a signal's tail is not
observed), channels compared through `ρ`. Inductive since `F.sub (μ F)` is not
smaller than `μ F`. -/
inductive ObsEqρ (ρ : ChanRen) : Typ → Term → Term → Prop
  | unit : ObsEqρ ρ 𝟭 .unit .unit
  | chan {A κ₁ κ₂} : ρ κ₁ κ₂ → ObsEqρ ρ (.chan A) (.chan κ₁) (.chan κ₂)
  | pair {A B a₁ b₁ a₂ b₂} : ObsEqρ ρ A a₁ a₂ → ObsEqρ ρ B b₁ b₂ →
      ObsEqρ ρ (A ⨂ B) (.pair a₁ b₁) (.pair a₂ b₂)
  | in1 {A B a₁ a₂} : ObsEqρ ρ A a₁ a₂ → ObsEqρ ρ (A ⨁ B) (.in1 a₁) (.in1 a₂)
  | in2 {A B b₁ b₂} : ObsEqρ ρ B b₁ b₂ → ObsEqρ ρ (A ⨁ B) (.in2 b₁) (.in2 b₂)
  | sig {B h₁ t₁ h₂ t₂} : ObsEqρ ρ B h₁ h₂ → ObsEqρ ρ (.sig B) (.sig B h₁ t₁) (.sig B h₂ t₂)
  | cons {F u₁ u₂} : ObsEqρ ρ (F.sub (μ F)) u₁ u₂ → ObsEqρ ρ (μ F) (.cons F u₁) (.cons F u₂)
  | arr {A B v₁ v₂} : ObsEqρ ρ (A ⟶ B) v₁ v₂
  | delayA {A v₁ v₂} : ObsEqρ ρ (Ⓐ A) v₁ v₂
  | delayE {A v₁ v₂} : ObsEqρ ρ (Ⓔ A) v₁ v₂
  | var {n v} : ObsEqρ ρ (.var n) v v

/-- Observations compose, up to a renaming containing the composite. -/
lemma ObsEqρ.trans {ρ ρ' ρ'' : ChanRen} :
    (∀ κ₁ κ₂ κ₃, ρ κ₁ κ₂ → ρ' κ₂ κ₃ → ρ'' κ₁ κ₃) →
    ObsEqρ ρ A u v → ObsEqρ ρ' A v w → ObsEqρ ρ'' A u w := by
  intro hρ H H'
  induction H generalizing w with
  | unit => cases H'; exact .unit
  | chan hb => cases H' with | chan hb' => exact .chan (hρ _ _ _ hb hb')
  | pair _ _ ih₁ ih₂ => cases H' with | pair h₁ h₂ => exact .pair (ih₁ h₁) (ih₂ h₂)
  | in1 _ ih => cases H' with | in1 h => exact .in1 (ih h)
  | in2 _ ih => cases H' with | in2 h => exact .in2 (ih h)
  | sig _ ih => cases H' with | sig h => exact .sig (ih h)
  | cons _ ih => cases H' with | cons h => exact .cons (ih h)
  | arr => exact .arr
  | delayA => exact .delayA
  | delayE => exact .delayE
  | var => cases H'; exact .var

/-- The observation under the converse renaming. -/
lemma ObsEqρ.swap {ρ : ChanRen} : ObsEqρ ρ A u v → ObsEqρ ρ.swap A v u := by
  intro h
  induction h with
  | chan hb => exact .chan hb
  | _ => constructor <;> assumption

/-- At a value type the observation is plain equality, whatever the renaming. -/
lemma ObsEqρ.eq {ρ : ChanRen} {A : Typ} : A.IsValueType → ObsEqρ ρ A v₁ v₂ → v₁ = v₂ := by
  intro hA h
  induction h with
  | unit | var => rfl
  | pair _ _ ih₁ ih₂ => rw [ih₁ hA.1, ih₂ hA.2]
  | in1 _ ih => rw [ih hA.1]
  | in2 _ ih => rw [ih hA.2]
  | cons _ ih => rw [ih (Typ.IsValueType.sub hA hA)]
  | _ => exact absurd hA id

/-- **Two runs from `Δ` show the same, up to the channels they allocated**: up to
a one-to-one, type-preserving renaming of their final channels that is the identity
on `Δ`. -/
def ObsEqν (Δ : ChanCtx) (A : Typ) (r₁ r₂ : Term × ChanCtx) : Prop :=
  ∃ ρ : ChanRen, (ChanRen.id Δ).Le ρ ∧ Chans.Wf ⟨r₁.2, r₂.2, ρ⟩ ∧ ObsEqρ ρ A r₁.1 r₂.1

/-- At a value type the two runs show equal results. -/
lemma ObsEqν.eq {Δ A} {r₁ r₂ : Term × ChanCtx} : A.IsValueType → ObsEqν Δ A r₁ r₂ → r₁.1 = r₂.1 :=
  fun hA ⟨_, _, _, h⟩ => h.eq hA

lemma ObsEqν.symm {Δ A} {r₁ r₂ : Term × ChanCtx} : ObsEqν Δ A r₁ r₂ → ObsEqν Δ A r₂ r₁ := by
  rintro ⟨ρ, hid, hwf, h⟩
  refine ⟨ρ.swap, ?_, hwf.swap, h.swap⟩
  rintro κ _ ⟨rfl, hκ⟩
  exact hid ⟨rfl, hκ⟩

lemma ObsEqν.trans {Δ A} {r₁ r₂ r₃ : Term × ChanCtx} : ObsEqν Δ A r₁ r₂ → ObsEqν Δ A r₂ r₃ →
    ObsEqν Δ A r₁ r₃ := by
  rintro ⟨ρ, hid, hwf, h⟩ ⟨ρ', hid', hwf', h'⟩
  refine ⟨ρ.comp ρ', ?_, hwf.comp hwf', ObsEqρ.trans (ρ := ρ) (ρ' := ρ') (fun _ κ _ a b => ⟨κ, a, b⟩) h h'⟩
  rintro κ _ ⟨rfl, hκ⟩
  exact ⟨κ, hid ⟨rfl, hκ⟩, hid' ⟨rfl, hκ⟩⟩

--------------
-- The game --
--------------

/-- **The game** over a step relation: two machines correspond for `n` more steps under a
one-to-one, type-preserving renaming `ρ` of their channels: they show the same up to `ρ`,
and after every move of the environment (events on related channels to both, or an event
on an unpaired channel to one) they correspond for `n - 1` steps under an extension of
`ρ`. Event values may mention related channels, renamed by `ρ`. -/
def RunRelOn (step : MVal × Heap × ChanCtx → Event → MVal × Heap × ChanCtx → Prop) :
    Nat → Typ → ChanRen → MVal × Heap × ChanCtx → MVal × Heap × ChanCtx → Prop
  | 0, A, ρ, (v₁, η₁, Δ₁), (v₂, η₂, Δ₂) =>
      Chans.Wf ⟨Δ₁, Δ₂, ρ⟩ ∧ ObsEqρ ρ A (v₁.val.heapSub η₁) (v₂.val.heapSub η₂)
  | n + 1, A, ρ, (v₁, η₁, Δ₁), (v₂, η₂, Δ₂) =>
      Chans.Wf ⟨Δ₁, Δ₂, ρ⟩ ∧ ObsEqρ ρ A (v₁.val.heapSub η₁) (v₂.val.heapSub η₂) ∧
      (∀ e₁ e₂ c₁ c₂, ⊢[Δ₁] e₁ ⦂Event → ⊢[Δ₂] e₂ ⦂Event → ρ e₁.chan e₂.chan →
        ρ.Renames e₁.val e₂.val → step (v₁, η₁, Δ₁) e₁ c₁ → step (v₂, η₂, Δ₂) e₂ c₂ →
        ∃ ρ', ρ.Le ρ' ∧ RunRelOn step n A ρ' c₁ c₂) ∧
      (∀ e₁ c₁, ⊢[Δ₁] e₁ ⦂Event → (∀ κ, ¬ ρ e₁.chan κ) → ρ.Covers e₁.val →
        step (v₁, η₁, Δ₁) e₁ c₁ → ∃ ρ', ρ.Le ρ' ∧ RunRelOn step n A ρ' c₁ (v₂, η₂, Δ₂)) ∧
      (∀ e₂ c₂, ⊢[Δ₂] e₂ ⦂Event → (∀ κ, ¬ ρ κ e₂.chan) → ρ.swap.Covers e₂.val →
        step (v₂, η₂, Δ₂) e₂ c₂ → ∃ ρ', ρ.Le ρ' ∧ RunRelOn step n A ρ' (v₁, η₁, Δ₁) c₂)

/-- **The game** of the machine's steps. -/
abbrev RunRel := RunRelOn ReactStep

namespace RunRelOn

variable {step : MVal × Heap × ChanCtx → Event → MVal × Heap × ChanCtx → Prop}

lemma wf {n A ρ} {c₁ c₂ : MVal × Heap × ChanCtx} : RunRelOn step n A ρ c₁ c₂ →
    Chans.Wf ⟨c₁.2.2, c₂.2.2, ρ⟩ := by
  intro H
  obtain ⟨v₁, η₁, Δ₁⟩ := c₁
  obtain ⟨v₂, η₂, Δ₂⟩ := c₂
  cases n <;> (rw [RunRelOn] at H; exact H.1)

lemma obsEq {n A ρ} {c₁ c₂ : MVal × Heap × ChanCtx} : RunRelOn step n A ρ c₁ c₂ →
    ObsEqρ ρ A (c₁.1.val.heapSub c₁.2.1) (c₂.1.val.heapSub c₂.2.1) := by
  intro H
  obtain ⟨v₁, η₁, Δ₁⟩ := c₁
  obtain ⟨v₂, η₂, Δ₂⟩ := c₂
  cases n <;> (rw [RunRelOn] at H; first | exact H.2 | exact H.2.1)

/-- A move of the environment for both machines. -/
lemma both {n A ρ} {c₁ c₂ c₁' c₂' : MVal × Heap × ChanCtx} {e₁ e₂}
    (H : RunRelOn step (n + 1) A ρ c₁ c₂) (h₁ : ⊢[c₁.2.2] e₁ ⦂Event) (h₂ : ⊢[c₂.2.2] e₂ ⦂Event)
    (hb : ρ e₁.chan e₂.chan) (hv : ρ.Renames e₁.val e₂.val) (S₁ : step c₁ e₁ c₁')
    (S₂ : step c₂ e₂ c₂') : ∃ ρ', ρ.Le ρ' ∧ RunRelOn step n A ρ' c₁' c₂' := by
  obtain ⟨v₁, η₁, Δ₁⟩ := c₁
  obtain ⟨v₂, η₂, Δ₂⟩ := c₂
  rw [RunRelOn] at H
  exact H.2.2.1 e₁ e₂ c₁' c₂' h₁ h₂ hb hv S₁ S₂

/-- A move of the environment for the left machine alone. -/
lemma stepL {n A ρ} {c₁ c₂ c₁' : MVal × Heap × ChanCtx} {e} : RunRelOn step (n + 1) A ρ c₁ c₂ →
    ⊢[c₁.2.2] e ⦂Event → (∀ κ, ¬ ρ e.chan κ) → ρ.Covers e.val → step c₁ e c₁' →
    ∃ ρ', ρ.Le ρ' ∧ RunRelOn step n A ρ' c₁' c₂ := by
  intro H h hun hv S
  obtain ⟨v₁, η₁, Δ₁⟩ := c₁
  obtain ⟨v₂, η₂, Δ₂⟩ := c₂
  rw [RunRelOn] at H
  exact H.2.2.2.1 e c₁' h hun hv S

/-- A move of the environment for the right machine alone. -/
lemma stepR {n A ρ} {c₁ c₂ c₂' : MVal × Heap × ChanCtx} {e} : RunRelOn step (n + 1) A ρ c₁ c₂ →
    ⊢[c₂.2.2] e ⦂Event → (∀ κ, ¬ ρ κ e.chan) → ρ.swap.Covers e.val → step c₂ e c₂' →
    ∃ ρ', ρ.Le ρ' ∧ RunRelOn step n A ρ' c₁ c₂' := by
  intro H h hun hv S
  obtain ⟨v₁, η₁, Δ₁⟩ := c₁
  obtain ⟨v₂, η₂, Δ₂⟩ := c₂
  rw [RunRelOn] at H
  exact H.2.2.2.2 e c₂' h hun hv S

/-- A game over more steps is harder to win. -/
lemma mono {step' : MVal × Heap × ChanCtx → Event → MVal × Heap × ChanCtx → Prop}
    (h : ∀ {c e c'}, step' c e c' → step c e c') :
    ∀ {n A ρ} {c₁ c₂ : MVal × Heap × ChanCtx}, RunRelOn step n A ρ c₁ c₂ →
      RunRelOn step' n A ρ c₁ c₂
  | 0, A, ρ, (v₁, η₁, Δ₁), (v₂, η₂, Δ₂), H => by rw [RunRelOn] at H ⊢; exact H
  | n + 1, A, ρ, (v₁, η₁, Δ₁), (v₂, η₂, Δ₂), H => by
      rw [RunRelOn] at H ⊢
      obtain ⟨hw, ho, hb, hl, hr⟩ := H
      refine ⟨hw, ho, fun e₁ e₂ c₁ c₂ h₁ h₂ hc hv S₁ S₂ => ?_, fun e₁ c₁ h₁ hu hv S₁ => ?_,
        fun e₂ c₂ h₂ hu hv S₂ => ?_⟩
      · obtain ⟨ρ', hρ, H'⟩ := hb e₁ e₂ c₁ c₂ h₁ h₂ hc hv (h S₁) (h S₂)
        exact ⟨ρ', hρ, mono h H'⟩
      · obtain ⟨ρ', hρ, H'⟩ := hl e₁ c₁ h₁ hu hv (h S₁)
        exact ⟨ρ', hρ, mono h H'⟩
      · obtain ⟨ρ', hρ, H'⟩ := hr e₂ c₂ h₂ hu hv (h S₂)
        exact ⟨ρ', hρ, mono h H'⟩

end RunRelOn

end Equality

-----------------------------------
-- Memory management             --
-----------------------------------

open Equality

/-- **A value is observed as every renaming of it.** -/
lemma Term.Ren.obsEqρ {φ : LocRel} {ρ : ChanRen} {H : HeapTy} {Δ : ChanCtx} {Γ : Ctx}
    {u₁ u₂ : Term} {A : Typ} : IsValue u₁ → Γ ⊢[Δ, H] u₁ ⦂ A → Term.Ren φ ρ u₁ u₂ →
    ObsEqρ ρ A u₁ u₂ := by
  intro V
  induction V generalizing A u₂ with
  | unit => intro T h; cases T; cases h; exact .unit
  | chan => intro T h; cases T; cases h with | chan hb => exact .chan hb
  | lam => intro T _; cases T; exact .arr
  | in1 _ ih => intro T h; cases T with | in1 _ T => cases h with | in1 h => exact .in1 (ih T h)
  | in2 _ ih => intro T h; cases T with | in2 _ T => cases h with | in2 h => exact .in2 (ih T h)
  | pair _ _ ih₁ ih₂ =>
      intro T h
      cases T with | pair T₁ T₂ =>
      cases h with | pair h₁ h₂ => exact .pair (ih₁ T₁ h₁) (ih₂ T₂ h₂)
  | cons _ ih => intro T h; cases T with | cons _ T => cases h with | cons h => exact .cons (ih T h)
  | sig _ _ ih _ => intro T h; cases T with | sig T _ => cases h with | sig h _ => exact .sig (ih T h)
  | delay => intro T _; cases T; exact .delayA
  | wait | appE | never | select | watch => intro T _; cases T; exact .delayE

/-- **A run under any safe collection shows what the plain run shows.** -/
theorem Steps.gc_obs {Δ : ChanCtx} {t : Term} {A : Typ} {τ : Events} {v₁ v₂ : MVal}
    {η₁ η₂ : Heap} {Δ₁ Δ₂ : ChanCtx} : ⊢[Δ] t ⦂ A → Events.Wf Δ τ →
    (t, Δ) [τ]⟹+ (v₁, η₁, Δ₁) → (t, Δ) [τ]⟹+ᵍᶜ (v₂, η₂, Δ₂) →
    ObsEqν Δ A (v₁.val.heapSub η₁, Δ₁) (v₂.val.heapSub η₂, Δ₂) := by
  intro T hτ S₁ S₂
  obtain ⟨ρ, hid, typed, func, inj, r⟩ := Steps.gc_sim T hτ S₁ S₂
  have Tv := Steps.welltyped T S₁
  have Th := Steps.preserve T S₁
  exact ⟨ρ, hid, ⟨typed, func, inj⟩,
    r.obsEqρ (IsValue.heapSub v₁.property.gvalue Tv Th) (HasType.heapSub Tv Th)⟩

/-- **What a program shows is compatible with any safe memory management.** -/
theorem Reacts.gc_obs {Δ : ChanCtx} {t : Term} {A : Typ} {τ : Events} {r₁ r₂ : Term × ChanCtx} :
    ⊢[Δ] t ⦂ A → Events.Wf Δ τ → (t, Δ) [τ]⤳ r₁ → (t, Δ) [τ]⤳ᵍᶜ r₂ → ObsEqν Δ A r₁ r₂ := by
  intro T hτ R₁ R₂
  cases R₁ with | reacts S₁ =>
  cases R₂ with | reacts S₂ =>
  exact Steps.gc_obs T hτ S₁ S₂

/-- **Two runs under safe collections show the same.** -/
theorem StepsGc.sim_sym {Δ : ChanCtx} {t : Term} {A : Typ} {τ : Events} {v₁ v₂ : MVal}
    {η₁ η₂ : Heap} {Δ₁ Δ₂ : ChanCtx} : ⊢[Δ] t ⦂ A → Events.Wf Δ τ →
    (t, Δ) [τ]⟹+ᵍᶜ (v₁, η₁, Δ₁) → (t, Δ) [τ]⟹+ᵍᶜ (v₂, η₂, Δ₂) →
    ObsEqν Δ A (v₁.val.heapSub η₁, Δ₁) (v₂.val.heapSub η₂, Δ₂) := by
  intro T hτ S₁ S₂
  obtain ⟨⟨v, η, Δ'⟩, S⟩ := Steps.exists T hτ
  exact (Steps.gc_obs T hτ S S₁).symm.trans (Steps.gc_obs T hτ S S₂)

-----------------------------------
-- The game with collections     --
-----------------------------------

namespace Equality

/-- **The game with collections**: `RunRel` with collecting steps (`ReactStepGc`). -/
abbrev RunRelGc := RunRelOn ReactStepGc

/-- The game with collections is harder to win than the plain game. -/
lemma RunRelGc.runRel {n A ρ} {c₁ c₂ : MVal × Heap × ChanCtx} :
    RunRelGc n A ρ c₁ c₂ → RunRel n A ρ c₁ c₂ :=
  RunRelOn.mono ReactStep.toGc

end Equality

lemma GcSim.wf {Δ : ChanCtx} {φ : LocRel} {ρ : ChanRen} {v₁ v₂ : MVal} {ε₁ ε₂ : Env} :
    GcSim Δ φ ρ v₁ ε₁ v₂ ε₂ → Chans.Wf ⟨ε₁.chans, ε₂.chans, ρ⟩ :=
  fun S => ⟨S.typed, S.func, S.inj⟩

/-- A collected machine shows what the plain machine it simulates shows. -/
lemma GcSim.obsEqρ {Δ Δ' Δ₂ : ChanCtx} {t : Term} {A : Typ} {τ : Events} {φ : LocRel}
    {ρ : ChanRen} {v v₂ : MVal} {η η₂ : Heap} {D : (∅ : Heap).Disjoint η}
    {D₂ : (∅ : Heap).Disjoint η₂} : ⊢[Δ] t ⦂ A → (t, Δ) [τ]⟹+ (v, η, Δ') →
    GcSim Δ φ ρ v (∅ ✓[D] η ⧸ Δ') v₂ (∅ ✓[D₂] η₂ ⧸ Δ₂) →
    ObsEqρ ρ A (v.val.heapSub η) (v₂.val.heapSub η₂) := by
  intro T S G
  have Tv := Steps.welltyped T S
  have Th := Steps.preserve T S
  have T' := HasType.heapSub Tv Th
  exact (G.heapSub.restrict_left fun l _ _ hl => AList.notMem_empty _ (T'.locs_sub l hl)).obsEqρ
    (IsValue.heapSub v.property.gvalue Tv Th) T'

/-- **Two machines that simulate one plain machine correspond in the game with
collections**, under the composite renaming. The plain machine takes each move,
renamed; for a one-sided move it steps alone w.r.t. the other side. -/
theorem GcSim.runRelGc {Δ : ChanCtx} {t : Term} {A : Typ} (T : ⊢[Δ] t ⦂ A) :
    ∀ (n : Nat) {τ : Events} {v v₁ v₂ : MVal} {η η₁ η₂ : Heap} {Δ' Δ₁ Δ₂ : ChanCtx}
      {φ₁ φ₂ : LocRel} {ρ₁ ρ₂ : ChanRen}, (t, Δ) [τ]⟹+ (v, η, Δ') →
    GcSim Δ φ₁ ρ₁ v (∅ ✓[η.empty_disjoint] η ⧸ Δ') v₁ (∅ ✓[η₁.empty_disjoint] η₁ ⧸ Δ₁) →
    GcSim Δ φ₂ ρ₂ v (∅ ✓[η.empty_disjoint] η ⧸ Δ') v₂ (∅ ✓[η₂.empty_disjoint] η₂ ⧸ Δ₂) →
    RunRelGc n A (ρ₁.swap.comp ρ₂) (v₁, η₁, Δ₁) (v₂, η₂, Δ₂) := by
  intro n
  induction n with
  | zero =>
      intro τ v v₁ v₂ η η₁ η₂ Δ' Δ₁ Δ₂ φ₁ φ₂ ρ₁ ρ₂ S G₁ G₂
      rw [RunRelGc, RunRelOn]
      exact ⟨G₁.wf.swap.comp G₂.wf, ObsEqρ.trans (ρ := ρ₁.swap) (ρ' := ρ₂)
        (fun _ κ _ a b => ⟨κ, a, b⟩) (G₁.obsEqρ T S).swap (G₂.obsEqρ T S)⟩
  | succ n ih =>
      intro τ v v₁ v₂ η η₁ η₂ Δ' Δ₁ Δ₂ φ₁ φ₂ ρ₁ ρ₂ S G₁ G₂
      rw [RunRelGc, RunRelOn]
      refine ⟨G₁.wf.swap.comp G₂.wf, ObsEqρ.trans (ρ := ρ₁.swap) (ρ' := ρ₂)
        (fun _ κ _ a b => ⟨κ, a, b⟩) (G₁.obsEqρ T S).swap (G₂.obsEqρ T S), ?_, ?_, ?_⟩
      · -- events for both machines
        intro e₁ e₂ c₁ c₂ h₁ h₂ hb hv R₁ R₂
        obtain ⟨κ, hb₁, hb₂⟩ := hb
        obtain ⟨w, hw₁, hw₂⟩ := ChanRen.Renames.split hv
        have he : ⊢[Δ'] (κ ↦ w) ⦂Event := IsEvent.renames G₁.wf.swap h₁ hb₁ hw₁
        obtain ⟨η', Δ'', R⟩ := Steps.productivity T S he
        obtain ⟨v₁', η₁', Δ₁'⟩ := c₁
        obtain ⟨v₂', η₂', Δ₂'⟩ := c₂
        obtain ⟨-, rfl, φ₁', ρ₁', hρ₁, G₁'⟩ := ReactStepGc.sim (e₁ := κ ↦ w) G₁ hb₁ hw₁.swap R R₁
        obtain ⟨-, rfl, φ₂', ρ₂', hρ₂, G₂'⟩ := ReactStepGc.sim (e₁ := κ ↦ w) G₂ hb₂ hw₂ R R₂
        exact ⟨_, ChanRen.Le.comp (fun a b h => hρ₁ b a h) (fun a b h => hρ₂ a b h),
          ih (.react S he R) G₁' G₂'⟩
      · -- an event for the left machine alone
        intro e₁ c₁ h₁ hu hv R₁
        obtain ⟨κ, hb₁⟩ := G₁.total h₁.chan_mem
        have hu₂ : ∀ κ₂, ¬ ρ₂ κ κ₂ := fun κ₂ h => hu κ₂ ⟨κ, hb₁, h⟩
        obtain ⟨w₂, hw⟩ := hv
        obtain ⟨w, hw₁, -⟩ := ChanRen.Renames.split hw
        have he : ⊢[Δ'] (κ ↦ w) ⦂Event := IsEvent.renames G₁.wf.swap h₁ hb₁ hw₁
        obtain ⟨η', Δ'', R⟩ := Steps.productivity T S he
        obtain ⟨v₁', η₁', Δ₁'⟩ := c₁
        obtain ⟨-, rfl, φ₁', ρ₁', hρ₁, G₁'⟩ := ReactStepGc.sim (e₁ := κ ↦ w) G₁ hb₁ hw₁.swap R R₁
        obtain ⟨-, G₂'⟩ := ReactStep.alone G₂ hu₂ R
        exact ⟨_, ChanRen.Le.comp (fun a b h => hρ₁ b a h) (ChanRen.Le.refl _),
          ih (.react S he R) G₁' G₂'⟩
      · -- an event for the right machine alone
        intro e₂ c₂ h₂ hu hv R₂
        obtain ⟨κ, hb₂⟩ := G₂.total h₂.chan_mem
        have hu₁ : ∀ κ₁, ¬ ρ₁ κ κ₁ := fun κ₁ h => hu κ₁ ⟨κ, h, hb₂⟩
        obtain ⟨w₁, hw⟩ := hv
        obtain ⟨w, hw₂, -⟩ := ChanRen.Renames.split (ρ := ρ₂.swap) (ρ' := ρ₁)
          (hw.mono le_rfl fun _ _ ⟨k, h₁, h₂⟩ => ⟨k, h₂, h₁⟩)
        have he : ⊢[Δ'] (κ ↦ w) ⦂Event := IsEvent.renames G₂.wf.swap h₂ hb₂ hw₂
        obtain ⟨η', Δ'', R⟩ := Steps.productivity T S he
        obtain ⟨v₂', η₂', Δ₂'⟩ := c₂
        obtain ⟨-, G₁'⟩ := ReactStep.alone G₁ hu₁ R
        obtain ⟨-, rfl, φ₂', ρ₂', hρ₂, G₂'⟩ := ReactStepGc.sim (e₁ := κ ↦ w) G₂ hb₂ hw₂.swap R R₂
        exact ⟨_, ChanRen.Le.comp (ChanRen.Le.refl _) (fun a b h => hρ₂ a b h),
          ih (.react S he R) G₁' G₂'⟩

/-- **Safe memory management is unobservable, also in the game.** Once
initialised, a well-typed program wins the game with collections against itself. -/
theorem InitStep.gc_run {Δ : ChanCtx} {t : Term} {A : Typ} {c : MVal × Heap × ChanCtx} :
    ⊢[Δ] t ⦂ A → (t, Δ) init⟹ c → ∀ n, RunRelGc n A (ChanRen.id c.2.2) c c := by
  intro T I n
  obtain ⟨v, η, Δ'⟩ := c
  have S : (t, Δ) [[]]⟹+ (v, η, Δ') := .init I
  have G := GcSim.refl_start (A := A) (InitStep.incr_chans I) (Steps.preserve T S)
    (Steps.welltyped T S)
  have hid : (ChanRen.id Δ').swap.comp (ChanRen.id Δ') = ChanRen.id Δ' := by
    funext a b
    apply propext
    constructor
    · rintro ⟨k, ⟨rfl, -⟩, h⟩; exact h
    · intro h; exact ⟨a, ⟨rfl, h.2⟩, h⟩
  have H := GcSim.runRelGc T n S G G
  rwa [hid] at H
