import Rizzo.Equality.Adequacy
import Rizzo.Equality.Calc
import Rizzo.Util.ReflectSteps

/-!
Refutations of equations, by two computed runs that show different heads
or different patterns of channels, or by a strategy of the environment that
wins the game of `RunRel`. A refutation also records that both sides are
typed: the theory derives no equation between untyped sides, so without
it a refutation could be vacuous.
-/

open Term Typ

/-- A context of closed types, checked by computation. -/
theorem Ctx.Closed.of_wfB {Γ : Ctx} : Γ.all (Typ.wfB 0) = true → Ctx.Closed Γ :=
  fun h => fun hA => Typ.wfB_iff.mp (List.all_eq_true.mp h _ hA)

-----------------------------------
-- Events                        --
-----------------------------------

/-- `unit` on a channel of type `𝟭` is an event of the machine. -/
theorem IsEvent.of_unitEvent {Δ e} : Reflect.unitEvent Δ e = true → ⊢[Δ] e ⦂Event :=
  Reflect.unitEvent_sound

/-- Events that are all `unit` on channels of type `𝟭` are well formed. -/
theorem Events.Wf.of_unit {Δ : ChanCtx} :
    ∀ {τ : Events}, τ.all (Reflect.unitEvent Δ) = true → Events.Wf Δ τ :=
  fun h e he => .of_unitEvent (List.all_eq_true.mp h e he)

/-- An event on `κ`. -/
abbrev tick (κ : Chan) : Event := κ ↦ Term.unit

-----------------------------------
-- Refutations                   --
-----------------------------------

/-- A refutation of `Γ ⊢ s = t ⦂ A`: both sides are typed and the equation
is not derivable. -/
structure Refuted (Δ : ChanCtx) (Γ : Ctx) (s t : Term) (A : Typ) : Prop where
  typed : Equality.Typed₂ Δ Γ s t A
  not_derivable : ¬ (Γ ⊢[Δ] s = t ⦂ A)

/-- A refutation carries over to sides equal to the refuted ones. -/
theorem Refuted.of_eq {Δ Γ s s' t t' A} (R : Refuted Δ Γ s' t' A)
    (E₁ : Γ ⊢[Δ] s = s' ⦂ A) (E₂ : Γ ⊢[Δ] t = t' ⦂ A) : Refuted Δ Γ s t A :=
  ⟨⟨E₁.presupposition.left, E₂.presupposition.left⟩,
    fun h => R.not_derivable (.trans (.sym E₁) (.trans h E₂))⟩

namespace RizzoNotation

/-- `[x : T, …] ⊬[Δ] s = t ⦂ A`: `Refuted Δ Γ s t A` with named variables. -/
scoped syntax:50 (name := rzRefuted)
  "[" rzBinder,+ "]" " ⊬[" term "] " rzt " = " rzt " ⦂ " term:60 : term

end RizzoNotation

namespace EqCalc

open Lean Meta Elab RizzoNotation

@[term_elab RizzoNotation.rzRefuted] def elabRzRefuted : Term.TermElab := fun stx _ => do
  let (_, Δ, Γ, ts, A) ← elabStatement stx #[6, 8] 10
  return mkAppN (mkConst ``Refuted) #[Δ, Γ, ts[0]!, ts[1]!, A]

end EqCalc

-----------------------------------
-- Refuting by different heads   --
-----------------------------------

/-- Different heads refute an equation: if `k` with the two (`λ`-abstracted)
sides in its hole shows the heads `h₁ ≠ h₂` of a value type after the same
events `τ`, soundness rules out the equation. By default the kernel runs
both sides, and the events carry `unit`. -/
theorem Refuted.of_heads {Δ} {Γ : Ctx} {s t k : Term} {A B : Typ} {τ h₁ h₂}
    (T : Equality.Typed₂ Δ Γ s t A) (Tk : [Γ.arrows A] ⊢[Δ] k ⦂ B.sig) (fuel : Nat := 1000)
    (hΓ : Γ.all (Typ.wfB 0) = true := by rfl) (hB : B.IsValueType := by decide)
    (hτ : Events.Wf Δ τ := by exact .of_unit rfl)
    (H₁ : Reflect.runHeadF fuel (k.sub (Term.nlam Γ.length s)) Δ τ = some h₁ := by decide +kernel)
    (H₂ : Reflect.runHeadF fuel (k.sub (Term.nlam Γ.length t)) Δ τ = some h₂ := by decide +kernel)
    (hne : h₁ ≠ h₂ := by simp) : Refuted Δ Γ s t A := by
  refine ⟨T, fun hst => ?_⟩
  obtain ⟨_, _, _, R₁⟩ := Reflect.runHeadF_sound H₁
  obtain ⟨_, _, _, R₂⟩ := Reflect.runHeadF_sound H₂
  obtain ⟨ρ, -, -, hobs⟩ :=
    Equality.EqJ.sound_sub (Equality.EqJ.nlam (Ctx.Closed.of_wfB hΓ) hst) Tk hτ R₁ R₂
  cases hobs with | sig hh => exact hne (hh.eq hB)

-----------------------------------
-- Refuting by channels shown    --
-----------------------------------

/-- Types whose observation is the channels shown: channels, and signals and pairs of such. -/
inductive Typ.ShowsChans : Typ → Prop
  | chan {A : Typ} : (Typ.chan A).ShowsChans
  | sig {B : Typ} : B.ShowsChans → B.sig.ShowsChans
  | prod {A B : Typ} : A.ShowsChans → B.ShowsChans → (A ⨂ B).ShowsChans

/-- Results equal up to a renaming show channels it pairs, one by one. -/
theorem Equality.ObsEqρ.chansShown {ρ : ChanRen} {G : Typ} : G.ShowsChans →
    ∀ {v₁ v₂ : Term}, Equality.ObsEqρ ρ G v₁ v₂ →
      List.Forall₂ ρ v₁.chansShown v₂.chansShown := by
  intro hG
  induction hG with
  | chan => intro v₁ v₂ h; cases h with | chan hb => exact .cons hb .nil
  | sig _ ih => intro v₁ v₂ h; cases h with | sig hh => exact (ih hh :)
  | prod _ _ ih₁ ih₂ => intro v₁ v₂ h; cases h with | pair ha hb => exact (List.rel_append (ih₁ ha) (ih₂ hb) :)

/-- Different channel patterns after the same events `τ` refute an equation. By default the
kernel runs both sides, and no event is sent. -/
theorem Refuted.of_shown {Δ} {Γ : Ctx} {s t k : Term} {A G : Typ} {p₁ p₂}
    (T : Equality.Typed₂ Δ Γ s t A) (Tk : [Γ.arrows A] ⊢[Δ] k ⦂ G) (τ : Events := [])
    (fuel : Nat := 1000) (hΓ : Γ.all (Typ.wfB 0) = true := by rfl)
    (hG : G.ShowsChans := by repeat constructor) (hτ : Events.Wf Δ τ := by exact .of_unit rfl)
    (H₁ : Reflect.shownF fuel (k.sub (Term.nlam Γ.length s)) Δ τ = some p₁ := by decide +kernel)
    (H₂ : Reflect.shownF fuel (k.sub (Term.nlam Γ.length t)) Δ τ = some p₂ := by decide +kernel)
    (hne : p₁ ≠ p₂ := by decide) : Refuted Δ Γ s t A := by
  refine ⟨T, fun hst => ?_⟩
  simp only [Reflect.shownF, Option.map_eq_some_iff] at H₁ H₂
  obtain ⟨r₁, R₁, rfl⟩ := H₁
  obtain ⟨r₂, R₂, rfl⟩ := H₂
  obtain ⟨ρ, -, hwf, hobs⟩ := Equality.EqJ.sound_sub
    (Equality.EqJ.nlam (Ctx.Closed.of_wfB hΓ) hst) Tk hτ (Reflect.reactsF_sound R₁)
    (Reflect.reactsF_sound R₂)
  exact hne (chanPattern_eq hwf.func hwf.inj (hobs.chansShown hG))

-----------------------------------
-- Refuting by a game            --
-----------------------------------

/-- The renaming of a game contains what is known of it. -/
theorem knownF_sound {n G ρ c₁ c₂} {P : List (Chan × Chan)} : G.ShowsChans →
    Equality.RunRel n G ρ c₁ c₂ → (∀ p ∈ P, ρ p.1 p.2) →
    ∃ P', knownF P c₁ c₂ = some P' ∧ ∀ p ∈ P', ρ p.1 p.2 := by
  intro hG H hP
  have hobs := H.obsEq.chansShown hG
  rw [heapSub_eq_locListSub, heapSub_eq_locListSub] at hobs
  obtain ⟨hlen, hzip⟩ := List.forall₂_iff_zip.mp hobs
  have hall : ∀ p ∈ (locListSub c₁.1.val c₁.2.1.entries).chansShown.zip
      (locListSub c₂.1.val c₂.2.1.entries).chansShown ++ P, ρ p.1 p.2 := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact hzip hp
    · exact hP p hp
  refine ⟨_, ?_, hall⟩
  simp only [knownF]
  rw [ite_eq_left]
  simp only [Bool.and_eq_true, beq_iff_eq]
  exact ⟨hlen, oneToOneB_of H.wf.func H.wf.inj hall⟩

theorem Strategy.moveOk_sound {ρ : ChanRen} {P : List (Chan × Chan)} {Δ₁ Δ₂ a b}
    {d : Option (Chan × Chan)} : (∀ p ∈ P, ρ p.1 p.2) → Strategy.moveOk P Δ₁ Δ₂ a b d = true →
    (⊢[Δ₁] (a ↦ (sentVal d).1) ⦂Event) ∧ (⊢[Δ₂] (b ↦ (sentVal d).2) ⦂Event) ∧
      ρ.Renames (sentVal d).1 (sentVal d).2 := by
  intro hP h
  cases d with
  | none =>
      simp only [moveOk, Bool.and_eq_true] at h
      exact ⟨.of_unitEvent h.1, .of_unitEvent h.2, .unit⟩
  | some d =>
      obtain ⟨d₁, d₂⟩ := d
      simp only [moveOk, Bool.and_eq_true] at h
      obtain ⟨⟨hd, h₁⟩, h₂⟩ := h
      exact ⟨chanChan_wf h₁, chanChan_wf h₂, .chan (hP (d₁, d₂) (by simpa using hd))⟩

/-- A known pair more: the renaming contains it too. -/
private theorem known_cons {ρ : Chan → Chan → Prop} {a b} {P : List (Chan × Chan)} : ρ a b →
    (∀ p ∈ P, ρ p.1 p.2) → ∀ p ∈ (a, b) :: P, ρ p.1 p.2 := by
  intro hab hP p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact hab
  · exact hP p hp

/-- Unpacks the check where the renaming pairs two channels of the same type. -/
private theorem paired_wins {P : List (Chan × Chan)} {a b} {l₁ l₂ : Option Typ} {w} : l₁ = l₂ →
    oneToOneB ((a, b) :: P) = true → (l₁ != l₂ || !oneToOneB ((a, b) :: P) || w) = true →
    w = true := by
  intro hl h1 h
  simpa [hl, h1] using h

/-- A strategy the check accepts beats every renaming containing `P`. -/
theorem Strategy.wins_sound {G : Typ} (hG : G.ShowsChans) {fuel} :
    ∀ (σ : Strategy) {n : Nat} {P : List (Chan × Chan)} {c₁ c₂ : MVal × Heap × ChanCtx}
      {ρ : ChanRen}, σ.wins fuel n P c₁ c₂ = true → (∀ p ∈ P, ρ p.1 p.2) →
      ¬ Equality.RunRel n G ρ c₁ c₂ := by
  intro σ
  induction σ with
  | stop =>
      intro n P c₁ c₂ ρ h hP H
      obtain ⟨P', e, -⟩ := knownF_sound hG H hP
      simp [Strategy.wins, e] at h
  | move a b d σ ih =>
      intro n P c₁ c₂ ρ h hP H
      obtain ⟨P', e, hP'⟩ := knownF_sound hG H hP
      simp only [Strategy.wins, e] at h
      cases n with
      | zero => simp at h
      | succ n =>
          simp only [Bool.and_eq_true] at h
          obtain ⟨⟨hab, hm⟩, h⟩ := h
          split at h
          · rename_i c₁' c₂' R₁ R₂
            obtain ⟨h₁, h₂, hv⟩ := Strategy.moveOk_sound hP' hm
            obtain ⟨ρ', hle, H'⟩ := H.both h₁ h₂ (hP' (a, b) (by simpa using hab)) hv
              (Reflect.reactF_sound R₁) (Reflect.reactF_sound R₂)
            exact ih h (fun p hp => hle (hP' p hp)) H'
          · simp at h
  | left a σ σs ih ihs =>
      intro n P c₁ c₂ ρ h hP H
      obtain ⟨P', e, hP'⟩ := knownF_sound hG H hP
      simp only [Strategy.wins, e, Bool.and_eq_true] at h
      obtain ⟨h₀, hs⟩ := h
      by_cases hp : ∃ b, ρ a b
      ·
        obtain ⟨b, hab⟩ := hp
        obtain ⟨T, l₁, l₂⟩ := H.wf.typed hab
        have hk := known_cons hab hP'
        exact ihs b (paired_wins (l₁.trans l₂.symm) (oneToOneB_of H.wf.func H.wf.inj hk)
          (List.all_eq_true.mp hs b (AList.mem_keys.mp (AList.mem_of_lookup_eq_some l₂)))) hk H
      ·
        cases n with
        | zero => simp at h₀
        | succ n =>
            simp only [Bool.and_eq_true] at h₀
            obtain ⟨ha, h₀⟩ := h₀
            split at h₀
            · rename_i c₁' R
              obtain ⟨ρ', hle, H'⟩ := H.stepL (.of_unitEvent ha) (fun κ hκ => hp ⟨κ, hκ⟩)
                ⟨_, .unit⟩ (Reflect.reactF_sound R)
              exact ih h₀ (fun p hp => hle (hP' p hp)) H'
            · simp at h₀
  | right b σ σs ih ihs =>
      intro n P c₁ c₂ ρ h hP H
      obtain ⟨P', e, hP'⟩ := knownF_sound hG H hP
      simp only [Strategy.wins, e, Bool.and_eq_true] at h
      obtain ⟨h₀, hs⟩ := h
      by_cases hp : ∃ a, ρ a b
      · obtain ⟨a, hab⟩ := hp
        obtain ⟨T, l₁, l₂⟩ := H.wf.typed hab
        have hk := known_cons hab hP'
        exact ihs a (paired_wins (l₁.trans l₂.symm) (oneToOneB_of H.wf.func H.wf.inj hk)
          (List.all_eq_true.mp hs a (AList.mem_keys.mp (AList.mem_of_lookup_eq_some l₁)))) hk H
      · cases n with
        | zero => simp at h₀
        | succ n =>
            simp only [Bool.and_eq_true] at h₀
            obtain ⟨hb, h₀⟩ := h₀
            split at h₀
            · rename_i c₂' R
              obtain ⟨ρ', hle, H'⟩ := H.stepR (.of_unitEvent hb) (fun κ hκ => hp ⟨κ, hκ⟩)
                ⟨_, .unit⟩ (Reflect.reactF_sound R)
              exact ih h₀ (fun p hp => hle (hP' p hp)) H'
            · simp at h₀

/-- A winning strategy `σ` of the environment, for `n` moves, refutes an equation. By default
the kernel plays the game. -/
theorem Refuted.of_game {Δ} {Γ : Ctx} {s t k : Term} {A G : Typ} {σ : Strategy} {n : Nat}
    (T : Equality.Typed₂ Δ Γ s t A) (Tk : [Γ.arrows A] ⊢[Δ] k ⦂ G) (fuel : Nat := 1000)
    (hΓ : Γ.all (Typ.wfB 0) = true := by rfl) (hG : G.ShowsChans := by repeat constructor)
    (H : Reflect.gameF fuel σ n (k.sub (Term.nlam Γ.length s)) (k.sub (Term.nlam Γ.length t)) Δ
      = true := by decide +kernel) : Refuted Δ Γ s t A := by
  refine ⟨T, fun hst => ?_⟩
  simp only [Reflect.gameF] at H
  split at H
  · rename_i c₁ c₂ I₁ I₂
    obtain ⟨ρ, hid, R⟩ := Equality.EqJ.sound_sub_run
      (Equality.EqJ.nlam (Ctx.Closed.of_wfB hΓ) hst) Tk n (Reflect.initF_sound I₁)
      (Reflect.initF_sound I₂)
    refine σ.wins_sound hG H (fun p hp => ?_) R
    obtain ⟨κ, hκ, rfl⟩ := List.mem_map.mp hp
    exact hid ⟨rfl, AList.mem_keys.mpr hκ⟩
  · simp at H
