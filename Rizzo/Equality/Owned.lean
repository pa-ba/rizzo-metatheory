import Rizzo.Equality.Symmetry
import Rizzo.Equality.Subst

/-!
The owned relation: values equal as a value that is used once, now, and stored as the
tail of one signal, owning a list of private signals per side. At an `Ⓔ`-free type it is
`VRel`.
-/

open Typ

namespace Equality

-----------------------
-- Owned signals     --
-----------------------

/-- **What a pair of owned values owns**: signals the evaluation from `W` to `W'`
allocated and no island of `W'` accounts for, a list per side. -/
structure Owned (W W' : World) (os₁ os₂ : List Loc) : Prop where
  mem₁ : ∀ r ∈ os₁, r ∈ W'.ε₁.now
  mem₂ : ∀ r ∈ os₂, r ∈ W'.ε₂.now
  new₁ : ∀ r ∈ os₁, r ∉ W.ε₁.now
  new₂ : ∀ r ∈ os₂, r ∉ W.ε₂.now
  free₁ : ∀ r ∈ os₁, ∀ κ ∈ W'.isl, r ∉ κ.locs₁
  free₂ : ∀ r ∈ os₂, ∀ κ ∈ W'.isl, r ∉ κ.locs₂

namespace Owned

variable {W W' : World} {os₁ os₂ : List Loc}

lemma nil : Owned W W' [] [] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp

/-- At most one signal per side, as an `Ⓔ`-value owns them. -/
lemma ofOption {o₁ o₂ : Option Loc} :
    (∀ r ∈ o₁, r ∈ W'.ε₁.now) → (∀ r ∈ o₂, r ∈ W'.ε₂.now) →
    (∀ r ∈ o₁, r ∉ W.ε₁.now) → (∀ r ∈ o₂, r ∉ W.ε₂.now) →
    (∀ r ∈ o₁, ∀ κ ∈ W'.isl, r ∉ κ.locs₁) → (∀ r ∈ o₂, ∀ κ ∈ W'.isl, r ∉ κ.locs₂) →
    Owned W W' o₁.toList o₂.toList :=
  fun m₁ m₂ n₁ n₂ f₁ f₂ =>
    ⟨by simpa using m₁, by simpa using m₂, by simpa using n₁, by simpa using n₂, by simpa using f₁,
      by simpa using f₂⟩

/-- One more signal per side. -/
lemma cons {ℓ₁ ℓ₂} : ℓ₁ ∈ W'.ε₁.now → ℓ₂ ∈ W'.ε₂.now → ℓ₁ ∉ W.ε₁.now → ℓ₂ ∉ W.ε₂.now →
    (∀ κ ∈ W'.isl, ℓ₁ ∉ κ.locs₁) → (∀ κ ∈ W'.isl, ℓ₂ ∉ κ.locs₂) → Owned W W' os₁ os₂ →
    Owned W W' (ℓ₁ :: os₁) (ℓ₂ :: os₂) :=
  fun m₁ m₂ n₁ n₂ f₁ f₂ h =>
    ⟨List.forall_mem_cons.2 ⟨m₁, h.mem₁⟩, List.forall_mem_cons.2 ⟨m₂, h.mem₂⟩,
      List.forall_mem_cons.2 ⟨n₁, h.new₁⟩, List.forall_mem_cons.2 ⟨n₂, h.new₂⟩,
      List.forall_mem_cons.2 ⟨f₁, h.free₁⟩, List.forall_mem_cons.2 ⟨f₂, h.free₂⟩⟩

/-- Ownership persists in every later result: new islands cover only new signals. -/
lemma ext {i W''} : Owned W W' os₁ os₂ → World.Ext i W' W'' → Owned W W'' os₁ os₂ := by
  intro h X
  refine ⟨fun r hr => AList.le.mem X.now₁ (h.mem₁ r hr), fun r hr => AList.le.mem X.now₂ (h.mem₂ r hr),
    h.new₁, h.new₂, fun r hr κ hκ hx => ?_, fun r hr κ hκ hx => ?_⟩
  · rcases X.fresh.isl κ hκ with hκ' | ⟨n, -⟩
    · exact h.free₁ r hr κ hκ' hx
    · exact n r hx (h.mem₁ r hr)
  · rcases X.fresh.isl κ hκ with hκ' | ⟨-, n⟩
    · exact h.free₂ r hr κ hκ' hx
    · exact n r hx (h.mem₂ r hr)

/-- …and for every world below the start. -/
lemma of_le {W₀ : World} : Owned W W' os₁ os₂ → W₀.le W → Owned W₀ W' os₁ os₂ :=
  fun h hle => ⟨h.mem₁, h.mem₂, fun r hr m => h.new₁ r hr (AList.le.mem hle.now₁ m),
    fun r hr m => h.new₂ r hr (AList.le.mem hle.now₂ m), h.free₁, h.free₂⟩

lemma swap : Owned W W' os₁ os₂ → Owned W.swap W'.swap os₂ os₁ := by
  intro h
  refine ⟨by simpa using h.mem₂, by simpa using h.mem₁, by simpa using h.new₂,
    by simpa using h.new₁, fun r hr κ hκ hx => ?_, fun r hr κ hκ hx => ?_⟩
  · exact h.free₂ r hr κ.swap (World.mem_swap_isl.mp hκ) (by simpa using hx)
  · exact h.free₁ r hr κ.swap (World.mem_swap_isl.mp hκ) (by simpa using hx)

end Owned

/-- A tick world, seen from the other machine. -/
lemma Tick.swap {i} {W W' : World} {τ : TickEv} : Tick i W τ W' → Tick i W.swap τ.swap W'.swap := by
  intro T
  have h := (TickL.swap_iff (relC := relStd)).mpr T
  rwa [relStd_swap] at h

------------------------
-- The owned relation --
------------------------

mutual
/-- **The owned relation** at a closed type, with the owned relation on terms. Related
values own nothing (`vrel`); `OwnRel` at `Ⓔ`; one component owns at `⨂`, the payload
at `⨁` and `μ`, the heads at `Sig` (of an island's holders); a function or a delayed
computation owns nothing, and its results are owned terms at every run. -/
inductive Own : Typ → Nat → World → List Loc → List Loc → MVal → MVal → Prop
  | vrel {A i W} {v₁ v₂ : MVal} : VRel i A W v₁ v₂ → Own A i W [] [] v₁ v₂
  | delayE {A i W o₁ o₂} {v₁ v₂ : MVal} : OwnRel i A W o₁ o₂ v₁ v₂ →
      Own (Ⓔ A) i W o₁.toList o₂.toList v₁ v₂
  | pairL {A B i W os₁ os₂} {v₁ v₂ a₁ a₂ b₁ b₂ : MVal} : v₁ = .pair a₁ b₁ → v₂ = .pair a₂ b₂ →
      Own A i W os₁ os₂ a₁ a₂ → Own B i W [] [] b₁ b₂ → Own (A ⨂ B) i W os₁ os₂ v₁ v₂
  | pairR {A B i W os₁ os₂} {v₁ v₂ a₁ a₂ b₁ b₂ : MVal} : v₁ = .pair a₁ b₁ → v₂ = .pair a₂ b₂ →
      Own A i W [] [] a₁ a₂ → Own B i W os₁ os₂ b₁ b₂ → Own (A ⨂ B) i W os₁ os₂ v₁ v₂
  | in1 {A B i W os₁ os₂} {v₁ v₂ a₁ a₂ : MVal} : v₁ = .in1 a₁ → v₂ = .in1 a₂ →
      Own A i W os₁ os₂ a₁ a₂ → Own (A ⨁ B) i W os₁ os₂ v₁ v₂
  | in2 {A B i W os₁ os₂} {v₁ v₂ b₁ b₂ : MVal} : v₁ = .in2 b₁ → v₂ = .in2 b₂ →
      Own B i W os₁ os₂ b₁ b₂ → Own (A ⨁ B) i W os₁ os₂ v₁ v₂
  | lam {A B i W} {v₁ v₂ : MVal} {t₁ t₂ : Term} : v₁ = .lam t₁ → v₂ = .lam t₂ →
      (⊢[W.Δ₁, W.ε₁.now.type] Term.lam t₁ ⦂ A ⟶ B) → (⊢[W.Δ₂, W.ε₂.now.type] Term.lam t₂ ⦂ A ⟶ B) →
      (∀ j, j ≤ i → ∀ W', W.le W' → W'.Wf j → ∀ u₁ u₂, VRel j A W' u₁ u₂ →
        TRelO j B W' (t₁.sub u₁.val) (t₂.sub u₂.val)) →
      (∀ j, j < i → ∀ τ W', Tick j W τ W' → Own (A ⟶ B) j W' [] [] v₁ v₂) →
      Own (A ⟶ B) i W [] [] v₁ v₂
  | delay {A i W} {v₁ v₂ : MVal} {t₁ t₂ : Term} : v₁ = .delay t₁ → v₂ = .delay t₂ →
      (⊢[W.Δ₁, W.ε₁.now.type] t₁ ⦂ A) → (⊢[W.Δ₂, W.ε₂.now.type] t₂ ⦂ A) →
      (∀ j, j < i → ∀ τ W', Tick j W τ W' → TRelO j A W' t₁ t₂) →
      (∀ j, j < i → ∀ τ W', Tick j W τ W' → Own (Ⓐ A) j W' [] [] v₁ v₂) →
      Own (Ⓐ A) i W [] [] v₁ v₂
  | cons {F i W os₁ os₂} {v₁ v₂ a₁ a₂ : MVal} : (μ F).Closed → v₁ = .cons F a₁ → v₂ = .cons F a₂ →
      Own (F.sub (μ F)) i W os₁ os₂ a₁ a₂ → Own (μ F) i W os₁ os₂ v₁ v₂
  | sig {A i W os₁ os₂} {v₁ v₂ : MVal} {ι : Island} {s₁ s₂ : Sig} : ι ∈ W.isl → ι.B = A →
      v₁ = .loc ι.h₁ → v₂ = .loc ι.h₂ →
      W.ε₁.now.lookup ι.h₁ = some s₁ → W.ε₂.now.lookup ι.h₂ = some s₂ → s₁.type = A → s₂.type = A →
      Own A i W os₁ os₂ s₁.head s₂.head → Own (.sig A) i W os₁ os₂ v₁ v₂

/-- **The owned relation on terms**: both evaluate to owned values, owning signals the
evaluations allocated (`Owned`). -/
inductive TRelO : Nat → Typ → World → Term → Term → Prop
  | intro {i A W s t} (v₁ v₂ : MVal) (W' : World) (os₁ os₂ : List Loc) :
      (s, W.ε₁) ⇓ (v₁, W'.ε₁) → (t, W.ε₂) ⇓ (v₂, W'.ε₂) → World.Ext i W W' →
      Owned W W' os₁ os₂ → Own A i W' os₁ os₂ v₁ v₂ → TRelO i A W s t
end

/-- Related values are related as owned values, owning nothing. -/
lemma VRel.own {A i W} {v₁ v₂ : MVal} : VRel i A W v₁ v₂ → Own A i W [] [] v₁ v₂ := .vrel

/-! The clauses of the owned relation, by cases on the derivation. -/

lemma Own.delayE_def {i A W os₁ os₂} {v₁ v₂ : MVal} :
    Own (Ⓔ A) i W os₁ os₂ v₁ v₂ ↔
      ∃ o₁ o₂, os₁ = o₁.toList ∧ os₂ = o₂.toList ∧ OwnRel i A W o₁ o₂ v₁ v₂ := by
  constructor
  · intro h
    cases h with
    | vrel V => exact ⟨none, none, rfl, rfl, V.once⟩
    | delayE O => exact ⟨_, _, rfl, rfl, O⟩
  · rintro ⟨o₁, o₂, rfl, rfl, O⟩
    exact .delayE O

lemma Own.prod_def {i A B W os₁ os₂} {v₁ v₂ : MVal} :
    Own (A ⨂ B) i W os₁ os₂ v₁ v₂ ↔ ∃ a₁ a₂ b₁ b₂, v₁ = .pair a₁ b₁ ∧ v₂ = .pair a₂ b₂ ∧
      ((Own A i W os₁ os₂ a₁ a₂ ∧ Own B i W [] [] b₁ b₂) ∨
       (Own A i W [] [] a₁ a₂ ∧ Own B i W os₁ os₂ b₁ b₂)) := by
  constructor
  · intro h
    cases h with
    | vrel V =>
        obtain ⟨a₁, a₂, b₁, b₂, e₁, e₂, hA, hB⟩ := VRel.prod_def.mp V
        exact ⟨a₁, a₂, b₁, b₂, e₁, e₂, .inl ⟨.vrel hA, .vrel hB⟩⟩
    | pairL e₁ e₂ hA hB => exact ⟨_, _, _, _, e₁, e₂, .inl ⟨hA, hB⟩⟩
    | pairR e₁ e₂ hA hB => exact ⟨_, _, _, _, e₁, e₂, .inr ⟨hA, hB⟩⟩
  · rintro ⟨a₁, a₂, b₁, b₂, e₁, e₂, ⟨hA, hB⟩ | ⟨hA, hB⟩⟩
    · exact .pairL e₁ e₂ hA hB
    · exact .pairR e₁ e₂ hA hB

/-- A function owns nothing; its applications are related as owned terms. -/
lemma Own.arr_trelO {i A B W os₁ os₂} {v₁ v₂ : MVal} :
    Own (A ⟶ B) i W os₁ os₂ v₁ v₂ ↔ os₁ = [] ∧ os₂ = [] ∧ ∃ t₁ t₂,
      v₁ = .lam t₁ ∧ v₂ = .lam t₂ ∧
      (⊢[W.Δ₁, W.ε₁.now.type] Term.lam t₁ ⦂ A ⟶ B) ∧ (⊢[W.Δ₂, W.ε₂.now.type] Term.lam t₂ ⦂ A ⟶ B) ∧
      (∀ j, j ≤ i → ∀ W', W.le W' → W'.Wf j → ∀ u₁ u₂, VRel j A W' u₁ u₂ →
        TRelO j B W' (t₁.sub u₁.val) (t₂.sub u₂.val)) ∧
      (∀ j, j < i → ∀ τ W', Tick j W τ W' → Own (A ⟶ B) j W' [] [] v₁ v₂) := by
  constructor
  · intro h
    cases h with
    | vrel V =>
        obtain ⟨t₁, t₂, e₁, e₂, T₁, T₂, hres, htick⟩ := VRel.arr_def.mp V
        refine ⟨rfl, rfl, t₁, t₂, e₁, e₂, T₁, T₂, fun j hj W' hle hW u₁ u₂ U => ?_,
          fun j hj τ W' T => .vrel (htick j hj τ W' T)⟩
        obtain ⟨w₁, w₂, W'', R₁, R₂, X, Vw⟩ := (hres j hj W' hle hW u₁ u₂ U).elim
        exact ⟨w₁, w₂, W'', [], [], R₁, R₂, X, Owned.nil, .vrel Vw⟩
    | lam e₁ e₂ T₁ T₂ hres htick => exact ⟨rfl, rfl, _, _, e₁, e₂, T₁, T₂, hres, htick⟩
  · rintro ⟨rfl, rfl, t₁, t₂, e₁, e₂, T₁, T₂, hres, htick⟩
    exact .lam e₁ e₂ T₁ T₂ hres htick

/-- A delayed computation owns nothing; at every tick it runs to owned terms. -/
lemma Own.delayA_def {i A W os₁ os₂} {v₁ v₂ : MVal} :
    Own (Ⓐ A) i W os₁ os₂ v₁ v₂ ↔ os₁ = [] ∧ os₂ = [] ∧ ∃ t₁ t₂,
      v₁ = .delay t₁ ∧ v₂ = .delay t₂ ∧
      (⊢[W.Δ₁, W.ε₁.now.type] t₁ ⦂ A) ∧ (⊢[W.Δ₂, W.ε₂.now.type] t₂ ⦂ A) ∧
      (∀ j, j < i → ∀ τ W', Tick j W τ W' → TRelO j A W' t₁ t₂) ∧
      (∀ j, j < i → ∀ τ W', Tick j W τ W' → Own (Ⓐ A) j W' [] [] v₁ v₂) := by
  constructor
  · intro h
    cases h with
    | vrel V =>
        obtain ⟨t₁, t₂, e₁, e₂, T₁, T₂, hobl⟩ := VRel.delayA_def.mp V
        refine ⟨rfl, rfl, t₁, t₂, e₁, e₂, T₁, T₂, fun j hj τ W' T => ?_,
          fun j hj τ W' T => .vrel (hobl j hj τ W' T).2⟩
        obtain ⟨w₁, w₂, W'', R₁, R₂, X, Vw⟩ := (hobl j hj τ W' T).1.elim
        exact ⟨w₁, w₂, W'', [], [], R₁, R₂, X, Owned.nil, .vrel Vw⟩
    | delay e₁ e₂ T₁ T₂ hres htick => exact ⟨rfl, rfl, _, _, e₁, e₂, T₁, T₂, hres, htick⟩
  · rintro ⟨rfl, rfl, t₁, t₂, e₁, e₂, T₁, T₂, hres, htick⟩
    exact .delay e₁ e₂ T₁ T₂ hres htick

/-! At every other former the owned relation is `VRel`, owning nothing. -/

lemma Own.chan_def {i A W os₁ os₂} {v₁ v₂ : MVal} :
    Own (.chan A) i W os₁ os₂ v₁ v₂ ↔ os₁ = [] ∧ os₂ = [] ∧ VRel i (.chan A) W v₁ v₂ := by
  constructor
  · intro h; cases h with | vrel V => exact ⟨rfl, rfl, V⟩
  · rintro ⟨rfl, rfl, V⟩; exact .vrel V

/-- Related signals, owning nothing, or an island's holders whose heads own. -/
lemma Own.sig_def {i B W os₁ os₂} {v₁ v₂ : MVal} :
    Own (.sig B) i W os₁ os₂ v₁ v₂ ↔ (os₁ = [] ∧ os₂ = [] ∧ VRel i (.sig B) W v₁ v₂) ∨
      ∃ (ι : Island) (s₁ s₂ : Sig), ι ∈ W.isl ∧ ι.B = B ∧ v₁ = .loc ι.h₁ ∧ v₂ = .loc ι.h₂ ∧
        W.ε₁.now.lookup ι.h₁ = some s₁ ∧ W.ε₂.now.lookup ι.h₂ = some s₂ ∧
        s₁.type = B ∧ s₂.type = B ∧ Own B i W os₁ os₂ s₁.head s₂.head := by
  constructor
  · intro h
    cases h with
    | vrel V => exact .inl ⟨rfl, rfl, V⟩
    | sig hι hB e₁ e₂ lk₁ lk₂ t₁ t₂ O => exact .inr ⟨_, _, _, hι, hB, e₁, e₂, lk₁, lk₂, t₁, t₂, O⟩
  · rintro (⟨rfl, rfl, V⟩ | ⟨ι, s₁, s₂, hι, hB, e₁, e₂, lk₁, lk₂, t₁, t₂, O⟩)
    · exact .vrel V
    · exact .sig hι hB e₁ e₂ lk₁ lk₂ t₁ t₂ O

----------------
-- Metatheory --
----------------

/-! By structural recursion on the derivation (inferred: `induction` refuses a mutual inductive). -/

/-- Owned values stay related as the two machines allocate. -/
theorem Own.mono {A i W os₁ os₂} {v₁ v₂ : MVal} : ∀ {W'}, W.le W' → Own A i W os₁ os₂ v₁ v₂ →
    Own A i W' os₁ os₂ v₁ v₂ := by
  intro W' hle h
  match h with
  | .vrel V => exact .vrel (V.mono hle)
  | .delayE O => exact .delayE (O.mono hle)
  | .pairL e₁ e₂ hA hB => exact .pairL e₁ e₂ (hA.mono hle) (hB.mono hle)
  | .pairR e₁ e₂ hA hB => exact .pairR e₁ e₂ (hA.mono hle) (hB.mono hle)
  | .in1 e₁ e₂ hA => exact .in1 e₁ e₂ (hA.mono hle)
  | .in2 e₁ e₂ hB => exact .in2 e₁ e₂ (hB.mono hle)
  | .lam e₁ e₂ T₁ T₂ hres htick =>
      exact .lam e₁ e₂ (hasTypeL_mono hle T₁) (hasTypeR_mono hle T₂)
        (fun j hj W'' hle' hW u₁ u₂ U => hres j hj W'' (hle.trans hle') hW u₁ u₂ U)
        (fun j hj τ P T => htick j hj τ P (TickW.of_le hle T))
  | .delay e₁ e₂ T₁ T₂ hres htick =>
      exact .delay e₁ e₂ (hasTypeL_mono hle T₁) (hasTypeR_mono hle T₂)
        (fun j hj τ P T => hres j hj τ P (TickW.of_le hle T))
        (fun j hj τ P T => htick j hj τ P (TickW.of_le hle T))
  | .cons hcl e₁ e₂ hA => exact .cons hcl e₁ e₂ (hA.mono hle)
  | .sig hι hB e₁ e₂ lk₁ lk₂ t₁ t₂ O =>
      exact .sig (hle.isl _ hι) hB e₁ e₂ (AList.le.lookup hle.now₁ lk₁) (AList.le.lookup hle.now₂ lk₂)
        t₁ t₂ (O.mono hle)

/-- Owned values are related at every lower index. -/
theorem Own.down {A i W os₁ os₂} {v₁ v₂ : MVal} : ∀ {j}, j ≤ i → Own A i W os₁ os₂ v₁ v₂ →
    Own A j W os₁ os₂ v₁ v₂ := by
  intro j hj h
  match h with
  | .vrel V => exact .vrel (V.down hj)
  | .delayE O => exact .delayE (O.down hj)
  | .pairL e₁ e₂ hA hB => exact .pairL e₁ e₂ (hA.down hj) (hB.down hj)
  | .pairR e₁ e₂ hA hB => exact .pairR e₁ e₂ (hA.down hj) (hB.down hj)
  | .in1 e₁ e₂ hA => exact .in1 e₁ e₂ (hA.down hj)
  | .in2 e₁ e₂ hB => exact .in2 e₁ e₂ (hB.down hj)
  | .lam e₁ e₂ T₁ T₂ hres htick =>
      exact .lam e₁ e₂ T₁ T₂ (fun k hk => hres k (by omega)) (fun k hk => htick k (by omega))
  | .delay e₁ e₂ T₁ T₂ hres htick =>
      exact .delay e₁ e₂ T₁ T₂ (fun k hk => hres k (by omega)) (fun k hk => htick k (by omega))
  | .cons hcl e₁ e₂ hA => exact .cons hcl e₁ e₂ (hA.down hj)
  | .sig hι hB e₁ e₂ lk₁ lk₂ t₁ t₂ O => exact .sig hι hB e₁ e₂ lk₁ lk₂ t₁ t₂ (O.down hj)

mutual
/-- The owned relation is symmetric under exchanging the two machines. -/
theorem Own.symm {A i W os₁ os₂} {v₁ v₂ : MVal} : Own A i W os₁ os₂ v₁ v₂ →
    Own A i W.swap os₂ os₁ v₂ v₁ := by
  intro h
  match h with
  | .vrel V => exact .vrel V.symm
  | .delayE O => exact .delayE O.symm
  | .pairL e₁ e₂ hA hB => exact .pairL e₂ e₁ hA.symm hB.symm
  | .pairR e₁ e₂ hA hB => exact .pairR e₂ e₁ hA.symm hB.symm
  | .in1 e₁ e₂ hA => exact .in1 e₂ e₁ hA.symm
  | .in2 e₁ e₂ hB => exact .in2 e₂ e₁ hB.symm
  | .lam e₁ e₂ T₁ T₂ hres htick =>
      refine .lam e₂ e₁ (by simpa using T₂) (by simpa using T₁) ?_ ?_
      · intro j hj W' hle hW u₁ u₂ U
        have hle' : W.le W'.swap := by have := hle.swap; rwa [World.swap_swap] at this
        have := (hres j hj W'.swap hle' hW.swap u₂ u₁ U.symm).symm
        rwa [World.swap_swap] at this
      · intro j hj τ W' T
        have T' := T.swap
        rw [World.swap_swap] at T'
        have := (htick j hj τ.swap W'.swap T').symm
        rwa [World.swap_swap] at this
  | .delay e₁ e₂ T₁ T₂ hres htick =>
      refine .delay e₂ e₁ (by simpa using T₂) (by simpa using T₁) ?_ ?_
      · intro j hj τ W' T
        have T' := T.swap
        rw [World.swap_swap] at T'
        have := (hres j hj τ.swap W'.swap T').symm
        rwa [World.swap_swap] at this
      · intro j hj τ W' T
        have T' := T.swap
        rw [World.swap_swap] at T'
        have := (htick j hj τ.swap W'.swap T').symm
        rwa [World.swap_swap] at this
  | .cons hcl e₁ e₂ hA => exact .cons hcl e₂ e₁ hA.symm
  | .sig hι hB e₁ e₂ lk₁ lk₂ t₁ t₂ O =>
      exact .sig (World.swap_mem_isl hι) hB e₂ e₁ (by simpa using lk₂) (by simpa using lk₁) t₂ t₁ O.symm

theorem TRelO.symm {i A W s t} : TRelO i A W s t → TRelO i A W.swap t s := by
  intro h
  match h with
  | .intro v₁ v₂ W' os₁ os₂ R₁ R₂ X Ow O =>
      refine ⟨v₂, v₁, W'.swap, os₂, os₁, by simpa using R₂, by simpa using R₁, ?_, ?_, O.symm⟩
      · have := X.swap; simpa using this
      · have := Ow.swap; simpa using this
end

mutual
/-- **At an `Ⓔ`-free type the owned relation is the relation**, owning nothing. -/
theorem Own.toVRel {A i W os₁ os₂} {v₁ v₂ : MVal} : A.DelayEFree → Own A i W os₁ os₂ v₁ v₂ →
    os₁ = [] ∧ os₂ = [] ∧ VRel i A W v₁ v₂ := by
  intro hA h
  match h with
  | .vrel V => exact ⟨rfl, rfl, V⟩
  | .delayE _ => exact hA.elim
  | .pairL e₁ e₂ hA' hB' =>
      obtain ⟨rfl, rfl, VA⟩ := hA'.toVRel hA.1
      obtain ⟨-, -, VB⟩ := hB'.toVRel hA.2
      exact ⟨rfl, rfl, VRel.prod_def.mpr ⟨_, _, _, _, e₁, e₂, VA, VB⟩⟩
  | .pairR e₁ e₂ hA' hB' =>
      obtain ⟨-, -, VA⟩ := hA'.toVRel hA.1
      obtain ⟨rfl, rfl, VB⟩ := hB'.toVRel hA.2
      exact ⟨rfl, rfl, VRel.prod_def.mpr ⟨_, _, _, _, e₁, e₂, VA, VB⟩⟩
  | .in1 e₁ e₂ hA' =>
      obtain ⟨rfl, rfl, VA⟩ := hA'.toVRel hA.1
      exact ⟨rfl, rfl, VRel.sum_def.mpr (.inl ⟨_, _, e₁, e₂, VA⟩)⟩
  | .in2 e₁ e₂ hB' =>
      obtain ⟨rfl, rfl, VB⟩ := hB'.toVRel hA.2
      exact ⟨rfl, rfl, VRel.sum_def.mpr (.inr ⟨_, _, e₁, e₂, VB⟩)⟩
  | .lam e₁ e₂ T₁ T₂ hres htick =>
      exact ⟨rfl, rfl, VRel.arr_def.mpr ⟨_, _, e₁, e₂, T₁, T₂,
        fun j hj W' hle hW u₁ u₂ U => (hres j hj W' hle hW u₁ u₂ U).toTRel hA.2,
        fun j hj τ W' T => ((htick j hj τ W' T).toVRel hA).2.2⟩⟩
  | .delay e₁ e₂ T₁ T₂ hres htick =>
      exact ⟨rfl, rfl, VRel.delayA_def.mpr ⟨_, _, e₁, e₂, T₁, T₂, fun j hj τ W' T =>
        ⟨(hres j hj τ W' T).toTRel hA, ((htick j hj τ W' T).toVRel hA).2.2⟩⟩⟩
  | .cons hcl e₁ e₂ hA' =>
      obtain ⟨rfl, rfl, VA⟩ := hA'.toVRel hA.mu_sub
      subst e₁ e₂
      exact ⟨rfl, rfl, VRel.cons hcl VA⟩
  | .sig hι hB e₁ e₂ lk₁ lk₂ t₁ t₂ O =>
      obtain ⟨rfl, rfl, VA⟩ := Own.toVRel (by exact hA) O
      have L := World.Linked.of_island hι (mem_now_of_lookup lk₁) (mem_now_of_lookup lk₂)
      rw [hB] at L
      exact ⟨rfl, rfl, VRel.sig_def.mpr ⟨_, _, _, _, e₁, e₂, lk₁, lk₂, t₁, t₂, VA, L⟩⟩

/-- …and the owned relation on terms is the term relation. -/
theorem TRelO.toTRel {i A W s t} : A.DelayEFree → TRelO i A W s t → TRel i A W s t := by
  intro hA h
  match h with
  | .intro _ _ _ _ _ R₁ R₂ X _ O => exact TRel.intro R₁ R₂ X (O.toVRel hA).2.2
end

lemma Own.eq_vrel {A : Typ} : A.DelayEFree → ∀ {i W os₁ os₂} {v₁ v₂ : MVal},
    Own A i W os₁ os₂ v₁ v₂ ↔ os₁ = [] ∧ os₂ = [] ∧ VRel i A W v₁ v₂ := by
  intro hA i W os₁ os₂ v₁ v₂
  constructor
  · exact Own.toVRel hA
  · rintro ⟨rfl, rfl, V⟩; exact .vrel V

end Equality
