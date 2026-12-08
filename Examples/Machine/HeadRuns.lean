import Examples.WellTyped.Programs
import Rizzo.Equality.Refutation
import Rizzo.Util.Machine

/-!
Shared setup for the refutations by different heads: two input channels
of type `𝟭`, one event on each, and a Boolean signal that flips when an
event fires. The laws are refuted at concrete types and at `Δ_heads`,
which suffices since laws are stated for every type and channel context.
-/

open Term Typ RizzoNotation

-----------------------------------
-- Channels, events and signals  --
-----------------------------------

/-- The two input channels, both of type `𝟭`. -/
def Δ_heads : ChanCtx :=
  ((∅ : ChanCtx).concat κ₁ 𝟭 (by fresh_loc)).concat κ₂ 𝟭 (by fresh_loc)

/-- `κ₁`, `κ₂` (newest first). -/
abbrev τ_heads : Events := [tick κ₂, tick κ₁]

/-- `type_check` with the two input channels known to have type `𝟭`. -/
syntax "heads_tc" (" [" Lean.Parser.Tactic.simpLemma,* "]")? (" using " "[" term,* "]")? : tactic

macro_rules
  | `(tactic| heads_tc $[[$args,*]]? $[using [$lems,*]]?) =>
    `(tactic| (have hκ₁ : 𝟭 ∈ Δ_heads.lookup κ₁ := rfl
               have hκ₂ : 𝟭 ∈ Δ_heads.lookup κ₂ := rfl
               type_check $[[$args,*]]? $[using [$lems,*]]?))

/-- One event on `κ₁`. -/
abbrev τ_one : Events := [tick κ₁]

/-- Two events on `κ₁`. -/
abbrev τ_two : Events := [tick κ₁, tick κ₁]

/-- Three events on `κ₁`. -/
abbrev τ_three : Events := [tick κ₁, tick κ₁, tick κ₁]

/-- `κ₁`, `κ₂`, `κ₁` (newest first). -/
abbrev τ_121 : Events := [tick κ₁, tick κ₂, tick κ₁]

/-- `false` until `e` fires, `true` from then on. -/
def Term.flipSig (e : Term) : Term :=
  [rz| false ::{BoolT} ((λ _ . true ::{BoolT} never) ▹ ~e)]

lemma HasType.flipSig {Γ Δ e} {A : Typ} : A.Closed → Γ ⊢[Δ] e ⦂ Ⓔ A →
    Γ ⊢[Δ] Term.flipSig e ⦂ BoolT.sig := by
  intro hA he
  type_check [Term.flipSig] using [HasType.fmapE]
