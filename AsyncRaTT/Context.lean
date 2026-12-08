import AsyncRaTT.Terms
import Mathlib.Data.List.AList

/-!
Input channel contexts and typing contexts (with ticks and locks).
-/

namespace AsyncRaTT

------------------------------
-- Input channel contexts Δ --
------------------------------

/-- Input channel contexts: `κ : A ∈ Δ` iff `Δ.lookup κ = some A`. -/
abbrev ChanCtx : Type := AList (fun _ : Chan => Typ)

/-- All input channels carry values of a value type. The paper assumes this
of every channel context; here it is a hypothesis where needed. -/
abbrev ChanCtx.ValueTypes (Δ : ChanCtx) : Prop :=
  ∀ κ A, Δ.lookup κ = some A → A.IsValueType

-----------------------
-- Typing contexts Γ --
-----------------------

/-
Typing contexts are snoc lists. A lock `🔒` stands for the paper's
stabilisation: `Γ, 🔒, Γ'` behaves like `Γ^□, Γ'`, without changing de Bruijn
indices. Ticks do not count towards de Bruijn indices. There is no
well-formedness judgement: `delay` checks the clock of the tick it introduces.
-/

inductive Ctx : Type where
  | nil : Ctx
  /-- `Γ.var A` is `Γ, x : A` -/
  | var : Ctx → Typ → Ctx
  /-- `Γ.tick θ` is `Γ, ✓θ` -/
  | tick : Ctx → ClockExp → Ctx
  /-- `Γ.lock` is `Γ, 🔒` -/
  | lock : Ctx → Ctx

/-- How a variable is accessed from the end of a context: `now` if no tick
or lock lies in between, else whichever of the two is last. -/
inductive Access : Type where
  | now : Access
  | tick : Access
  | lock : Access

/-- Look up the type of a variable and how it is accessed. -/
@[simp] def Ctx.lookup : Ctx → Nat → Option (Typ × Access)
  | nil, _ => none
  | var _ A, 0 => some (A, .now)
  | var Γ _, n + 1 => Γ.lookup n
  | tick Γ _, n => (Γ.lookup n).map fun p => (p.1, .tick)
  | lock Γ, n => (Γ.lookup n).map fun p => (p.1, .lock)

/-- `Γ.LastTick Γ₀ θ k` states that `Γ = Γ₀, ✓θ, Γ'`, where `Γ'` consists
of `k` variables (and thus neither ticks nor locks). -/
inductive Ctx.LastTick : Ctx → Ctx → ClockExp → Nat → Prop where
  | tick : Ctx.LastTick (Γ.tick θ) Γ θ 0
  | var : Ctx.LastTick Γ Γ₀ θ k → Ctx.LastTick (Γ.var A) Γ₀ θ (k + 1)

/-- The number of variables in a context; ticks and locks do not count. -/
def Ctx.length : Ctx → Nat
  | nil => 0
  | var Γ _ => Γ.length + 1
  | tick Γ _ | lock Γ => Γ.length

lemma Ctx.lookup_lt {Γ : Ctx} {x p} : Γ.lookup x = some p → x < Γ.length := by
  induction Γ generalizing x p with
  | nil => simp
  | var Γ A ih =>
    cases x with
    | zero => intro _; simp [Ctx.length]
    | succ x => intro L; have := ih L; simp [Ctx.length]; omega
  | tick Γ θ ih | lock Γ ih =>
    intro L
    simp only [Ctx.lookup, Option.map_eq_some_iff] at L
    obtain ⟨p', L, -⟩ := L
    exact ih L

lemma Ctx.LastTick.length {Γ Γ₀ : Ctx} {θ k} : Γ.LastTick Γ₀ θ k → Γ.length = Γ₀.length + k := by
  intro L
  induction L with
  | tick => simp [Ctx.length]
  | var _ ih => simp [Ctx.length, ih]; omega

end AsyncRaTT
