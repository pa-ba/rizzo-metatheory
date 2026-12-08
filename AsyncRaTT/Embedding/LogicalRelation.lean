import AsyncRaTT.Embedding.Worlds
import AsyncRaTT.Embedding.AuxTerms

/-!
The step-indexed Kripke logical relation between Async RaTT and Rizzo values
and terms; the step index bounds the ticks of the relevant clocks accounted for.
-/

namespace ToRizzo

--------------------------------
-- The measure                --
--------------------------------

/-- The type measure for the well-founded definition of the relation; `Ⓔ A`
and `Ⓐ A` have size 1 since they refer to `A` only at a smaller index. -/
def lrSize : AsyncRaTT.Typ → Nat
  | .unit | .nat => 1
  | .later _ | .always _ => 1
  | .box A => 1 + lrSize A
  | .sig A => 2 + lrSize A
  | .prod A B | .sum A B | .arr A B => 1 + lrSize A + lrSize B

private lemma lex3 {m' m a' a b' b : Nat}
    (h : m' < m ∨ (m' = m ∧ (a' < a ∨ (a' = a ∧ b' < b)))) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (m', a', b') (m, a, b) := by
  simpa [Prod.lex_def] using h

--------------------------------
-- The logical relation       --
--------------------------------

/-- The shape of an Async RaTT value of type `Ⓔ A`: a heap location or
`wait κ` for a channel `κ` of type `A`. -/
def EShape (Δ : AsyncRaTT.ChanCtx) (A : AsyncRaTT.Typ) (a : AsyncRaTT.Term) : Prop :=
  (∃ l, a = .loc l) ∨ (∃ κ, a = .wait κ ∧ Δ.lookup κ = some A)

/-- A closed Rizzo value clocked by `Θ`: after ticks irrelevant for `Θ` and one
more tick, `r` is ticked iff the tick is on `Θ`, and then `Obl` holds. -/
def Clocked (Δ : AsyncRaTT.ChanCtx) (Θ : Finset Chan) (Obl : World → AsyncRaTT.Event → Prop)
    (W : World) (r : MVal) : Prop :=
  r.val.Closed ∧
  ∀ es e Wk W', Ticks Δ (Valid r.val) W es Wk → Tick Δ (Valid r.val) Wk e W' →
    (∀ e' ∈ es, e'.chan ∉ Θ) →
    (r.ticked W'.ε.now e.chan = true ↔ e.chan ∈ Θ) ∧ (e.chan ∈ Θ → Obl W' e)

/-- The relation at `Ⓔ A`, parameterised by the obligation `Obl` at a relevant tick. -/
def LaterRel (Δ : AsyncRaTT.ChanCtx) (A : AsyncRaTT.Typ)
    (Obl : World → AsyncRaTT.Event → AsyncRaTT.Term → MVal → Prop)
    (W : World) (a : AsyncRaTT.Term) (r : MVal) : Prop :=
  EShape Δ A a ∧ Clocked Δ a.clockOf (fun W' e => Obl W' e a r) W r

/-- The obligation at a relevant tick: both sides advance to related results. -/
def AdvObl (R : World → AsyncRaTT.Term → MVal → Prop)
    (W' : World) (e : AsyncRaTT.Event) (a : AsyncRaTT.Term) (r : MVal) : Prop :=
  ∃ a' σ', ∃ r' : MVal, ∃ ε', AsyncRaTT.Eval (.adv a) W'.σ a' σ' ∧
    (r, W'.ε) [trEvent e]⇘ (r', ε') ∧ R ⟨σ', ε'⟩ a' r'

mutual

def VRel (Δ : AsyncRaTT.ChanCtx) : Nat → AsyncRaTT.Typ → World → AsyncRaTT.Term → MVal → Prop
  | _, .unit, _, a, r => a = .unit ∧ r.val = .unit
  | _, .nat, _, a, r => ∃ n, a = numA n ∧ r.val = Term.numeral n
  | m, .prod A B, W, a, r =>
      ∃ a₁ a₂ r₁ r₂, a = .pair a₁ a₂ ∧ r.val = .pair r₁.val r₂.val ∧
        VRel Δ m A W a₁ r₁ ∧ VRel Δ m B W a₂ r₂
  | m, .sum A B, W, a, r =>
      (∃ a' r', a = .in1 a' ∧ r.val = .in1 r'.val ∧ VRel Δ m A W a' r') ∨
      (∃ a' r', a = .in2 a' ∧ r.val = .in2 r'.val ∧ VRel Δ m B W a' r')
  | m, .arr A B, W, a, r =>
      ∃ t s, a = .lam t ∧ t.ClosedAt 1 ∧ r.val = .lam s ∧ s.ClosedAt 1 ∧
        ∀ m' W', m' ≤ m → W.le W' → ∀ a' r', VRel Δ m' A W' a' r' →
          TRel Δ m' B W' (t.subst [a'] 0) (s.sub r'.val)
  -- a thunk, which may be forced in any world
  | m, .box A, _, a, r =>
      ∃ t s, a = .box t ∧ t.Closed ∧ r.val = .lam s ∧ s.ClosedAt 1 ∧
        ∀ m' W', m' ≤ m → TRel Δ m' A W' t (s.sub .unit)
  | 0, .always _, _, a, r =>
      ∃ t s, a = .dfix t ∧ t.ClosedAt 1 ∧ r.val = .delay s ∧ s.Closed
  | m + 1, .always A, _, a, r =>
      ∃ t s, a = .dfix t ∧ t.ClosedAt 1 ∧ r.val = .delay s ∧ s.Closed ∧
        ∀ m' W', m' ≤ m → TRel Δ m' A W' (t.subst [.dfix t] 0) s
  | 0, .later A, W, a, r => LaterRel Δ A (fun _ _ _ _ => True) W a r
  | m + 1, .later A, W, a, r =>
      LaterRel Δ A (AdvObl (fun W' a' r' => VRel Δ m A W' a' r')) W a r
  -- the tail is `tail L`, as produced by the translation of `out`
  | m, .sig A, W, a, r =>
      ∃ A' v b L s, a = .into A' (.pair v b) ∧ r.val = .loc L ∧
        W.ε.now.lookup L = some s ∧ s.type = trTyp A ∧
        VRel Δ m A W v s.head ∧ VRel Δ m (.later (.sig A)) W b (MVal.tail L)
  termination_by m A _ _ _ => (m, lrSize A, 0)
  decreasing_by
    all_goals (apply lex3; simp only [lrSize, true_and, lt_self_iff_false, false_or]; try omega)

def TRel (Δ : AsyncRaTT.ChanCtx) (m : Nat) (A : AsyncRaTT.Typ) (W : World)
    (a : AsyncRaTT.Term) (s : Term) : Prop :=
  ∃ a' σ' r ε', AsyncRaTT.Eval a W.σ a' σ' ∧ (s, W.ε) ⇓ (r, ε') ∧ VRel Δ m A ⟨σ', ε'⟩ a' r
  termination_by (m, lrSize A, 1)
  decreasing_by
    all_goals (apply lex3; simp only [true_and, lt_self_iff_false, false_or]; try omega)

end

lemma TRel_def {Δ m A W a s} : TRel Δ m A W a s ↔
    ∃ a' σ', ∃ r : MVal, ∃ ε', AsyncRaTT.Eval a W.σ a' σ' ∧ (s, W.ε) ⇓ (r, ε') ∧
      VRel Δ m A ⟨σ', ε'⟩ a' r := by
  rw [TRel]

--------------------------------------------
-- Ticks, `adv∀`, and clock expressions   --
--------------------------------------------

/-- Evaluating `u` in any extension of the store of `W` gives a value related
to `r`: relates a Rizzo variable bound once (for a tick or `adv∀`) to the
Async RaTT term it replaces. -/
def EvalRel (Δ : AsyncRaTT.ChanCtx) (u : AsyncRaTT.Term) (A : AsyncRaTT.Typ) (m : Nat)
    (W : World) (r : MVal) : Prop :=
  ∀ σ', W.σ.le σ' → ∃ a σ'', AsyncRaTT.Eval u σ' a σ'' ∧ VRel Δ m A ⟨σ'', W.ε⟩ a r

/-- The relation for the Rizzo variable holding the value of a tick on `θ`. -/
def TickRel (Δ : AsyncRaTT.ChanCtx) :
    AsyncRaTT.ClockExp → AsyncRaTT.Typ → Nat → World → MVal → Prop
  | .cl v, A, m, W, r => EvalRel Δ (.adv v) A m W r
  | .union (.cl v₁) (.cl v₂), A, m, W, r => EvalRel Δ (.select v₁ v₂) A m W r
  -- no `adv`/`select` consumes a tick on more than two components
  | _, _, _, _, r => r.val.Closed

/-- The relation for the Rizzo variable holding the value of `adv∀ a`. -/
def AdvARel (Δ : AsyncRaTT.ChanCtx) (A : AsyncRaTT.Typ) (m : Nat) (W : World)
    (a : AsyncRaTT.Term) (r : MVal) : Prop :=
  EvalRel Δ (.advA a) A m W r

/-- The relation between a closed clock expression and its Rizzo value; for a
union, the advanced value is related only through `TickRel`. -/
def ClockRel (Δ : AsyncRaTT.ChanCtx) :
    AsyncRaTT.ClockExp → AsyncRaTT.Typ → Nat → World → MVal → Prop
  | .cl v, A, m, W, c => VRel Δ m (.later A) W v c
  | .union θ₁ θ₂, A, m, W, c =>
      Clocked Δ (AsyncRaTT.ClockExp.union θ₁ θ₂).clockOf (fun W' e => ∀ m', m = m' + 1 →
        ∃ r ε', (c, W'.ε) [trEvent e]⇘ (r, ε') ∧ TickRel Δ (.union θ₁ θ₂) A m' ⟨W'.σ, ε'⟩ r)
        W c

--------------------------------
-- The context relation       --
--------------------------------

/-- The relation between substitutions for `Γ` and for its translation,
mirroring `Inv`: `e.τ` holds the last tick's value, `e.α z` that of `adv∀ z`. -/
structure CRel (Δ : AsyncRaTT.ChanCtx) (Γ : AsyncRaTT.Ctx) (e : TrEnv) (S : Nat → Prop)
    (m : Nat) (W : World) (γA : List AsyncRaTT.Term) (γR : List Term) : Prop where
  closedA : ∀ a ∈ γA, a.Closed
  valueA : ∀ a ∈ γA, a.IsValue
  closedR : ∀ r ∈ γR, r.Closed
  var : ∀ {x A acc}, Γ.lookup x = some (A, acc) → (acc = .now ∨ A.Stable) →
    ∃ a, ∃ r : MVal, γA[x]? = some a ∧ γR[e.ρ x]? = some r.val ∧ VRel Δ m A W a r
  tick : ∀ {Γ₀ θ k A}, Γ.LastTick Γ₀ θ k → AsyncRaTT.ClockTy Δ Γ₀ θ A →
    ∃ r : MVal, γR[e.τ]? = some r.val ∧ TickRel Δ (θ.subst (γA.drop k) 0) A m W r
  advA : ∀ {z A}, S z → Γ.lookup z = some (.always A, .tick) →
    ∃ a, ∃ r : MVal, γA[z]? = some a ∧ γR[e.α z]? = some r.val ∧ AdvARel Δ A m W a r

end ToRizzo
