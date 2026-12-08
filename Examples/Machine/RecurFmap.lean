import Examples.Machine.Common

/-!
A run of `recur` over a nested data type `μ β . μ γ . 𝟭 ⨁ (β ⨂ List γ)`,
at a result type of signals, that allocates no signal: the inner
`recur`s of `fmap` meet the result type only inside closed types, where
`fmap` is the identity.
-/

open Term Typ RizzoNotation

namespace RecurFmap

/-- The body of the middle μ-type, `𝟭 ⨁ (β ⨂ List γ)`. -/
abbrev G : Typ := 𝟭 ⨁ (α₁ ⨂ ListTy α₁)

/-- The middle μ-type. -/
abbrev F : Typ := μ G

/-- `T = μ β . μ γ . 𝟭 ⨁ (β ⨂ List γ)`. -/
abbrev T : Typ := μ F

/-- The middle μ-type at `β := T`, and the list type in it. -/
abbrev GT : Typ := G.subAt 1 T
abbrev P : Typ := μ GT
abbrev LP : Typ := (𝟭 ⨁ (α₁ ⨂ α₀)).subAt 1 P

/-- The empty `T`. -/
termdef tE : Term := cons {F} (cons {GT} (in1 unit))
termdef nil : Term := cons {LP} (in1 unit)
termdef p₂ : Term := cons {GT} (in2 (~tE, ~nil))
termdef l₁ : Term := cons {LP} (in2 (~p₂, ~nil))

/-- A value of `T` whose list holds a non-empty element. -/
termdef t₀ : Term := cons {F} (cons {GT} (in2 (~tE, ~l₁)))

/-- `let xs = () :: wait κ in recur F (Sig 𝟭) xs t₀`. -/
termdef prog : Term :=
  let xs = unit ::{𝟭} wait (chan 0) in
  recur {F} {𝟭.sig} (p . xs) ~t₀

/-- The result, the number of signals in the heap, and how many have a
stored tail `⧁`. -/
def summary (p : MVal × Env) : Term × Nat × Nat :=
  (p.1.val, p.2.store.now.keys.length,
    p.2.store.now.entries.countP fun e => e.2.tail.val matches .appE _ _)

/-- The `recur` allocates no signal: the result is `xs`, the only signal. -/
theorem recurFmap_run : ∃ (v : MVal) (ε' : Env),
    (prog, ∅ ⧸ (∅ : ChanCtx)) ⇓ (v, ε') ∧ summary (v, ε') = (.loc 1, 1, 0) :=
  Reflect.evalF_map_sound (fuel := 100000) (by decide +kernel)

end RecurFmap
