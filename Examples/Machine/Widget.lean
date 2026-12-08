import Examples.Machine.Common
import Examples.WellTyped.GUI

/-!
A machine run of `recur` over a widget, whose type is not flat: the
recursion goes through `Sig` and an inner μ-type mentioning the widget
variable. `fmap` at `Sig (List α)` allocates fresh signals for the mapped
lists, which is why a fold over widgets has dup `1`.
-/

open Term Typ RizzoNotation

/-- a stack with no children -/
termdef Term.emptyStack : Term := stack vertical (const {ListTy WidgetTy} (nilL WidgetTy))

/-- a stack with two empty stacks as children -/
termdef Term.twoStack : Term :=
  stack horizontal
    (const {ListTy WidgetTy}
      (consL {WidgetTy} emptyStack (consL {WidgetTy} emptyStack (nilL WidgetTy))))

/-- the program: the number of widgets in `twoStack` -/
termdef Term.countProg : Term := countW twoStack

lemma HasType.countProg {Δ} : ⊢[Δ] countProg ⦂ NatTy := by
  type_check [Term.countProg, Term.twoStack, Term.emptyStack] using
    [HasType.countW, HasType.stack, HasType.const, HasType.consL, HasType.nilL,
     HasType.horizontal, HasType.vertical]

--------------------------
-- The run              --
--------------------------

/-- An empty stack whose signal of children is at `l`. -/
def Term.emptyStackAt (l : Loc) : Term := cons WidgetF (in1 (pair vertical (loc l)))

/-- A list of `A`s, as the machine builds it. -/
def Term.listOf (A : Typ) : List Term → Term
  | [] => nilL A
  | t :: ts => cons (𝟭 ⨁ (A ⨂ α₀)) (in2 (pair t (listOf A ts)))

/-- The result is `3`; the heap holds signals `1`–`6`, those of `recur`
(`4`–`6`) with a stored tail; `3` is untouched, `6` pairs the children
with their counts. -/
def countCheck (p : MVal × Env) : Bool :=
  let η := p.2.store.now
  p.1.val == n3.val &&
  η.keys.length == 6 && (List.range' 1 6).all (fun l => (η.lookup l).isSome) &&
  (List.range' 1 6).all (fun l => (η.lookup l).any (·.tail.val matches .appE _ _) == (4 ≤ l)) &&
  (η.lookup 3).map (·.head.val) ==
    some (Term.listOf WidgetTy [Term.emptyStackAt 1, Term.emptyStackAt 2]) &&
  (η.lookup 6).map (·.head.val) ==
    some (Term.listOf (WidgetTy ⨂ NatTy)
      [pair (Term.emptyStackAt 1) n1.val, pair (Term.emptyStackAt 2) n1.val])

/-- The run of `countW` on `twoStack`, and what it shows. -/
theorem countProg_run : ∃ (v : MVal) (ε' : Env),
    (Term.countProg, ∅ ⧸ (∅ : ChanCtx)) ⇓ (v, ε') ∧ countCheck (v, ε') = true :=
  Reflect.evalF_map_sound (fuel := 100000) (by decide +kernel)
