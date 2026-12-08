import Rizzo.Util.Atoms
import Rizzo.Equality.Instantiate

/-!
Casting an instance of a rule to the evaluated sides of a goal. Checking that the
substitution operations in an instance agree with their results by unfolding is slow
(structural recursion via `brecOn`); the kernel evaluates the same operations defined
by the recursor (`instRec`, …) several times faster. The casts use function
extensionality, so a proof with a cast depends on `Quot.sound`.
-/

namespace EqCalc

------------------------------------------
-- The operations, by the recursor      --
------------------------------------------

/-- `Term.shift`, by the recursor. -/
noncomputable def shiftRec (c : Nat) (t : Term) : Term :=
  @Term.rec (fun _ => Nat → Term)
    (fun _ => .unit)
    (fun _ _ r₁ r₂ c => .pair (r₁ c) (r₂ c))
    (fun _ r c => .in1 (r c))
    (fun _ r c => .in2 (r c))
    (fun _ r c => .lam (r (c + 1)))
    (fun _ _ r₁ r₂ c => .app (r₁ c) (r₂ c))
    (fun _ _ _ r r₁ r₂ c => .case (r c) (r₁ (c + 1)) (r₂ (c + 1)))
    (fun _ r c => .pr1 (r c))
    (fun _ r c => .pr2 (r c))
    (fun x c => if x < c then .var x else .var (x + 1))
    (fun _ r c => .delay (r c))
    (fun _ => .never)
    (fun _ r c => .wait (r c))
    (fun A _ => .newchan A)
    (fun κ _ => .chan κ)
    (fun _ _ r₁ r₂ c => .select (r₁ c) (r₂ c))
    (fun _ _ r₁ r₂ c => .appE (r₁ c) (r₂ c))
    (fun _ _ r₁ r₂ c => .appA (r₁ c) (r₂ c))
    (fun _ r c => .head (r c))
    (fun _ r c => .tail (r c))
    (fun A _ _ r₁ r₂ c => .sig A (r₁ c) (r₂ c))
    (fun A _ r c => .cons A (r c))
    (fun F B _ _ r₁ r₂ c => .recur F B (r₁ (c + 1)) (r₂ c))
    (fun l _ => .loc l)
    (fun _ r c => .watch (r c))
    (fun _ r c => .fix (r (c + 1)))
    t c

/-- `Term.inst`, by the recursor. -/
noncomputable def instRec (t : Term) (k : Nat) (u : Term) : Term :=
  @Term.rec (fun _ => Nat → Term → Term)
    (fun _ _ => .unit)
    (fun _ _ r₁ r₂ k u => .pair (r₁ k u) (r₂ k u))
    (fun _ r k u => .in1 (r k u))
    (fun _ r k u => .in2 (r k u))
    (fun _ r k u => .lam (r (k + 1) (shiftRec 0 u)))
    (fun _ _ r₁ r₂ k u => .app (r₁ k u) (r₂ k u))
    (fun _ _ _ r r₁ r₂ k u => .case (r k u) (r₁ (k + 1) (shiftRec 0 u)) (r₂ (k + 1) (shiftRec 0 u)))
    (fun _ r k u => .pr1 (r k u))
    (fun _ r k u => .pr2 (r k u))
    (fun x k u => if x < k then .var x else if x = k then u else .var (x - 1))
    (fun _ r k u => .delay (r k u))
    (fun _ _ => .never)
    (fun _ r k u => .wait (r k u))
    (fun A _ _ => .newchan A)
    (fun κ _ _ => .chan κ)
    (fun _ _ r₁ r₂ k u => .select (r₁ k u) (r₂ k u))
    (fun _ _ r₁ r₂ k u => .appE (r₁ k u) (r₂ k u))
    (fun _ _ r₁ r₂ k u => .appA (r₁ k u) (r₂ k u))
    (fun _ r k u => .head (r k u))
    (fun _ r k u => .tail (r k u))
    (fun A _ _ r₁ r₂ k u => .sig A (r₁ k u) (r₂ k u))
    (fun A _ r k u => .cons A (r k u))
    (fun F B _ _ r₁ r₂ k u => .recur F B (r₁ (k + 1) (shiftRec 0 u)) (r₂ k u))
    (fun l _ _ => .loc l)
    (fun _ r k u => .watch (r k u))
    (fun _ r k u => .fix (r (k + 1) (shiftRec 0 u)))
    t k u

/-- `Term.shiftN`, by the recursor. -/
noncomputable def shiftNRec (n : Nat) (t : Term) : Term :=
  @Nat.rec (fun _ => Term) t (fun _ r => shiftRec 0 r) n

/-- `Term.substs`, by the recursor. -/
noncomputable def substsRec (σ : List Term) (t : Term) : Term :=
  @List.rec Term (fun _ => Term → Term) (fun t => t)
    (fun u σ r t => r (instRec t 0 (shiftNRec σ.length u))) σ t

/-- `shiftRec` is `Term.shift`. -/
theorem shiftRec_eq : @shiftRec = @Term.shift := by
  funext c t
  induction t generalizing c <;> simp_all [shiftRec, Term.shift]

/-- `instRec` is `Term.inst`. -/
theorem instRec_eq : @instRec = @Term.inst := by
  funext t k u
  induction t generalizing k u <;> simp_all [instRec, Term.inst, shiftRec_eq]

/-- `shiftNRec` is `Term.shiftN`. -/
theorem shiftNRec_eq : @shiftNRec = @Term.shiftN := by
  funext n t
  induction n <;> simp_all [shiftNRec, Term.shiftN, shiftRec_eq]

/-- `substsRec` is `Term.substs`. -/
theorem substsRec_eq : @substsRec = @Term.substs := by
  funext σ t
  induction σ generalizing t <;> simp_all [substsRec, Term.substs, instRec_eq, shiftNRec_eq]

------------------------------------------
-- The casts                            --
------------------------------------------

/-- A term with the substitution operations as parameters. -/
abbrev WithOps :=
  (Term → Nat → Term → Term) → (Nat → Term → Term) → (Nat → Term → Term) →
    (List Term → Term → Term) → Term

/-- A judgement between `F` and `G` holds between their evaluations with the operations
by the recursor. -/
theorem eqJ_cast {Δ} {m : Equality.Mode} {Γ A s t} (F G : WithOps) :
    F instRec shiftRec shiftNRec substsRec = s → G instRec shiftRec shiftNRec substsRec = t →
    Equality.EqJ Δ m Γ (F Term.inst Term.shift Term.shiftN Term.substs)
      (G Term.inst Term.shift Term.shiftN Term.substs) A → Equality.EqJ Δ m Γ s t A := by
  intro hs ht h
  rw [instRec_eq, shiftRec_eq, shiftNRec_eq, substsRec_eq] at hs ht
  exact hs ▸ ht ▸ h

/-- A property of `F` holds if it holds of its evaluation by the recursor. -/
theorem pred_cast {P : Term → Prop} {s} (F : WithOps) : F instRec shiftRec shiftNRec substsRec = s →
    P s → P (F Term.inst Term.shift Term.shiftN Term.substs) := by
  intro hs h
  rw [instRec_eq, shiftRec_eq, shiftNRec_eq, substsRec_eq] at hs
  exact hs ▸ h

open Lean Meta

/-- The mode of a judgement: owned equation or equation. -/
def modeE (stored : Bool) : Expr :=
  mkConst (if stored then ``Equality.Mode.own else ``Equality.Mode.eq)

/-- Does a term hold a substitution operation (stuck on a Lean variable, if evaluated)? -/
def hasSubstOps (e : Expr) : Bool :=
  (e.find? fun x => match x with
    | .const c _ => substOps.contains c
    | _ => false).isSome

/-- `e` with the substitution operations abstracted. -/
def abstractOps (e : Expr) : MetaM Expr := do
  let decls ← substOps.mapM fun c => return (c.componentsRev.head!, fun _ => inferType (mkConst c))
  withLocalDeclsD decls fun fs => do
    let body := e.replace fun x =>
      match x with
      | .const c _ => (substOps.idxOf? c).map (fs[·]!)
      | _ => none
    mkLambdaFVars fs body

/-- `Eq.refl t` for a term `t`. -/
def termRefl (t : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``_root_.Term) t

/-- `h : EqJ Δ m Γ l r A` cast to `EqJ Δ m Γ s t A`, if `l`, `r` evaluate to `s`,
`t`, which must hold no stuck substitution (the recursor would leave another form). -/
def castSides? (stored : Bool) (Δ Γ A l r s t h : Expr) : MetaM (Option Expr) := do
  -- with no substitutions to evaluate, the cast spares the kernel nothing
  unless hasSubstOps l || hasSubstOps r do return none
  if hasSubstOps s || hasSubstOps t then return none
  unless (← evaluatesTo l s) && (← evaluatesTo r t) do return none
  return some <| mkAppN (mkConst ``eqJ_cast)
    #[Δ, modeE stored, Γ, A, s, t, ← abstractOps l, ← abstractOps r, termRefl s, termRefl t, h]
where
  evaluatesTo (e x : Expr) : MetaM Bool := do
    let e ← evalT e
    return e == x || (!hasSubstOps e && (← isDefEq e x))

/-- `h : P s` cast to `P l`, where `l` evaluates to `s` (no stuck substitution in `s`);
otherwise `h` itself. -/
def castArg (P l s h : Expr) : MetaM Expr := do
  unless hasSubstOps l && !hasSubstOps s do return h
  return mkAppN (mkConst ``pred_cast) #[P, s, ← abstractOps l, termRefl s, h]

end EqCalc
