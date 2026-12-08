import Rizzo.Semantics

/-!
Data types as μ-type encodings, for writing example programs: natural
numbers with their numerals and recursor, lists, booleans and option
types.
-/

open Term Typ

variable {Γ : Ctx} {Δ : ChanCtx} {H : HeapTy} {B : Typ}

/-- `Nat = μα. 1 + α`. -/
abbrev NatTy : Typ := μ (𝟭 ⨁ α₀)

/-- `List A = μα. 1 + (A × α)`. -/
abbrev ListTy (A : Typ) : Typ := μ (𝟭 ⨁ (A ⨂ α₀))

/-- `0 : Nat`. -/
abbrev Term.zero : Term := cons (𝟭 ⨁ α₀) (in1 unit)

/-- `succ n : Nat`. -/
abbrev Term.succ (n : Term) : Term := cons (𝟭 ⨁ α₀) (in2 n)

lemma NatTy.closed : NatTy.Closed := .mu (.sum .unit (.var (by omega)))

/-- The recursor for natural numbers, `recNatFn B : B → (Nat → B → B) → Nat → B`:
`recNatFn B z s 0 = z` and `recNatFn B z s (succ n) = s n (recNatFn B z s n)`. -/
def Term.recNatFn (B : Typ) : Term :=
  lam (lam (lam (recur (𝟭 ⨁ α₀) B
    (case (var 0) (var 4) (app (app (var 3) (pr1 (var 0))) (pr2 (var 0))))
    (var 0))))

lemma HasType.recNatFn :
    B.Closed → Γ ⊢[Δ, H] recNatFn B ⦂ B ⟶ (NatTy ⟶ B ⟶ B) ⟶ NatTy ⟶ B := by
  intro hB
  refine .lam hB (.lam (.arr NatTy.closed (.arr hB hB)) (.lam NatTy.closed
    (.recur NatTy.closed hB ?_ (.var rfl))))
  exact .case .unit (.prod NatTy.closed hB) (.var rfl) (.var rfl)
    (.app (.app (.var rfl) (.pr1 (.var rfl))) (.pr2 (.var rfl)))

/-- `Bool = 1 + 1`. -/
abbrev BoolT : Typ := 𝟭 ⨁ 𝟭

/-- `Maybe A = A + 1`, with `just = in1 ·` and `nothing = in2 ()`. -/
abbrev MaybeT (A : Typ) : Typ := A ⨁ 𝟭

abbrev Term.just (t : Term) : Term := in1 t
abbrev Term.nothing : Term := in2 unit

/-- `true` and `false` of `Bool`, as the notation writes them; `protected`, so
that `open Term` leaves Lean's `true` and `false` alone. -/
protected abbrev Term.true : Term := in1 unit
@[inherit_doc Term.true] protected abbrev Term.false : Term := in2 unit

/-- The numeral of a natural number. -/
def Term.numeral : Nat → Term
  | 0 => Term.zero
  | n + 1 => Term.succ (Term.numeral n)

lemma Term.numeral_closed : ∀ n, (Term.numeral n).Closed
  | 0 => trivial
  | n + 1 => Term.numeral_closed n

lemma Term.numeral_isMValue : ∀ n, IsMValue (Term.numeral n)
  | 0 => .cons (.in1 .unit)
  | n + 1 => .cons (.in2 (Term.numeral_isMValue n))

/-- The functorial action of `1 + α` on the zero constructor. -/
lemma Eval.fmap₁_nat_zero {S C} {g : MVal} {ε} : g.val.Closed →
    (((Term.fmap₁ (𝟭 ⨁ Typ.α₀) S C).app g.val).app (Term.in1 Term.unit), ε) ⇓ (MVal.in1 MVal.unit, ε) := by
  intro hg
  refine Eval.fmap₁_app (u := MVal.in1 MVal.unit) rfl hg ?_
  refine Eval.case1 (Eval.in1 (Eval.value IsMValue.unit)) ?_
  simp [Term.fmap, Term.apps, Term.sub, hg.subs]
  exact Eval.in1 (Eval.app (Eval.app (Eval.value IsMValue.lam) (Eval.value g.property)
    (Eval.value IsMValue.lam)) (Eval.value IsMValue.unit) (Eval.value IsMValue.unit))

/-- The functorial action of `1 + α` on the successor constructor. -/
lemma Eval.fmap₁_nat_succ {S C} {g y w : MVal} {ε ε'} : g.val.Closed →
    (Term.app g.val y.val, ε) ⇓ (w, ε') →
    (((Term.fmap₁ (𝟭 ⨁ Typ.α₀) S C).app g.val).app (Term.in2 y.val), ε) ⇓ (MVal.in2 w, ε') := by
  intro hg R
  refine Eval.fmap₁_app (u := MVal.in2 y) rfl hg ?_
  refine Eval.case2 (Eval.in2 (Eval.value y.property)) ?_
  simp [Term.fmap, Term.apps, Term.sub, Typ.wfB, hg.subs]
  refine Eval.in2 (Eval.app (Eval.app (Eval.value IsMValue.lam) (Eval.value g.property)
    (Eval.value IsMValue.lam)) (Eval.value y.property) ?_)
  simp [Term.sub, hg.subs]
  exact R

/-- The body of the recursion of `Term.recNatFn`, with base case `sv` and step `fv`. -/
def Term.recNatBody (sv fv : Term) : Term :=
  .case (.var 0) sv (.app (.app fv (.pr1 (.var 0))) (.pr2 (.var 0)))

lemma Term.recNatBody_closed {sv fv : Term} : sv.Closed → fv.Closed → (Term.recNatBody sv fv).ClosedAt 2 := by
  intro hsv hfv
  simp only [Term.recNatBody, Term.ClosedAt]
  exact ⟨by omega, hsv.mono (by omega), ⟨hfv.mono (by omega), by omega⟩, by omega⟩

/-- Evaluating `Term.recNatFn` applied to its three arguments. -/
lemma Eval.recNatFn_app {B S F N ε ε₁ ε₂ ε₃ ε₄} {sv fv n r : MVal} : sv.val.Closed → fv.val.Closed →
    (S, ε) ⇓ (sv, ε₁) → (F, ε₁) ⇓ (fv, ε₂) → (N, ε₂) ⇓ (n, ε₃) →
    (Term.recur (𝟭 ⨁ Typ.α₀) B (Term.recNatBody sv.val fv.val) n.val, ε₃) ⇓ (r, ε₄) →
    ((((Term.recNatFn B).app S).app F).app N, ε) ⇓ (r, ε₄) := by
  intro hsv hfv RS RF RN Rr
  refine Eval.app (Eval.app (Eval.app (Eval.value IsMValue.lam) RS (Eval.value IsMValue.lam))
    RF (Eval.value IsMValue.lam)) RN ?_
  simp [Term.sub, hsv.subs, hfv.subs]
  exact Rr

lemma Eval.recur_numeral_zero {B} {sv fv : Term} {ε ε'} {u : MVal} : sv.Closed → fv.Closed →
    (sv, ε) ⇓ (u, ε') →
    (Term.recur (𝟭 ⨁ Typ.α₀) B (Term.recNatBody sv fv) (Term.numeral 0), ε) ⇓ (u, ε') := by
  intro hsv hfv Rs
  have hg : (Term.lam (Term.pair (.var 0) (Term.recur (𝟭 ⨁ Typ.α₀) B (Term.recNatBody sv fv) (.var 0)))).Closed :=
    ⟨Nat.zero_lt_one, Term.recNatBody_closed hsv hfv, Nat.zero_lt_one⟩
  refine Eval.recur (Eval.cons (Eval.in1 (Eval.value IsMValue.unit)))
    (Eval.fmap₁_nat_zero (g := ⟨_, IsMValue.lam⟩) hg) ?_
  simp [Term.recNatBody, Term.sub, hsv.subs, hfv.subs]
  exact Eval.case1 (Eval.in1 (Eval.value IsMValue.unit)) (by simp [Term.sub, hsv.subs]; exact Rs)

lemma Eval.recur_numeral_succ {B} {sv fb : Term} {k ε ε₁ ε₂} {u w : MVal} : sv.Closed → fb.ClosedAt 2 →
    (Term.recur (𝟭 ⨁ Typ.α₀) B (Term.recNatBody sv (Term.lam (Term.lam fb))) (Term.numeral k), ε) ⇓
      (u, ε₁) →
    (fb.subs [u.val, Term.numeral k] 0, ε₁) ⇓ (w, ε₂) →
    (Term.recur (𝟭 ⨁ Typ.α₀) B (Term.recNatBody sv (Term.lam (Term.lam fb))) (Term.numeral (k + 1)), ε) ⇓ (w, ε₂) := by
  intro hsv hfb Rrec Rf
  have hfbn : ∀ (γ : List Term) (i : Nat), 2 ≤ i → fb.subs γ i = fb := fun γ i h => hfb.subs_eq h
  have hg : (Term.lam (Term.pair (.var 0)
      (Term.recur (𝟭 ⨁ Typ.α₀) B (Term.recNatBody sv (Term.lam (Term.lam fb))) (.var 0)))).Closed :=
    ⟨Nat.zero_lt_one, Term.recNatBody_closed hsv hfb, Nat.zero_lt_one⟩
  refine Eval.recur (Eval.cons (Eval.in2 (Eval.value (Term.numeral_isMValue k))))
    (Eval.fmap₁_nat_succ (g := ⟨_, IsMValue.lam⟩) (y := ⟨Term.numeral k, Term.numeral_isMValue k⟩)
      (w := MVal.pair ⟨Term.numeral k, Term.numeral_isMValue k⟩ u) (ε := ε) (ε' := ε₁) hg ?_) ?_
  · refine Eval.app (Eval.value IsMValue.lam) (Eval.value (Term.numeral_isMValue k)) ?_
    simp [Term.recNatBody, Term.sub, hsv.subs, hfbn]
    exact Eval.pair (Eval.value (Term.numeral_isMValue k)) Rrec
  · simp [Term.recNatBody, Term.sub, hsv.subs, hfbn]
    refine Eval.case2 (Eval.in2 (Eval.pair (Eval.value (Term.numeral_isMValue k))
      (Eval.value u.property))) ?_
    simp [Term.sub, hfbn]
    refine Eval.app (Eval.app (Eval.value IsMValue.lam)
      (Eval.pr1 (Eval.pair (Eval.value (Term.numeral_isMValue k)) (Eval.value u.property)))
      (Eval.value IsMValue.lam))
      (Eval.pr2 (Eval.pair (Eval.value (Term.numeral_isMValue k)) (Eval.value u.property))) ?_
    rw [Term.sub, Term.subs_subs_closed (γ := [Term.numeral k])
      (fun v hv => by rcases List.mem_singleton.mp hv with rfl; exact Term.numeral_closed k)]
    exact Rf

lemma Term.recNatFn_closed {B} : (Term.recNatFn B).Closed := by
  simp [Term.recNatFn, Term.ClosedAt]
