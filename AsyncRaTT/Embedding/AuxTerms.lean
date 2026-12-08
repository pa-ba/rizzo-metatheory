import AsyncRaTT.ToRizzo
import Rizzo.Semantics

/-!
Evaluation of the auxiliary Rizzo terms used by the translation: numerals,
`selectFn`, and the `⊛`-fold in the translation of `delay`.
-/

namespace ToRizzo

------------------------------------------------
-- Numerals                                   --
------------------------------------------------

/-- Async RaTT numerals. -/
def numA : Nat → AsyncRaTT.Term
  | 0 => .zero
  | n + 1 => .suc (numA n)

lemma translate_numA : ∀ n, translate (numA n) = Term.numeral n
  | 0 => rfl
  | n + 1 => by
      show Term.succ (translate (numA n)) = Term.numeral (n + 1)
      rw [translate_numA n]; rfl

lemma numA_isValue : ∀ n, (numA n).IsValue
  | 0 => trivial
  | n + 1 => numA_isValue n

lemma numA_closed : ∀ n, (numA n).Closed
  | 0 => trivial
  | n + 1 => numA_closed n

------------------------------------------------
-- `select'`                                  --
------------------------------------------------

/-- The body of the delayed computation produced by `select' s t`. -/
def selectBody (s t : Term) : Term :=
  .lam (.case (.var 0)
    (.case (.var 0) (.in1 (.in1 (.pair (.var 0) t))) (.in1 (.in2 (.pair s (.var 0)))))
    (.in2 (.var 0)))

lemma selectBody_closed {s t : Term} : s.Closed → t.Closed → (selectBody s t).Closed := by
  intro hs ht
  have hs' : s.ClosedAt 3 := hs.mono (by omega)
  have ht' : t.ClosedAt 3 := ht.mono (by omega)
  simp only [selectBody, Term.ClosedAt]
  exact ⟨by omega, ⟨by omega, ⟨by omega, ht'⟩, hs', by omega⟩, by omega⟩

lemma selectFn_closed : selectFn.Closed := by
  simp [selectFn, Term.fmapE, Term.ClosedAt]

/-- `select' s t` evaluates to `delay (selectBody s t) ⧁ select s t`. -/
lemma selectFn_eval {ε ε₁ ε₂ X₁ X₂} {u v : MVal} : u.val.Closed → v.val.Closed →
    (X₁, ε) ⇓ (u, ε₁) → (X₂, ε₁) ⇓ (v, ε₂) →
    (Term.app (Term.app selectFn X₁) X₂, ε) ⇓
      (MVal.appE (MVal.delay (selectBody u.val v.val)) (MVal.select u v), ε₂) := by
  intro hu hv R₁ R₂
  refine Eval.app (Eval.app (Eval.value IsMValue.lam) R₁ (Eval.value IsMValue.lam)) R₂ ?_
  rw [show ((Term.app (Term.app Term.fmapE _) _).subs [u.val] 1).sub v.val
      = Term.app (Term.app Term.fmapE (selectBody u.val v.val)) (Term.select u.val v.val) from by
    simp [selectBody, Term.fmapE, Term.sub, Term.subs, hu.subs]]
  have h2 : (Term.app Term.fmapE (selectBody u.val v.val), ε₂) ⇓
      (MVal.lam (Term.appE (Term.delay (selectBody u.val v.val)) (Term.var 0)), ε₂) :=
    Eval.app (Eval.value IsMValue.lam) (Eval.value IsMValue.lam) (Eval.value IsMValue.lam)
  refine Eval.app h2 (Eval.select (Eval.value u.property) (Eval.value v.property)) ?_
  show ((Term.appE (Term.delay (selectBody u.val v.val)) (Term.var 0)).sub
    (Term.select u.val v.val), ε₂) ⇓ _
  rw [show (Term.appE (Term.delay (selectBody u.val v.val)) (Term.var 0)).sub
        (Term.select u.val v.val)
      = Term.appE (Term.delay (selectBody u.val v.val)) (Term.select u.val v.val) from by
    simp [Term.sub, Term.subs, (selectBody_closed hu hv).subs]]
  exact Eval.appE (Eval.value IsMValue.delay)
    (Eval.select (Eval.value u.property) (Eval.value v.property))

/-- Advancing `select' s t` when only the first component ticked. -/
lemma selectBody_eval1 {ε} {u v w : MVal} : u.val.Closed → v.val.Closed →
    ((selectBody u.val v.val).app (Term.in1 (Term.in1 w.val)), ε) ⇓
      (MVal.in1 (MVal.in1 (MVal.pair w v)), ε) := by
  intro hu hv
  refine Eval.app (Eval.value IsMValue.lam)
    (Eval.value (IsMValue.in1 (IsMValue.in1 w.property))) ?_
  simp only [Term.sub, Term.subs, hu.subs, hv.subs]
  refine Eval.case1 (Eval.in1 (Eval.in1 (Eval.value w.property))) ?_
  simp only [Term.sub, Term.subs, hu.subs, hv.subs]
  refine Eval.case1 (Eval.in1 (Eval.value w.property)) ?_
  simp only [Term.sub, Term.subs, hv.subs]
  exact Eval.in1 (Eval.in1 (Eval.pair (Eval.value w.property) (Eval.value v.property)))

/-- Advancing `select' s t` when only the second component ticked. -/
lemma selectBody_eval2 {ε} {u v w : MVal} : u.val.Closed → v.val.Closed →
    ((selectBody u.val v.val).app (Term.in1 (Term.in2 w.val)), ε) ⇓
      (MVal.in1 (MVal.in2 (MVal.pair u w)), ε) := by
  intro hu hv
  refine Eval.app (Eval.value IsMValue.lam)
    (Eval.value (IsMValue.in1 (IsMValue.in2 w.property))) ?_
  simp only [Term.sub, Term.subs, hu.subs, hv.subs]
  refine Eval.case1 (Eval.in1 (Eval.in2 (Eval.value w.property))) ?_
  simp only [Term.sub, Term.subs, hu.subs, hv.subs]
  refine Eval.case2 (Eval.in2 (Eval.value w.property)) ?_
  simp only [Term.sub, Term.subs, hu.subs]
  exact Eval.in1 (Eval.in2 (Eval.pair (Eval.value u.property) (Eval.value w.property)))

/-- Advancing `select' s t` when both components ticked. -/
lemma selectBody_eval3 {ε} {u v w₁ w₂ : MVal} : u.val.Closed → v.val.Closed →
    ((selectBody u.val v.val).app (Term.in2 (Term.pair w₁.val w₂.val)), ε) ⇓
      (MVal.in2 (MVal.pair w₁ w₂), ε) := by
  intro hu hv
  refine Eval.app (Eval.value IsMValue.lam)
    (Eval.value (IsMValue.in2 (IsMValue.pair w₁.property w₂.property))) ?_
  simp only [Term.sub, Term.subs, hu.subs, hv.subs]
  refine Eval.case2 (Eval.in2 (Eval.pair (Eval.value w₁.property) (Eval.value w₂.property))) ?_
  simp only [Term.sub, Term.subs]
  exact Eval.in2 (Eval.pair (Eval.value w₁.property) (Eval.value w₂.property))

------------------------------------------------
-- The `⊛`-fold of `delay`                    --
------------------------------------------------

/-- Folding `⊛` over variables holding thunks `delay sᵢ` evaluates to
`delay (G s₁ … sₙ)`. -/
lemma Eval.foldl_appA_vars {G} {zs : List Nat} {ρ : Nat → Nat} {γ ss : List Term} {ε} :
    List.Forall₂ (fun z s => γ[ρ z]? = some (Term.delay s)) zs ss →
    (zs.foldl (fun f z => Term.appA f ((Term.var (ρ z)).subs γ 0)) (Term.delay G), ε) ⇓
      (MVal.delay (Term.apps G ss), ε) := by
  intro hss
  have hvals : List.Forall₂ (fun v s => (v, ε) ⇓ (MVal.delay s, ε))
      (zs.map (fun z => (Term.var (ρ z)).subs γ 0)) ss :=
    List.forall₂_map_left_iff.mpr
      (hss.imp fun z s h => by rw [Term.subs_var_zero h]; exact Eval.value IsMValue.delay)
  have R := Eval.foldl_appA (G := G) (Eval.value IsMValue.delay) hvals
  rwa [List.foldl_map] at R

end ToRizzo
