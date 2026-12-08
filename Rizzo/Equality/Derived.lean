import Rizzo.Equality.Calc

/-!
Derived rules of the equational theory, proved by calculation. In the `▹` rules, `comp f g`,
`sel g h` and `xs @ d` are functions applied to their arguments, so these are evaluated now
as `▹` does; as `λ`s with `f` inside, the rules would fail for an `f` that reads a signal.
-/

open Term Typ RizzoNotation EqCalc

variable {Γ : Ctx} {Δ : ChanCtx} {H : HeapTy} {A B A' B' : Typ}

----------------------------------------------------------------------
-- The functions the rules with `▹` build                           --
----------------------------------------------------------------------

/-- `selMap` as a function, so that `g` and `h` are evaluated now. -/
termdef Term.sel : Term :=
  λ g h y . case y of
      in1 e . in1 (case e of in1 a . in1 (g a) | in2 b . in2 (h b))
    | in2 p . both (g (pr1 p)) (h (pr2 p))

lemma HasType.sel :
    A.Closed → B.Closed → A'.Closed → B'.Closed →
    Γ ⊢[Δ, H] sel ⦂ (A ⟶ A') ⟶ (B ⟶ B') ⟶ ((A ⨁ B) ⨁ (A ⨂ B)) ⟶ ((A' ⨁ B') ⨁ (A' ⨂ B')) := by
  intro hA hB hA' hB'
  type_check [Term.sel]

-- kept folded in calculations; `mkSig` and `renew` unfold by their unfolding lemmas
eq_atom Term.fmapE using HasType.fmapE
eq_atom Term.atOp using HasType.atOp
eq_atom Term.comp using HasType.comp
eq_atom Term.sel using HasType.sel
eq_atom Term.mapLeft using HasType.mapLeft
eq_atom Term.mkSig using HasType.mkSig
eq_atom Term.fmapMaybe using HasType.fmapMaybe
eq_atom Term.renew using HasType.renew

namespace Equality

----------------------------------------------------------------------
-- The rules with `▹`                                               --
----------------------------------------------------------------------

/-- **`(λ x . x) ▹ d = d`**, from `appE_id`. -/
theorem fmapE_id : A.Closed → [d : Ⓔ A] ⊢[Δ] (λ x . x) ▹ d = d ⦂ Ⓔ A := by
  intro hA
  eq_calc d ⊢
      (λ x . x) ▹ d
    = { unfold fmapE }
      delay (λ x . x) ⧁ d
    = { appE_id }
      d

/-- **`f ▹ (g ▹ d) = comp f g ▹ d`**, from `appE_comp`. -/
theorem fmapE_comp {C : Typ} : A.Closed → B.Closed → C.Closed →
    [f : B ⟶ C, g : A ⟶ B, d : Ⓔ A] ⊢[Δ] f ▹ (g ▹ d) = comp f g ▹ d ⦂ Ⓔ C := by
  intro hA hB hC
  eq_calc f g d ⊢
      f ▹ (g ▹ d)
    = { unfold fmapE }
      delay f ⧁ (delay g ⧁ d)
    = { appE_comp }
      delay (f ∘ g) ⧁ d
    = { unfold fmapE }
      (f ∘ g) ▹ d
    = { unfold comp }
      comp f g ▹ d

/-- **`select t never = (λ x . left x) ▹ t`**, from `select_neverR`. -/
theorem select_neverR_fmapE : A.Closed → B.Closed →
    [t : Ⓔ A] ⊢[Δ] select t never = (λ x . left x) ▹ t ⦂ Ⓔ ((A ⨁ B) ⨁ (A ⨂ B)) := by
  intro hA hB
  eq_calc t ⊢
      select t never
    = { select_neverR }
      delay (λ x . left x) ⧁ t
    = { unfold fmapE }
      (λ x . left x) ▹ t

/-- **`select (g ▹ a) (h ▹ b) = sel g h ▹ select a b`**, from `select_appE`. -/
theorem select_fmapE : A.Closed → B.Closed → A'.Closed → B'.Closed →
    [g : A ⟶ A', h : B ⟶ B', a : Ⓔ A, b : Ⓔ B] ⊢[Δ]
      select (g ▹ a) (h ▹ b) = sel g h ▹ select a b ⦂ Ⓔ ((A' ⨁ B') ⨁ (A' ⨂ B')) := by
  intro hA hB hA' hB'
  eq_calc g h a b ⊢
      select (g ▹ a) (h ▹ b)
    = { unfold fmapE }
      select (delay g ⧁ a) (delay h ⧁ b)
    = { select_appE }
      delay (λ y . case y of
          in1 e . in1 (case e of in1 a . in1 (g a) | in2 b . in2 (h b))
        | in2 p . both (g (pr1 p)) (h (pr2 p))) ⧁ select a b
    = { unfold fmapE }
      (λ y . case y of
          in1 e . in1 (case e of in1 a . in1 (g a) | in2 b . in2 (h b))
        | in2 p . both (g (pr1 p)) (h (pr2 p))) ▹ select a b
    = { unfold sel }
      sel g h ▹ select a b

/-- **`(λ y . case y of left/right e . f e | both p . g (pr1 p)) ▹ select d d = g ▹ d`**,
from `select_diag_fst`. The hint names `f` (`x₀`): the matcher misses it under the binders. -/
theorem select_diag_fst_fmapE {C : Typ} : A.Closed → C.Closed →
    [f : (A ⨁ A) ⟶ C, g : A ⟶ C, d : Ⓔ A] ⊢[Δ]
      (λ y . case y of in1 e . f e | in2 p . g (pr1 p)) ▹ select d d = g ▹ d ⦂ Ⓔ C := by
  intro hA hC
  eq_calc f g d ⊢
      (λ y . case y of in1 e . f e | in2 p . g (pr1 p)) ▹ select d d
    = { unfold fmapE }
      delay (λ y . case y of in1 e . f e | in2 p . g (pr1 p)) ⧁ select d d
    = { select_diag_fst (f := x₀) }
      delay g ⧁ d
    = { unfold fmapE }
      g ▹ d

/-- **`select a b = swap ▹ select b a`**, from `select_comm`. -/
theorem select_comm_fmapE (hA : A.Closed) (hB : B.Closed) :
    [a : Ⓔ A, b : Ⓔ B] ⊢[Δ] select a b = swap ▹ select b a ⦂ Ⓔ ((A ⨁ B) ⨁ (A ⨂ B)) := by
  eq_calc a b ⊢
      select a b
    = { select_comm }
      delay swap ⧁ select b a
    = { unfold fmapE }
      swap ▹ select b a

/-- **`select (select a b) c = reassoc ▹ select a (select b c)`**, from `select_assoc`. -/
theorem select_assoc_fmapE {C : Typ} (hA : A.Closed) (hB : B.Closed) (hC : C.Closed) :
    [a : Ⓔ A, b : Ⓔ B, c : Ⓔ C] ⊢[Δ]
      select (select a b) c = reassoc ▹ select a (select b c) ⦂
      Ⓔ ((((A ⨁ B) ⨁ (A ⨂ B)) ⨁ C) ⨁ (((A ⨁ B) ⨁ (A ⨂ B)) ⨂ C)) := by
  eq_calc a b c ⊢
      select (select a b) c
    = { select_assoc }
      delay reassoc ⧁ select a (select b c)
    = { unfold fmapE }
      reassoc ▹ select a (select b c)

/-- **`tail xs = xs @ tail xs`**, from `tail_self`. -/
theorem tail_self_atOp : A.Closed → [xs : A.sig] ⊢[Δ] tail xs = xs @ tail xs ⦂ Ⓔ A.sig := by
  intro hA
  eq_calc xs ⊢
      tail xs
    = { tail_self }
      delay (λ _ . xs) ⧁ tail xs
    = { unfold fmapE }
      (λ _ . xs) ▹ tail xs
    = { unfold atOp }
      xs @ tail xs

----------------------------------------------------------------------
-- Two rules with `▹` that follow from the others                   --
----------------------------------------------------------------------

/-- **`select never t = (λ x . right x) ▹ t`**, by commutativity of `select`. -/
theorem select_neverL_fmapE : A.Closed → B.Closed →
    [t : Ⓔ B] ⊢[Δ] select never t = (λ x . right x) ▹ t ⦂ Ⓔ ((A ⨁ B) ⨁ (A ⨂ B)) := by
  intro hA hB
  eq_calc t ⊢
      select never t
    = { select_comm_fmapE }
      (λ y . case y of
          in1 e . in1 (case e of in1 x . in2 x | in2 x . in1 x)
        | in2 p . both (pr2 p) (pr1 p)) ▹ select t never
    = { select_neverR_fmapE }
      (λ y . case y of
          in1 e . in1 (case e of in1 x . in2 x | in2 x . in1 x)
        | in2 p . both (pr2 p) (pr1 p)) ▹ ((λ x . left x) ▹ t)
    = { fmapE_comp }
      comp (λ y . case y of
          in1 e . in1 (case e of in1 x . in2 x | in2 x . in1 x)
        | in2 p . both (pr2 p) (pr1 p)) (λ x . left x) ▹ t
    = { unfold comp, beta, case_beta }
      (λ x . right x) ▹ t

/-- **`select never never = never`**: with nothing to fire there is nothing to select. -/
theorem select_never_never : A.Closed → B.Closed →
    ⊢[Δ] [rz| select never never] = [rz| never] ⦂ Ⓔ ((A ⨁ B) ⨁ (A ⨂ B)) := by
  intro hA hB
  eq_calc ⊢
      select never never
    = { select_neverL_fmapE }
      (λ x . right x) ▹ never
    = { unfold fmapE, appE_never }
      never

/-- **`select (tail xs) (tail xs) = (λ x . both x x) ▹ tail xs`**: both advances of
`tail xs` give `xs` itself (`tail_self_atOp`). -/
theorem select_diag_tail_fmapE : A.Closed →
    [xs : A.sig] ⊢[Δ] select (tail xs) (tail xs) = (λ x . both x x) ▹ tail xs ⦂
      Ⓔ ((A.sig ⨁ A.sig) ⨁ (A.sig ⨂ A.sig)) := by
  intro hA
  eq_calc xs ⊢
      select (tail xs) (tail xs)
    = { tail_self_atOp }
      select (xs @ tail xs) (xs @ tail xs)
    = { unfold atOp }
      select ((λ _ . xs) ▹ tail xs) ((λ _ . xs) ▹ tail xs)
    = { select_fmapE }
      sel (λ _ . xs) (λ _ . xs) ▹ select (tail xs) (tail xs)
    = { unfold sel, beta }
      (λ y . case y of
          in1 e . (λ e' . in1 (case e' of in1 a . in1 xs | in2 b . in2 xs)) e
        | in2 p . (λ _ . both xs xs) (pr1 p)) ▹ select (tail xs) (tail xs)
    = { select_diag_fst_fmapE }
      (λ _ . both xs xs) ▹ tail xs
    = { unfold comp, beta }
      comp (λ x . both x x) (λ _ . xs) ▹ tail xs
    = { fmapE_comp }
      (λ x . both x x) ▹ ((λ _ . xs) ▹ tail xs)
    = { unfold atOp }
      (λ x . both x x) ▹ (xs @ tail xs)
    = { tail_self_atOp }
      (λ x . both x x) ▹ tail xs

/-! Their forms with `delay`, for any term `t` and any stable `v`. -/

private theorem select_neverL_delay : A.Closed → B.Closed →
    [t : Ⓔ B] ⊢[Δ] select never t = delay (λ x . right x) ⧁ t ⦂ Ⓔ ((A ⨁ B) ⨁ (A ⨂ B)) := by
  intro hA hB
  eq_calc t ⊢
      select never t
    = { select_neverL_fmapE }
      (λ x . right x) ▹ t
    = { unfold fmapE }
      delay (λ x . right x) ⧁ t

private theorem select_diag_tail_delay : A.Closed →
    [xs : A.sig] ⊢[Δ] select (tail xs) (tail xs) = delay (λ x . both x x) ⧁ tail xs ⦂
      Ⓔ ((A.sig ⨁ A.sig) ⨁ (A.sig ⨂ A.sig)) := by
  intro hA
  eq_calc xs ⊢
      select (tail xs) (tail xs)
    = { select_diag_tail_fmapE }
      (λ x . both x x) ▹ tail xs
    = { unfold fmapE }
      delay (λ x . both x x) ⧁ tail xs

/-- **`select never t = delay (λ x . right x) ⧁ t`**, for any `t`. -/
theorem EqJ.select_neverL {Δ Γ A B t} :
    A.Closed → B.Closed → (Γ ⊢[Δ] t ⦂ Ⓔ B) →
    Γ ⊢[Δ] Term.select Term.never t =
      Term.appE (Term.delay (Term.lam (Term.in1 (Term.in2 x₀)))) t ⦂ Ⓔ ((A ⨁ B) ⨁ (A ⨂ B)) := by
  intro hA hB Tt
  have h := EqJ.instantiate (σ := [t]) (Ctx.Closed.cons (Typ.Wf.delayE hB) Ctx.Closed.nil)
    (select_neverL_delay (Δ := Δ) hA hB)
    ⟨Tt, ⟨by usage_tac, by usage_tac⟩, trivial⟩
  simpa using h

/-- **`select (tail v) (tail v) = delay selDiag ⧁ tail v`**, for a stable `v`. -/
theorem EqJ.select_diag_tail {Δ Γ A} {v : Term} : A.Closed → (Γ ⊢[Δ] v ⦂ .sig A) →
    v.Stable 0 →
    Γ ⊢[Δ] Term.select (Term.tail v) (Term.tail v) =
      Term.appE (Term.delay Term.selDiag) (Term.tail v) ⦂ Ⓔ ((A.sig ⨁ A.sig) ⨁ (A.sig ⨂ A.sig)) := by
  intro hA Tv hS
  have h := EqJ.instantiate (σ := [v]) (Ctx.Closed.cons (Typ.Wf.sig hA) Ctx.Closed.nil)
    (select_diag_tail_delay (Δ := Δ) hA) (SubstOK.stable Tv hS trivial)
  simpa [Term.selDiag] using h

----------------------------------------------------------------------
-- Owned equality at `Ⓔ`                                           --
----------------------------------------------------------------------

/-- `λ c . c :: never`: stores a delivered value as a signal that is never updated. -/
def Term.storeConst (C : Typ) : Term := Term.lam (Term.sig C x₀ Term.never)

/-- `head ▹ (storeConst C ▹ u) = u`. -/
private theorem head_storeConst {Δ Γ C u} : C.Closed → (Γ ⊢[Δ] u ⦂ Ⓔ C) →
    Γ ⊢[Δ] Term.appE (Term.delay (Term.lam (Term.head x₀)))
      (Term.appE (Term.delay (Term.storeConst C)) u) = u ⦂ Ⓔ C := by
  intro hC Tu
  have hS : (Typ.sig C).Closed := .sig hC
  have TK : Γ ⊢[Δ] Term.storeConst C ⦂ C ⟶ .sig C := .lam hC (.sig (.var rfl) (.never hS))
  have Tf : Γ ⊢[Δ] Term.lam (Term.head x₀) ⦂ .sig C ⟶ C := .lam hS (.head (.var rfl))
  have e₁ := EqJ.appE_comp hC hS Tf TK Tu
  simp [Term.storeConst, Term.shift] at e₁
  refine e₁.trans ?_
  have inner : Γ ⊢[Δ] Term.lam (Term.app (Term.lam (Term.head x₀))
      (Term.app (Term.lam (Term.sig C x₀ Term.never)) x₀)) = Term.lam x₀ ⦂ C ⟶ C := by
    apply EqJ.lam hC
    -- `simpa` would leave an `if 0 = 0` from `Term.inst`; `exact` unfolds it
    have a : (C :: Γ) ⊢[Δ] Term.app (Term.lam (Term.sig C x₀ Term.never)) x₀ =
        Term.sig C x₀ Term.never ⦂ .sig C :=
      EqJ.beta_stable hC (.sig (.var rfl) (.never hS)) (.var rfl) .var
    have b : (C :: Γ) ⊢[Δ] Term.app (Term.lam (Term.head x₀)) (Term.sig C x₀ Term.never) =
        Term.head (Term.sig C x₀ Term.never) ⦂ C :=
      EqJ.beta_stable hS (.head (.var rfl)) (.sig (.var rfl) (.never hS)) (.sig .var)
    exact (EqJ.app (.refl (.lam hS (.head (.var rfl)))) a).trans (b.trans (EqJ.head_sig hC (.var rfl) (.never hS)))
  exact (EqJ.appE (.delay inner) (.refl Tu)).trans
    (EqJ.appE_id hC Tu)

/-- **Owned equality at `Ⓔ C` is equality of stored signals**: `v :: (storeConst C ▹ s)
= v :: (storeConst C ▹ t)` gives `s ≗ t`. At a fresh variable `v` this is an equivalence,
with `EqJ.sig_never_of_own`. -/
theorem EqJ.own_of_sig_never {Δ Γ C v s t} : C.Closed → (Γ ⊢[Δ] v ⦂ C) →
    (Γ ⊢[Δ] s ⦂ Ⓔ C) → (Γ ⊢[Δ] t ⦂ Ⓔ C) →
    Γ ⊢[Δ] Term.sig C v (Term.appE (Term.delay (Term.storeConst C)) s) =
      Term.sig C v (Term.appE (Term.delay (Term.storeConst C)) t) ⦂ .sig C →
    Γ ⊢[Δ] s ≗ t ⦂ Ⓔ C := by
  intro hC Tv Ts Tt h
  have hS : (Typ.sig C).Closed := .sig hC
  have TK : Γ ⊢[Δ] Term.storeConst C ⦂ C ⟶ .sig C := .lam hC (.sig (.var rfl) (.never hS))
  -- the stored tails are owned-equal
  have h₁ : Γ ⊢[Δ] Term.appE (Term.delay (Term.storeConst C)) s ≗
      Term.appE (Term.delay (Term.storeConst C)) t ⦂ Ⓔ (.sig C) :=
    .trans (.sym (.tail_sig Tv (.appE (.delay TK) Ts)))
      (.trans (.own_eq (.tail h)) (.tail_sig Tv (.appE (.delay TK) Tt)))
  exact .trans (.own_eq (.sym (head_storeConst hC Ts)))
    (.trans (.own_appE (.delay (.lam hS (.head (.var rfl)))) h₁) (.own_eq (head_storeConst hC Tt)))

/-- The converse of `EqJ.own_of_sig_never`: owned-equal events store as equal signals. -/
theorem EqJ.sig_never_of_own {Δ Γ C v s t} : C.Closed → (Γ ⊢[Δ] v ⦂ C) →
    Γ ⊢[Δ] s ≗ t ⦂ Ⓔ C →
    Γ ⊢[Δ] Term.sig C v (Term.appE (Term.delay (Term.storeConst C)) s) =
      Term.sig C v (Term.appE (Term.delay (Term.storeConst C)) t) ⦂ .sig C := by
  intro hC Tv h
  exact .sig (.refl Tv) (.own_appE (.delay (.lam hC (.sig (.var rfl) (.never (.sig hC))))) h)

/-- At `Ⓔ (Sig A)` no storing is needed: `v :: s = v :: t` gives `s ≗ t`. -/
theorem EqJ.own_of_sig {Δ Γ A v s t} : A.Closed → (Γ ⊢[Δ] v ⦂ A) →
    (Γ ⊢[Δ] s ⦂ Ⓔ (.sig A)) → (Γ ⊢[Δ] t ⦂ Ⓔ (.sig A)) →
    Γ ⊢[Δ] Term.sig A v s = Term.sig A v t ⦂ .sig A → Γ ⊢[Δ] s ≗ t ⦂ Ⓔ (.sig A) := by
  intro hA Tv Ts Tt h
  exact .trans (.sym (.tail_sig Tv Ts)) (.trans (.own_eq (.tail h)) (.tail_sig Tv Tt))

/-- The converse of `EqJ.own_of_sig`. -/
theorem EqJ.sig_of_own {Δ Γ A v s t} : (Γ ⊢[Δ] v ⦂ A) →
    Γ ⊢[Δ] s ≗ t ⦂ Ⓔ (.sig A) → Γ ⊢[Δ] Term.sig A v s = Term.sig A v t ⦂ .sig A :=
  fun Tv h => .sig (.refl Tv) h

end Equality

----------------------------------------------------------------------
-- Substitution lemmas for `keep_cont`                              --
----------------------------------------------------------------------

/-! The reindexing of the branches of `keep_cont`. -/

/-- Swapping `c` and `c + 1`, three weakenings, and `c` moved to `c + 3`: two weakenings. -/
theorem Term.swap_reindex {t : Term} : ∀ {c : Nat},
    (((((t.shift (c + 2)).inst c (var (c + 1))).shift (c + 2)).shift (c + 2)).shift (c + 2)).inst c
      (var (c + 3)) = (t.shift (c + 1)).shift (c + 1) := by
  induction t <;> intro c <;> simp only [Term.inst, Term.shift]
  case var x => subst_var
  all_goals (congr 1; all_goals apply_assumption)

/-- The same with two weakenings, and any term for the variable `c`. -/
theorem Term.swap_reindex' {t u : Term} : ∀ {c : Nat},
    ((((t.shift (c + 2)).inst c (var (c + 1))).shift (c + 2)).shift (c + 2)).inst c u =
      ((t.shift (c + 1)).shift (c + 1)).inst (c + 3) u := by
  induction t generalizing u <;> intro c <;> simp only [Term.inst, Term.shift]
  case var x => subst_var
  all_goals (congr 1; all_goals apply_assumption)

/-- The reindexing of the branch `left` of `keep_cont`, applied to `x` and `y` (and, primed,
to the new `tail (s :: t)`). -/
theorem Term.keep_reindex_left {t : Term} {c : Nat} (N₁ : t.NoVar (c + 1))
    (N₂ : t.NoVar (c + 2)) :
    ((((t.inst (c + 1) unit).inst (c + 1) unit).shift (c + 2)).inst c (var (c + 1))
      |>.shift (c + 2) |>.shift (c + 2) |>.shift (c + 2) |>.inst c (var (c + 3))) = t := by
  rw [Term.swap_reindex, (N₂.inst_unit_le le_rfl).shift_inst_unit, N₁.shift_inst_unit]

theorem Term.keep_reindex_left' {t : Term} {c : Nat} {u : Term} (N₁ : t.NoVar (c + 1))
    (N₂ : t.NoVar (c + 2)) :
    ((((t.inst (c + 1) unit).inst (c + 1) unit).shift (c + 2)).inst c (var (c + 1))
      |>.shift (c + 2) |>.shift (c + 2) |>.inst c u) = t.inst (c + 3) u := by
  rw [Term.swap_reindex', (N₂.inst_unit_le le_rfl).shift_inst_unit, N₁.shift_inst_unit]

/-- The reindexing of the branches `right` and `both`. -/
theorem Term.keep_reindex_right {t : Term} {c : Nat} (N₁ : t.NoVar (c + 1))
    (N₂ : t.NoVar (c + 2)) (N₃ : t.NoVar (c + 3)) :
    (((t.inst (c + 1) unit).inst (c + 1) unit).inst (c + 1) unit
      |>.shift (c + 1) |>.shift (c + 1) |>.shift (c + 1) |>.shift (c + 1) |>.inst c (var c)) = t := by
  rw [Term.shift_inst_var, ((N₃.inst_unit_le (by omega)).inst_unit_le le_rfl).shift_inst_unit,
    (N₂.inst_unit_le le_rfl).shift_inst_unit, N₁.shift_inst_unit]

theorem Term.keep_reindex_right' {t : Term} {c : Nat} {u : Term} (N₁ : t.NoVar (c + 1))
    (N₂ : t.NoVar (c + 2)) (N₃ : t.NoVar (c + 3)) :
    (((t.inst (c + 1) unit).inst (c + 1) unit).inst (c + 1) unit
      |>.shift (c + 1) |>.shift (c + 1) |>.shift (c + 1) |>.inst c (var c)) = t.inst (c + 3) u := by
  rw [Term.shift_inst_var, ((N₃.inst_unit_le (by omega)).inst_unit_le le_rfl).shift_inst_unit,
    (N₂.inst_unit_le le_rfl).shift_inst_unit, N₁.inst_succ N₂ (u' := unit), N₂.inst_succ N₃]

theorem Term.keep_reindex_both {t : Term} {c : Nat} (N₁ : t.NoVar (c + 1))
    (N₂ : t.NoVar (c + 2)) :
    ((t.inst (c + 1) unit).inst (c + 1) unit
      |>.shift (c + 1) |>.shift (c + 1) |>.shift (c + 1) |>.inst c (var c)) = t := by
  rw [Term.shift_inst_var, (N₂.inst_unit_le le_rfl).shift_inst_unit, N₁.shift_inst_unit]

theorem Term.keep_reindex_both' {t : Term} {c : Nat} {u : Term} (N₁ : t.NoVar (c + 1))
    (N₂ : t.NoVar (c + 2)) :
    ((t.inst (c + 1) unit).inst (c + 1) unit
      |>.shift (c + 1) |>.shift (c + 1) |>.inst c (var c)) = t.inst (c + 2) u := by
  rw [Term.shift_inst_var, (N₂.inst_unit_le le_rfl).shift_inst_unit, N₁.inst_succ N₂]

namespace Equality

----------------------------------------------------------------------
-- The rule `keepS` for continuations given by functions            --
----------------------------------------------------------------------

/-! A continuation that uses `y` in its branch `left` is one that does not, composed with
`mapLeft` of a function of the payload and `y`; `keepS` then replaces `y`, and `tail_sig`
the stored tail `t` by `tail (e :: t)`. -/

/-- **Keep for a signal** (`EqJ.keepS`) for the variables of a context, for calculations. -/
theorem keepSig {C : Typ} (hA : A.Closed) (hB : B.Closed) (hC : C.Closed) :
    [f : B ⟶ A.sig ⟶ C, u : Ⓔ B, x : A, z : Ⓔ A.sig] ⊢[Δ]
      (λ y . mapLeft (λ a . f a y) ▹ select u (tail y)) (x :: z)
      ≗ mapLeft (λ a . f a (x :: z)) ▹ select u z ⦂ Ⓔ ((C ⨁ A.sig) ⨁ (B ⨂ A.sig)) :=
  EqJ.keepS hA hB hC (.var rfl) (.var rfl) (.var rfl) (.var rfl)

/-- **`keepS` for a continuation given by functions of the pattern variables**, `g x y`,
`r z` and `q p`. -/
theorem keepS_fn {D : Typ} (hA : A.Closed) (hB : B.Closed) (hD : D.Closed) :
    [g : B ⟶ A.sig ⟶ D, r : A.sig ⟶ D, q : (B ⨂ A.sig) ⟶ D,
      f : 𝟭 ⟶ Ⓔ B, e : A, t : Ⓔ A.sig] ⊢[Δ]
      (λ c . (λ w . case w of in1 v . (case v of in1 x . g x c | in2 z . r z) | in2 p . q p)
              ▹ select (f unit) (tail c)) (e :: t)
      ≗ ((λ w . case w of in1 v . (case v of in1 x . g x (e :: t) | in2 z . r z)
                | in2 p . q p) ▹ select (f unit) (tail (e :: t))) ⦂ Ⓔ D := by
  eq_calc g r q f e t ⊢ with
      kk := λ w . case w of in1 v . (case v of in1 d . d | in2 z . r z) | in2 p . q p
      (λ c . (λ w . case w of in1 v . (case v of in1 x . g x c | in2 z . r z) | in2 p . q p)
              ▹ select (f unit) (tail c)) (e :: t)
    = { case_beta }
      (λ c . (λ w . case w of in1 v . (case v of
              in1 x . (case in1 (g x c) of in1 d . d | in2 z . r z)
            | in2 z . (case in2 z of in1 d . d | in2 z . r z))
          | in2 p . q p) ▹ select (f unit) (tail c)) (e :: t)
    = { case_beta }
      (λ c . (λ w . case w of in1 v . (case v of
              in1 x . (case left (g x c) of
                  in1 v' . (case v' of in1 d . d | in2 z . r z) | in2 p . q p)
            | in2 z . (case right z of
                  in1 v' . (case v' of in1 d . d | in2 z . r z) | in2 p . q p))
          | in2 p . (case in2 p of
                  in1 v' . (case v' of in1 d . d | in2 z . r z) | in2 p . q p))
          ▹ select (f unit) (tail c)) (e :: t)
    = { beta }
      (λ c . (λ w . case w of in1 v . (case v of
              in1 x . kk (left (g x c))
            | in2 z . kk (right z))
          | in2 p . kk (in2 p)) ▹ select (f unit) (tail c)) (e :: t)
    = { sum_eta }
      (λ c . (λ w . case w of
            in1 v . kk (case v of in1 x . left (g x c) | in2 z . right z)
          | in2 p . kk (in2 p)) ▹ select (f unit) (tail c)) (e :: t)
    = { case_beta }
      (λ c . (λ w . case w of
            in1 v . kk (case in1 v of in1 v . (case v of in1 x . left (g x c) | in2 z . right z)
                                   | in2 p . in2 p)
          | in2 p . kk (case in2 p of in1 v . (case v of in1 x . left (g x c) | in2 z . right z)
                                   | in2 p . in2 p)) ▹ select (f unit) (tail c)) (e :: t)
    = { beta }
      (λ c . (λ w . case w of
            in1 v . kk ((λ w . case w of in1 v . (case v of in1 x . left (g x c) | in2 z . right z)
                                        | in2 p . in2 p) (in1 v))
          | in2 p . kk ((λ w . case w of in1 v . (case v of in1 x . left (g x c) | in2 z . right z)
                                        | in2 p . in2 p) (in2 p))) ▹ select (f unit) (tail c)) (e :: t)
    = { sum_eta }
      (λ c . (λ w . kk ((λ w . case w of in1 v . (case v of in1 x . left (g x c) | in2 z . right z)
                                      | in2 p . in2 p) w)) ▹ select (f unit) (tail c)) (e :: t)
    = { unfold comp }
      (λ c . (comp kk (λ w . case w of in1 v . (case v of in1 x . left (g x c) | in2 z . right z)
                                      | in2 p . in2 p)) ▹ select (f unit) (tail c)) (e :: t)
    = { fmapE_comp }
      (λ c . kk ▹ ((λ w . case w of in1 v . (case v of in1 x . left (g x c) | in2 z . right z)
                                      | in2 p . in2 p) ▹ select (f unit) (tail c))) (e :: t)
    = { unfold mapLeft }
      (λ c . kk ▹ (mapLeft (λ a . g a c) ▹ select (f unit) (tail c))) (e :: t)
    = { arg_letIn }
      kk ▹ ((λ c . mapLeft (λ a . g a c) ▹ select (f unit) (tail c)) (e :: t))
    = { unfold fmapE }
      delay kk ⧁ ((λ c . mapLeft (λ a . g a c) ▹ select (f unit) (tail c)) (e :: t))
    ≗ { keepSig }
      delay kk ⧁ (mapLeft (λ a . g a (e :: t)) ▹ select (f unit) t)
    = { unfold fmapE }
      delay kk ⧁ (delay (mapLeft (λ a . g a (e :: t))) ⧁ select (f unit) t)
    ≗ { tail_sig }
      delay kk ⧁ (delay (mapLeft (λ a . g a (e :: t))) ⧁ select (f unit) (tail (e :: t)))
    = { unfold fmapE }
      kk ▹ (mapLeft (λ a . g a (e :: t)) ▹ select (f unit) (tail (e :: t)))
    = { unfold mapLeft }
      kk ▹ ((λ w . case w of in1 v . (case v of in1 x . left (g x (e :: t)) | in2 z . right z)
                                      | in2 p . in2 p) ▹ select (f unit) (tail (e :: t)))
    = { fmapE_comp }
      ((comp kk (λ w . case w of in1 v . (case v of in1 x . left (g x (e :: t)) | in2 z . right z)
                                      | in2 p . in2 p)) ▹ select (f unit) (tail (e :: t)))
    = { unfold comp }
      ((λ w . kk ((λ w . case w of in1 v . (case v of in1 x . left (g x (e :: t)) | in2 z . right z)
                                      | in2 p . in2 p) w)) ▹ select (f unit) (tail (e :: t)))
    = { sum_eta }
      ((λ w . case w of
            in1 v . kk ((λ w . case w of in1 v . (case v of in1 x . left (g x (e :: t)) | in2 z . right z)
                                        | in2 p . in2 p) (in1 v))
          | in2 p . kk ((λ w . case w of in1 v . (case v of in1 x . left (g x (e :: t)) | in2 z . right z)
                                        | in2 p . in2 p) (in2 p))) ▹ select (f unit) (tail (e :: t)))
    = { beta }
      ((λ w . case w of
            in1 v . kk (case in1 v of in1 v . (case v of in1 x . left (g x (e :: t)) | in2 z . right z)
                                   | in2 p . in2 p)
          | in2 p . kk (case in2 p of in1 v . (case v of in1 x . left (g x (e :: t)) | in2 z . right z)
                                   | in2 p . in2 p)) ▹ select (f unit) (tail (e :: t)))
    = { case_beta }
      ((λ w . case w of
            in1 v . kk (case v of in1 x . left (g x (e :: t)) | in2 z . right z)
          | in2 p . kk (in2 p)) ▹ select (f unit) (tail (e :: t)))
    = { sum_eta }
      ((λ w . case w of in1 v . (case v of
              in1 x . kk (left (g x (e :: t)))
            | in2 z . kk (right z))
          | in2 p . kk (in2 p)) ▹ select (f unit) (tail (e :: t)))
    = { beta }
      ((λ w . case w of in1 v . (case v of
              in1 x . (case left (g x (e :: t)) of
                  in1 v' . (case v' of in1 d . d | in2 z . r z) | in2 p . q p)
            | in2 z . (case right z of
                  in1 v' . (case v' of in1 d . d | in2 z . r z) | in2 p . q p))
          | in2 p . (case in2 p of
                  in1 v' . (case v' of in1 d . d | in2 z . r z) | in2 p . q p))
          ▹ select (f unit) (tail (e :: t)))
    = { case_beta }
      ((λ w . case w of in1 v . (case v of
              in1 x . (case in1 (g x (e :: t)) of in1 d . d | in2 z . r z)
            | in2 z . (case in2 z of in1 d . d | in2 z . r z))
          | in2 p . q p) ▹ select (f unit) (tail (e :: t)))
    = { case_beta }
      ((λ w . case w of in1 v . (case v of in1 x . g x (e :: t) | in2 z . r z)
                | in2 p . q p) ▹ select (f unit) (tail (e :: t)))


/-- **`keepS_fn` with the kept signal in the first argument of `select`**, via
`select_comm_fmapE`. -/
theorem keepS_fnL {D : Typ} (hA : A.Closed) (hB : B.Closed) (hD : D.Closed) :
    [g : B ⟶ A.sig ⟶ D, r : A.sig ⟶ D, q : (A.sig ⨂ B) ⟶ D,
      f : 𝟭 ⟶ Ⓔ B, e : A, t : Ⓔ A.sig] ⊢[Δ]
      (λ c . (λ w . case w of in1 v . (case v of in1 z . r z | in2 x . g x c) | in2 p . q p)
              ▹ select (tail c) (f unit)) (e :: t)
      ≗ ((λ w . case w of in1 v . (case v of in1 z . r z | in2 x . g x (e :: t))
                | in2 p . q p) ▹ select (tail (e :: t)) (f unit)) ⦂ Ⓔ D := by
  eq_calc g r q f e t ⊢ with
      swap := λ y . case y of in1 e . in1 (case e of in1 x . in2 x | in2 x . in1 x) | in2 p . both (pr2 p) (pr1 p)
      (λ c . (λ w . case w of in1 v . (case v of in1 z . r z | in2 x . g x c) | in2 p . q p)
              ▹ select (tail c) (f unit)) (e :: t)
    = { select_comm_fmapE }
      (λ c . (λ w . case w of in1 v . (case v of in1 z . r z | in2 x . g x c) | in2 p . q p)
              ▹ (swap ▹ select (f unit) (tail c))) (e :: t)
    = { fmapE_comp }
      (λ c . comp (λ w . case w of in1 v . (case v of in1 z . r z | in2 x . g x c) | in2 p . q p)
              swap ▹ select (f unit) (tail c)) (e :: t)
    = { unfold comp }
      (λ c . (λ w . (λ w . case w of in1 v . (case v of in1 z . r z | in2 x . g x c) | in2 p . q p)
              (swap w)) ▹ select (f unit) (tail c)) (e :: t)
    = { sum_eta }
      (λ c . (λ w . case w of
            in1 u . (case (case u of in1 x . in2 x | in2 x . in1 x) of in1 z . r z | in2 x . g x c)
          | in2 p . q (pr2 p, pr1 p)) ▹ select (f unit) (tail c)) (e :: t)
    = { sum_eta }
      (λ c . (λ w . case w of
            left x . g x c
          | right z . r z
          | both a b . q (b, a)) ▹ select (f unit) (tail c)) (e :: t)
    = { beta }
      (λ c . (λ w . case w of
            in1 u . (case u of in1 x . g x c | in2 z . r z)
          | in2 p . (λ p . q (pr2 p, pr1 p)) p) ▹ select (f unit) (tail c)) (e :: t)
    ≗ { keepS_fn }
      ((λ w . case w of
            in1 u . (case u of in1 x . g x (e :: t) | in2 z . r z)
          | in2 p . (λ p . q (pr2 p, pr1 p)) p) ▹ select (f unit) (tail (e :: t)))
    = { beta }
      ((λ w . case w of
            left x . g x (e :: t)
          | right z . r z
          | both a b . q (b, a)) ▹ select (f unit) (tail (e :: t)))
    = { sum_eta }
      ((λ w . case w of
            in1 u . (case (case u of in1 x . in2 x | in2 x . in1 x) of in1 z . r z | in2 x . g x (e :: t))
          | in2 p . q (pr2 p, pr1 p)) ▹ select (f unit) (tail (e :: t)))
    = { sum_eta }
      ((λ w . (λ w . case w of in1 v . (case v of in1 z . r z | in2 x . g x (e :: t)) | in2 p . q p)
              (swap w)) ▹ select (f unit) (tail (e :: t)))
    = { unfold comp }
      (comp (λ w . case w of in1 v . (case v of in1 z . r z | in2 x . g x (e :: t)) | in2 p . q p)
              swap ▹ select (f unit) (tail (e :: t)))
    = { fmapE_comp }
      ((λ w . case w of in1 v . (case v of in1 z . r z | in2 x . g x (e :: t)) | in2 p . q p)
              ▹ (swap ▹ select (f unit) (tail (e :: t))))
    = { select_comm_fmapE }
      ((λ w . case w of in1 v . (case v of in1 z . r z | in2 x . g x (e :: t)) | in2 p . q p)
              ▹ select (tail (e :: t)) (f unit))

----------------------------------------------------------------------
-- The rule `keep`, from `keepS`                                    --
----------------------------------------------------------------------

/-! `keep` (β at `tail (s :: t)`, under ownership) is no rule: the `Ⓔ`-value is `tail c` of
the kept signal `c := s :: t`, so it follows from `keepS`. -/

/-- **`keep` for a continuation given by functions of the pattern variables**, from
`keepS_fn`. -/
theorem keep_fn {D : Typ} (hA : A.Closed) (hB : B.Closed) (hD : D.Closed) :
    [g : B ⟶ Ⓔ A.sig ⟶ D, r : A.sig ⟶ D, q : (B ⨂ A.sig) ⟶ D,
      f : 𝟭 ⟶ Ⓔ B, e : A, t : Ⓔ A.sig] ⊢[Δ]
      (λ y . (λ w . case w of in1 v . (case v of in1 x . g x y | in2 z . r z) | in2 p . q p)
              ▹ select (f unit) y) (tail (e :: t))
      ≗ ((λ w . case w of in1 v . (case v of in1 x . g x (tail (e :: t)) | in2 z . r z)
                | in2 p . q p) ▹ select (f unit) (tail (e :: t))) ⦂ Ⓔ D := by
  eq_calc g r q f e t ⊢
      (λ y . (λ w . case w of in1 v . (case v of in1 x . g x y | in2 z . r z) | in2 p . q p)
              ▹ select (f unit) y) (tail (e :: t))
    = { beta }
      (λ c . (λ y . (λ w . case w of in1 v . (case v of in1 x . g x y | in2 z . r z) | in2 p . q p)
              ▹ select (f unit) y) (tail c)) (e :: t)
    = { beta }
      (λ c . (λ w . case w of in1 v . (case v of in1 x . g x (tail c) | in2 z . r z) | in2 p . q p)
              ▹ select (f unit) (tail c)) (e :: t)
    = { beta }
      (λ c . (λ w . case w of in1 v . (case v of in1 x . (λ x' c' . g x' (tail c')) x c | in2 z . r z)
                | in2 p . q p) ▹ select (f unit) (tail c)) (e :: t)
    ≗ { keepS_fn }
      (λ w . case w of in1 v . (case v of in1 x . (λ x' c' . g x' (tail c')) x (e :: t) | in2 z . r z)
                | in2 p . q p) ▹ select (f unit) (tail (e :: t))
    = { beta }
      (λ w . case w of in1 v . (case v of in1 x . g x (tail (e :: t)) | in2 z . r z)
                | in2 p . q p) ▹ select (f unit) (tail (e :: t))

/-- Weakening past several types at one position. -/
private lemma shifts {H Δ Γ₁ Γ A} {t : Term} : ∀ (Bs : List Typ),
    (Γ₁ ++ Γ) ⊢[Δ, H] t ⦂ A →
      (Γ₁ ++ (Bs ++ Γ)) ⊢[Δ, H] (·.shift Γ₁.length)^[Bs.length] t ⦂ A
  | [], T => T
  | _ :: Bs, T => by
      rw [List.length_cons, Function.iterate_succ_apply']
      exact HasType.shift (shifts Bs T)

/-- β at the variable `x₀`, its result given by an equation. -/
private theorem beta_x₀ {Δ Γ X B b b'} : X.Closed → (X :: X :: Γ) ⊢[Δ] b ⦂ B → b.inst 0 x₀ = b' →
    (X :: Γ) ⊢[Δ] app (lam b) x₀ = b' ⦂ B :=
  fun hX T e => e ▸ EqJ.beta_stable hX T (.var rfl) .var

/-- **`keep` for any continuation that uses `y` at most once, and now, in its branch `left`**
only, for stable `s` and `t` (at most once: `y` allocates where it is used). From `keep_fn` at
the branches as functions of their pattern variables. -/
theorem keep_cont {D : Typ} {a s t m r q : Term} (hA : A.Closed) (hB : B.Closed) (hD : D.Closed)
    (Ts : Γ ⊢[Δ] s ⦂ A) (Tt : Γ ⊢[Δ] t ⦂ Ⓔ (.sig A)) (Ss : s.Stable 0) (St : t.Stable 0)
    (Ta : (Ⓔ (.sig A) :: Γ) ⊢[Δ] a ⦂ Ⓔ B)
    (Tm : (B :: (B ⨁ .sig A) :: ((B ⨁ .sig A) ⨁ (B ⨂ .sig A)) :: Ⓔ (.sig A) :: Γ) ⊢[Δ]
      m ⦂ D)
    (Tr : (.sig A :: (B ⨁ .sig A) :: ((B ⨁ .sig A) ⨁ (B ⨂ .sig A)) :: Ⓔ (.sig A) :: Γ) ⊢[Δ]
      r ⦂ D)
    (Tq : ((B ⨂ .sig A) :: ((B ⨁ .sig A) ⨁ (B ⨂ .sig A)) :: Ⓔ (.sig A) :: Γ) ⊢[Δ] q ⦂ D)
    (Va : a.NoVar 0) (Vm : m.Affine 3) (Vm₁ : m.NoVar 1) (Vm₂ : m.NoVar 2) (Vr₁ : r.NoVar 1)
    (Vr₂ : r.NoVar 2) (Vr₃ : r.NoVar 3) (Vq₁ : q.NoVar 1) (Vq₂ : q.NoVar 2) :
    Γ ⊢[Δ] app (lam (app (app fmapE (lam (Term.case x₀ (Term.case x₀ m r) q)))
        (select a x₀))) (tail (sig A s t))
      ≗ (app (app fmapE (lam (Term.case x₀ (Term.case x₀ m r) q)))
        (select a x₀)).inst 0 (tail (sig A s t)) ⦂ Ⓔ D := by
  have hSA : (Typ.sig A).Closed := .sig hA
  have hY : (Ⓔ (Typ.sig A)).Closed := .delayE hSA
  have hSel : ((B ⨁ .sig A) ⨁ (B ⨂ .sig A)).Closed := .sum (.sum hB hSA) (.prod hB hSA)
  have hSD : D.Closed := hD
  -- the branches without their unused variables (`m` with `x`, `y` swapped); `a` as a thunk
  have Tm₁ : (B :: Ⓔ (.sig A) :: Γ) ⊢[Δ] (m.inst 1 unit).inst 1 unit ⦂ D :=
    HasType.strengthen (Γ₁ := [B]) (HasType.strengthen (Γ₁ := [B]) Tm Vm₁)
      (Usage.le_of_eq_of_le (Term.usage_inst_unit_le le_rfl) Vm₂)
  have TM : (Ⓔ (.sig A) :: B :: Γ) ⊢[Δ] (((m.inst 1 unit).inst 1 unit).shift 2).inst 0 (var 1)
      ⦂ D :=
    HasType.inst (Γ₁ := []) (HasType.shift (Γ₁ := [B, Ⓔ (.sig A)]) (B := B) Tm₁) (.var rfl)
  have Tr₃ : (.sig A :: Γ) ⊢[Δ] ((r.inst 1 unit).inst 1 unit).inst 1 unit ⦂ D :=
    HasType.strengthen (Γ₁ := [.sig A]) (HasType.strengthen (Γ₁ := [.sig A])
      (HasType.strengthen (Γ₁ := [.sig A]) Tr Vr₁)
        (Usage.le_of_eq_of_le (Term.usage_inst_unit_le le_rfl) Vr₂))
      (Usage.le_of_eq_of_le ((Term.usage_inst_unit_le le_rfl).trans
        (Term.usage_inst_unit_le (by omega))) Vr₃)
  have Tq₂ : ((B ⨂ .sig A) :: Γ) ⊢[Δ] (q.inst 1 unit).inst 1 unit ⦂ D :=
    HasType.strengthen (Γ₁ := [B ⨂ .sig A]) (HasType.strengthen (Γ₁ := [B ⨂ .sig A]) Tq Vq₁)
      (Usage.le_of_eq_of_le (Term.usage_inst_unit_le le_rfl) Vq₂)
  have Ta₀ : Γ ⊢[Δ] a.inst 0 unit ⦂ Ⓔ B := HasType.strengthen (Γ₁ := []) Ta Va
  generalize hM : (((m.inst 1 unit).inst 1 unit).shift 2).inst 0 (var 1) = M at TM
  generalize hr₃ : ((r.inst 1 unit).inst 1 unit).inst 1 unit = r₃ at Tr₃
  generalize hq₂ : (q.inst 1 unit).inst 1 unit = q₂ at Tq₂
  generalize ha₀ : a.inst 0 unit = a₀ at Ta₀
  have hΓ₀ : Ctx.Closed [B ⟶ Ⓔ (.sig A) ⟶ D, .sig A ⟶ D, (B ⨂ .sig A) ⟶ D,
      𝟭 ⟶ Ⓔ B, A, Ⓔ (.sig A)] :=
    Ctx.Closed.cons (by solve_wf) (Ctx.Closed.cons (by solve_wf) (Ctx.Closed.cons (by solve_wf)
      (Ctx.Closed.cons (by solve_wf) (Ctx.Closed.cons hA (Ctx.Closed.cons (by solve_wf)
        Ctx.Closed.nil)))))
  -- the `λ`s are generalised while the substitution is normalised, keeping weakenings outside
  have TG : Γ ⊢[Δ] lam (lam M) ⦂ B ⟶ Ⓔ (.sig A) ⟶ D := .lam hB (.lam hY TM)
  have TR : Γ ⊢[Δ] lam r₃ ⦂ .sig A ⟶ D := .lam hSA Tr₃
  have TQ : Γ ⊢[Δ] lam q₂ ⦂ (B ⨂ .sig A) ⟶ D := .lam (.prod hB hSA) Tq₂
  have TF : Γ ⊢[Δ] lam (a₀.shift 0) ⦂ 𝟭 ⟶ Ⓔ B := .lam .unit Ta₀.shift0
  have PG : (lam (lam M)).Stable 0 := .lam0
  have PR : (lam r₃).Stable 0 := .lam0
  have PQ : (lam q₂).Stable 0 := .lam0
  have PF : (lam (a₀.shift 0)).Stable 0 := .lam0
  generalize hG : lam (lam M) = G at TG PG
  generalize hR : lam r₃ = R at TR PR
  generalize hQ : lam q₂ = Q at TQ PQ
  generalize hF : lam (a₀.shift 0) = F at TF PF
  have E₀ := EqJ.instantiate (Γ := Γ) (σ := [G, R, Q, F, s, t]) hΓ₀ (keep_fn hA hB hD)
    (.stable TG PG (.stable TR PR (.stable TQ PQ (.stable TF PF (.stable Ts Ss
      (.stable Tt St .nil))))))
  simp only [Term.substs_cons, Term.substs_nil, Term.inst, List.length_cons, List.length_nil,
    Term.shiftN_zero, Term.shift_shiftN, Term.inst_shiftN_le, Term.fmapE_inst, Nat.zero_add,
    Nat.reduceAdd, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceLeDiff, Nat.reduceSub, Nat.lt_irrefl,
    Nat.zero_lt_succ, Nat.succ_ne_zero, Nat.add_one_sub_one, ite_true, ite_false] at E₀
  subst hG hR hQ hF
  simp only [Term.shiftN, Term.shift] at E₀
  simp only [Term.inst, Term.shift, Term.fmapE_inst, Nat.lt_irrefl, Nat.zero_lt_succ, ite_true,
    ite_false]
  have TfmapE : ∀ {Γ' : Ctx}, Γ' ⊢[Δ] Term.fmapE ⦂
      (((B ⨁ .sig A) ⨁ (B ⨂ .sig A)) ⟶ D) ⟶ Ⓔ ((B ⨁ .sig A) ⨁ (B ⨂ .sig A)) ⟶ Ⓔ D :=
    fun {Γ'} => HasType.fmapE hSel hSD
  have Ea : (Ⓔ (.sig A) :: Γ) ⊢[Δ] app (lam ((a₀.shift 0).shift 1)) unit = a ⦂ Ⓔ B := by
    have e : ((a₀.shift 0).shift 1).inst 0 unit = a := by
      rw [Term.NoVar.inst_shift_succ Term.noVar_shift, ← ha₀, Va.shift_inst_unit]
    simpa [e] using EqJ.beta_stable (Γ := Ⓔ (.sig A) :: Γ) .unit
      (HasType.shift (Γ₁ := [𝟭]) (B := Ⓔ (.sig A)) (Ta₀.shift0 (B := 𝟭))) .unit .unit
  have Ea' : Γ ⊢[Δ] app (lam (a₀.shift 0)) unit = a.inst 0 (tail (sig A s t)) ⦂ Ⓔ B := by
    rw [Va.inst_irrel (u' := unit), ha₀]
    simpa using EqJ.beta_stable .unit (Ta₀.shift0 (B := 𝟭)) .unit .unit
  have TT₃ : (B :: (B ⨁ .sig A) :: ((B ⨁ .sig A) ⨁ (B ⨂ .sig A)) :: Γ) ⊢[Δ]
      tail (sig A (((s.shift 0).shift 0).shift 0) (((t.shift 0).shift 0).shift 0)) ⦂ Ⓔ (.sig A) :=
    .tail (.sig Ts.shift0.shift0.shift0 Tt.shift0.shift0.shift0)
  -- left-hand side: the branches
  have TM₃ : (Ⓔ (.sig A) :: B :: (B ⨁ .sig A) :: ((B ⨁ .sig A) ⨁ (B ⨂ .sig A)) :: Ⓔ (.sig A) :: Γ)
      ⊢[Δ] ((M.shift 2).shift 2).shift 2 ⦂ D :=
    shifts (Γ₁ := [Ⓔ (.sig A), B]) [B ⨁ .sig A, (B ⨁ .sig A) ⨁ (B ⨂ .sig A), Ⓔ (.sig A)] TM
  have Em : (B :: (B ⨁ .sig A) :: ((B ⨁ .sig A) ⨁ (B ⨂ .sig A)) :: Ⓔ (.sig A) :: Γ) ⊢[Δ]
      app (app (lam (lam ((((M.shift 2).shift 2).shift 2).shift 2))) x₀) (var 3) = m ⦂ D := by
    have e₁ : (B :: (B ⨁ .sig A) :: ((B ⨁ .sig A) ⨁ (B ⨂ .sig A)) :: Ⓔ (.sig A) :: Γ) ⊢[Δ]
        app (lam (lam ((((M.shift 2).shift 2).shift 2).shift 2))) x₀
          = lam (((M.shift 2).shift 2).shift 2) ⦂ Ⓔ (.sig A) ⟶ D := by
      simpa [Term.inst, Term.shift] using
        EqJ.beta_stable hB (.lam hY (shifts (Γ₁ := [Ⓔ (.sig A), B]) [B] TM₃)) (.var (x := 0) rfl) .var
    have e₂ : (((M.shift 2).shift 2).shift 2).inst 0 (var 3) = m := by
      rw [← hM]
      simpa using Term.keep_reindex_left (c := 0) Vm₁ Vm₂
    exact (EqJ.app e₁ (.refl (.var rfl))).trans (e₂ ▸ EqJ.beta_stable hY TM₃ (.var rfl) .var)
  have Er : (.sig A :: (B ⨁ .sig A) :: ((B ⨁ .sig A) ⨁ (B ⨂ .sig A)) :: Ⓔ (.sig A) :: Γ) ⊢[Δ]
      app (lam ((((r₃.shift 1).shift 1).shift 1).shift 1)) x₀ = r ⦂ D :=
    beta_x₀ hSA (shifts (Γ₁ := [.sig A])
        [.sig A, B ⨁ .sig A, (B ⨁ .sig A) ⨁ (B ⨂ .sig A), Ⓔ (.sig A)] Tr₃)
      (by rw [← hr₃]; simpa using Term.keep_reindex_right (c := 0) Vr₁ Vr₂ Vr₃)
  have Eq' : ((B ⨂ .sig A) :: ((B ⨁ .sig A) ⨁ (B ⨂ .sig A)) :: Ⓔ (.sig A) :: Γ) ⊢[Δ]
      app (lam (((q₂.shift 1).shift 1).shift 1)) x₀ = q ⦂ D :=
    beta_x₀ (.prod hB hSA) (shifts (Γ₁ := [B ⨂ .sig A])
        [B ⨂ .sig A, (B ⨁ .sig A) ⨁ (B ⨂ .sig A), Ⓔ (.sig A)] Tq₂)
      (by rw [← hq₂]; simpa using Term.keep_reindex_both (c := 0) Vq₁ Vq₂)
  have EL : Γ ⊢[Δ] app (lam (app (app fmapE (lam (Term.case x₀ (Term.case x₀
          (app (app (lam (lam ((((M.shift 2).shift 2).shift 2).shift 2))) x₀) (var 3))
          (app (lam ((((r₃.shift 1).shift 1).shift 1).shift 1)) x₀))
          (app (lam (((q₂.shift 1).shift 1).shift 1)) x₀))))
        (select (app (lam ((a₀.shift 0).shift 1)) unit) x₀)))
        (tail (sig A s t))
      = app (lam (app (app fmapE (lam (Term.case x₀ (Term.case x₀ m r) q)))
        (select a x₀))) (tail (sig A s t)) ⦂ Ⓔ D :=
    .app (.lam hY (.app (.app (.refl TfmapE)
      (.lam hSel (.case (.sum hB hSA) (.prod hB hSA) (.refl (.var rfl))
        (.case hB hSA (.refl (.var rfl)) Em Er) Eq')))
      (.select hB hSA Ea (.refl (.var rfl)))))
      (.refl (.tail (.sig Ts Tt)))
  -- right-hand side: the branches
  have TM₂ : (Ⓔ (.sig A) :: B :: (B ⨁ .sig A) :: ((B ⨁ .sig A) ⨁ (B ⨂ .sig A)) :: Γ)
      ⊢[Δ] (M.shift 2).shift 2 ⦂ D :=
    shifts (Γ₁ := [Ⓔ (.sig A), B]) [B ⨁ .sig A, (B ⨁ .sig A) ⨁ (B ⨂ .sig A)] TM
  have VM : ((M.shift 2).shift 2).Affine 0 := by
    unfold Term.Affine
    rw [Term.usage_shift_gt (by omega), Term.usage_shift_gt (by omega), ← hM,
      Term.usage_swap, Term.usage_inst_unit_le le_rfl, Term.usage_inst_unit_le (by omega)]
    exact Vm
  have Em' : (B :: (B ⨁ .sig A) :: ((B ⨁ .sig A) ⨁ (B ⨂ .sig A)) :: Γ) ⊢[Δ]
      app (app (lam (lam (((M.shift 2).shift 2).shift 2))) x₀)
        (tail (sig A (((s.shift 0).shift 0).shift 0) (((t.shift 0).shift 0).shift 0)))
      = m.inst 3 (tail (sig A (((s.shift 0).shift 0).shift 0) (((t.shift 0).shift 0).shift 0)))
        ⦂ D := by
    have e₁ : (B :: (B ⨁ .sig A) :: ((B ⨁ .sig A) ⨁ (B ⨂ .sig A)) :: Γ) ⊢[Δ]
        app (lam (lam (((M.shift 2).shift 2).shift 2))) x₀
          = lam ((M.shift 2).shift 2) ⦂ Ⓔ (.sig A) ⟶ D := by
      simpa [Term.inst, Term.shift] using
        EqJ.beta_stable hB (.lam hY (shifts (Γ₁ := [Ⓔ (.sig A), B]) [B] TM₂)) (.var (x := 0) rfl) .var
    have e₂ : ((M.shift 2).shift 2).inst 0
        (tail (sig A (((s.shift 0).shift 0).shift 0) (((t.shift 0).shift 0).shift 0))) =
        m.inst 3 (tail (sig A (((s.shift 0).shift 0).shift 0) (((t.shift 0).shift 0).shift 0))) := by
      rw [← hM]
      simpa using Term.keep_reindex_left' (c := 0) Vm₁ Vm₂
    exact (EqJ.app e₁ (.refl TT₃)).trans (e₂ ▸ EqJ.beta_affine hY TM₂ TT₃ VM)
  have Er' : (.sig A :: (B ⨁ .sig A) :: ((B ⨁ .sig A) ⨁ (B ⨂ .sig A)) :: Γ) ⊢[Δ]
      app (lam (((r₃.shift 1).shift 1).shift 1)) x₀
        = r.inst 3 (tail (sig A (((s.shift 0).shift 0).shift 0) (((t.shift 0).shift 0).shift 0)))
        ⦂ D :=
    beta_x₀ hSA (shifts (Γ₁ := [.sig A]) [.sig A, B ⨁ .sig A, (B ⨁ .sig A) ⨁ (B ⨂ .sig A)] Tr₃)
      (by rw [← hr₃]; simpa using Term.keep_reindex_right' (c := 0) Vr₁ Vr₂ Vr₃)
  have Eq'' : ((B ⨂ .sig A) :: ((B ⨁ .sig A) ⨁ (B ⨂ .sig A)) :: Γ) ⊢[Δ]
      app (lam ((q₂.shift 1).shift 1)) x₀
        = q.inst 2 (tail (sig A ((s.shift 0).shift 0) ((t.shift 0).shift 0))) ⦂ D :=
    beta_x₀ (.prod hB hSA) (shifts (Γ₁ := [B ⨂ .sig A])
        [B ⨂ .sig A, (B ⨁ .sig A) ⨁ (B ⨂ .sig A)] Tq₂)
      (by rw [← hq₂]; simpa using Term.keep_reindex_both' (c := 0) Vq₁ Vq₂)
  have ER : Γ ⊢[Δ] app (app fmapE (lam (Term.case x₀ (Term.case x₀
          (app (app (lam (lam (((M.shift 2).shift 2).shift 2))) x₀)
            (tail (sig A (((s.shift 0).shift 0).shift 0) (((t.shift 0).shift 0).shift 0))))
          (app (lam (((r₃.shift 1).shift 1).shift 1)) x₀))
          (app (lam ((q₂.shift 1).shift 1)) x₀))))
        (select (app (lam (a₀.shift 0)) unit) (tail (sig A s t)))
      = app (app fmapE (lam (Term.case x₀ (Term.case x₀
          (m.inst 3 (tail (sig A (((s.shift 0).shift 0).shift 0) (((t.shift 0).shift 0).shift 0))))
          (r.inst 3 (tail (sig A (((s.shift 0).shift 0).shift 0) (((t.shift 0).shift 0).shift 0)))))
          (q.inst 2 (tail (sig A ((s.shift 0).shift 0) ((t.shift 0).shift 0)))))))
        (select (a.inst 0 (tail (sig A s t))) (tail (sig A s t))) ⦂ Ⓔ D :=
    .app (.app (.refl TfmapE)
      (.lam hSel (.case (.sum hB hSA) (.prod hB hSA) (.refl (.var rfl))
        (.case hB hSA (.refl (.var rfl)) Em' Er') Eq'')))
      (.select hB hSA Ea' (.refl (.tail (.sig Ts Tt))))
  exact ((EqJ.own_eq EL).sym.trans E₀).trans (.own_eq ER)


end Equality
