import Examples.Equations.Map

/-!
Laws for `interleave`, mostly by uniqueness of fixed points.

`swap`/`reassoc` are written out as `λ`s: `Term.swap`/`Term.reassoc` cost ≈ 40%
more. The laws at given terms (closed `F`/`G`, stable `e`, `f`) instantiate laws
at variables by tactics: `eq_calc` cannot substitute into an unknown term.
-/

open Term Typ EqCalc RizzoNotation

variable {Δ : ChanCtx}

/-- `interleave3 f g xs ys zs`: interleaves three `Ⓔ`-values, combining two
values that come together by `f` and three by `g`. -/
termdef Term.interleave3 (A : Typ) : Term :=
  fix r . λ f g xs ys zs .
    let cont = (λ r' x .
        case x of
          left (xhd :: xs') . xhd ::{A} (r' f g xs' ys zs)
        | right s . (case s of
            left (yhd :: ys') . yhd ::{A} (r' f g xs ys' zs)
          | right (zhd :: zs') . zhd ::{A} (r' f g xs ys zs')
          | both (yhd :: ys') (zhd :: zs') . (f yhd zhd) ::{A} (r' f g xs ys' zs'))
        | both (xhd :: xs') s . (case s of
            left (yhd :: ys') . (f xhd yhd) ::{A} (r' f g xs' ys' zs)
          | right (zhd :: zs') . (f xhd zhd) ::{A} (r' f g xs' ys zs')
          | both (yhd :: ys') (zhd :: zs') . (g xhd yhd zhd) ::{A} (r' f g xs' ys' zs')))
    in delay cont ⊛ r ⧁ select xs (select ys zs)

lemma HasType.interleave3 {Γ H} {A : Typ} :
    A.Closed →
    Γ ⊢[Δ, H] interleave3 A ⦂
      (A ⟶ A ⟶ A) ⟶ (A ⟶ A ⟶ A ⟶ A) ⟶ Ⓔ A.sig ⟶ Ⓔ A.sig ⟶ Ⓔ A.sig ⟶ Ⓔ A.sig := by
  intro hA
  unfold Term.interleave3; eq_tc

eq_atom Term.interleave3 using HasType.interleave3

/-- `interleaveMap g h xs ys`: interleaves two `Ⓔ`-values, applying `g` to a
value that comes alone and `h` to two that come together. -/
termdef Term.interleaveMap (B : Typ) : Term :=
  fix r . λ g h xs ys .
    let cont = (λ r' x .
        case x of
          left (xhd :: xs') . (g xhd) ::{B} (r' g h xs' ys)
        | right (yhd :: ys') . (g yhd) ::{B} (r' g h xs ys')
        | both (xhd :: xs') (yhd :: ys') . (h xhd yhd) ::{B} (r' g h xs' ys'))
    in delay cont ⊛ r ⧁ select xs ys

lemma HasType.interleaveMap {Γ H} {A B : Typ} :
    A.Closed → B.Closed →
    Γ ⊢[Δ, H] interleaveMap B ⦂
      (A ⟶ B) ⟶ (A ⟶ A ⟶ B) ⟶ Ⓔ A.sig ⟶ Ⓔ A.sig ⟶ Ⓔ B.sig := by
  intro hA hB
  unfold Term.interleaveMap; eq_tc

eq_atom Term.interleaveMap using HasType.interleaveMap

namespace Equality

/-- `interleave f never ys = ys`, by uniqueness of fixed points. -/
theorem interleave_neverL {A : Typ} : A.Closed →
    [f : A ⟶ A ⟶ A, ys : Ⓔ A.sig] ⊢[Δ] interleave f never ys = ys ⦂ Ⓔ A.sig := by
  intro hA
  fix_unique ih
  eq_calc f ys ⊢ with
      k := λ x . case x of
          left z . head z :: interleave {A} f (tail z) ys
        | right z . head z :: interleave {A} f never (tail z)
        | both a b . f (head a) (head b) :: interleave {A} f (tail a) (tail b)
      interleave f never ys
    = { unfold interleave fmapE, select_neverL_fmapE }
      k ▹ ((λ y . right y) ▹ ys)
    = { fmapE_comp }
      comp k (λ y . right y) ▹ ys
    = { unfold comp fmapE }
      delay (λ x . head x :: interleave f never (tail x)) ⧁ ys
    = { ih }
      delay (λ x . head x :: tail x) ⧁ ys
    = { sig_eta, unfold fmapE }
      (λ x . x) ▹ ys
    = { fmapE_id }
      ys

----------------------------------
-- The two `Ⓔ`-values swapped   --
----------------------------------

/-- `interleave f xs ys = interleave (λ x y . f y x) ys xs`, by uniqueness of fixed points. -/
theorem interleave_comm {A : Typ} : A.Closed →
    [f : A ⟶ A ⟶ A, xs : Ⓔ A.sig, ys : Ⓔ A.sig] ⊢[Δ]
      interleave f xs ys = interleave (λ x y . f y x) ys xs ⦂ Ⓔ A.sig := by
  intro hA
  fix_unique ih
  eq_calc f xs ys ⊢ with
      k := λ x . case x of
          left z . head z :: interleave {A} f (tail z) ys
        | right z . head z :: interleave {A} f xs (tail z)
        | both a b . f (head a) (head b) :: interleave {A} f (tail a) (tail b),
      swap := λ y . case y of in1 e . in1 (case e of in1 x . in2 x | in2 x . in1 x) | in2 p . both (pr2 p) (pr1 p)
      interleave f xs ys
    = { unfold interleave fmapE, select_comm_fmapE }
      k ▹ (swap ▹ select ys xs)
    = { fmapE_comp }
      comp k swap ▹ select ys xs
    = { unfold comp fmapE, sum_eta3 }
      delay (λ w . case w of
          left x . head x :: interleave f xs (tail x)
        | right x . head x :: interleave f (tail x) ys
        | both a b . f (head b) (head a) :: interleave f (tail b) (tail a))
        ⧁ select ys xs
    = { ih }
      delay (λ w . case w of
          left x . head x :: interleave (λ x y . f y x) (tail x) xs
        | right x . head x :: interleave (λ x y . f y x) ys (tail x)
        | both a b . f (head b) (head a)
            :: interleave (λ x y . f y x) (tail a) (tail b)) ⧁ select ys xs
    = { unfold interleave }
      interleave (λ x y . f y x) ys xs

/-- `interleave f xs never = xs`. -/
theorem interleave_neverR {A : Typ} : A.Closed →
    [f : A ⟶ A ⟶ A, xs : Ⓔ A.sig] ⊢[Δ] interleave f xs never = xs ⦂ Ⓔ A.sig := by
  intro hA
  eq_calc f xs ⊢
      interleave f xs never
    = { interleave_comm }
      interleave (λ x y . f y x) never xs
    = { interleave_neverL }
      xs

----------------------------------------------------
-- The next update of a signal, with itself       --
----------------------------------------------------

/-- `interleave f (tail xs) (tail xs) = map (λ x . f x x) ▹ tail xs`, by uniqueness of
fixed points. Fails for an `Ⓔ`-value `xs` in place of `tail xs`, whose two advances
may allocate (`interleaveSelf_not_derivable`). -/
theorem interleave_self_tail {A : Typ} : A.Closed →
    [f : A ⟶ A ⟶ A, xs : A.sig] ⊢[Δ]
      interleave f (tail xs) (tail xs) = map (λ x . f x x) ▹ tail xs ⦂ Ⓔ A.sig := by
  intro hA
  fix_unique ih
  eq_calc f xs ⊢ with
      k := λ x . case x of
          left z . head z :: interleave {A} f (tail z) (tail xs)
        | right z . head z :: interleave {A} f (tail xs) (tail z)
        | both a b . f (head a) (head b) :: interleave {A} f (tail a) (tail b)
      interleave f (tail xs) (tail xs)
    = { unfold interleave fmapE, select_diag_tail_fmapE }
      k ▹ ((λ x . both x x) ▹ tail xs)
    = { fmapE_comp }
      comp k (λ x . both x x) ▹ tail xs
    = { unfold comp fmapE }
      delay (λ w . f (head w) (head w) :: interleave f (tail w) (tail w)) ⧁ tail xs
    = { ih }
      delay (λ w . f (head w) (head w) :: (map (λ x . f x x) ▹ tail w)) ⧁ tail xs
    = { unfold fmapE map }
      map (λ x . f x x) ▹ tail xs

/-- `map (λ x . (λ x _ . x) x x) ▹ e = e`. -/
theorem map_fst_diag_var {A : Typ} : A.Closed →
    [e : Ⓔ A.sig] ⊢[Δ] map {A} (λ x . (λ x y . x) x x) ▹ e = e ⦂ Ⓔ A.sig := by
  intro hA
  eq_calc e ⊢
      map (λ x . (λ x y . x) x x) ▹ e
    = { beta, map_id }
      (λ x . x) ▹ e
    = { fmapE_id }
      e

/-- `interleave (λ x _ . x) (tail xs) (tail xs) = tail xs`. Fails for an
`Ⓔ`-value `xs` in place of `tail xs` (`interleaveIdem_not_derivable`). -/
theorem interleave_idem_tail {A : Typ} : A.Closed →
    [xs : A.sig] ⊢[Δ] interleave (λ x y . x) (tail xs) (tail xs) = tail xs ⦂ Ⓔ A.sig := by
  intro hA
  eq_calc xs ⊢
      interleave (λ x y . x) (tail xs) (tail xs)
    = { interleave_self_tail }
      map (λ x . (λ x y . x) x x) ▹ tail xs
    = { map_fst_diag_var }
      tail xs

----------------------------------------------------
-- `Ⓔ`-values whose two advances agree            --
----------------------------------------------------

/-- `interleave f e e` unfolded, as a function applied to `select e e`. -/
theorem interleave_diag_unfold {A : Typ} (hA : A.Closed) :
    [e : Ⓔ A.sig, f : A ⟶ A ⟶ A] ⊢[Δ]
      interleave {A} f e e = (λ Z . delay (λ x . case x of
          left z . head z :: interleave {A} f (tail z) e
        | right z . head z :: interleave {A} f e (tail z)
        | both a b . f (head a) (head b) :: interleave {A} f (tail a) (tail b))
        ⧁ Z) (select e e) ⦂ Ⓔ A.sig := by
  eq_calc e f ⊢ with
      k := λ x . case x of
          left z . head z :: interleave {A} f (tail z) e
        | right z . head z :: interleave {A} f e (tail z)
        | both a b . f (head a) (head b) :: interleave {A} f (tail a) (tail b)
      interleave f e e
    = { unfold interleave }
      (λ Z . delay k ⧁ Z) (select e e)

/-- That function applied to `(λ x . both x x) ▹ e` is `map (λ x . f x x) ▹ e`. -/
theorem interleave_diag_cont {A : Typ} (hA : A.Closed) :
    [e : Ⓔ A.sig, f : A ⟶ A ⟶ A] ⊢[Δ]
      (λ Z . delay (λ x . case x of
          left z . head z :: interleave {A} f (tail z) e
        | right z . head z :: interleave {A} f e (tail z)
        | both a b . f (head a) (head b) :: interleave {A} f (tail a) (tail b))
        ⧁ Z) ((λ x . both x x) ▹ e) = map {A} (λ x . f x x) ▹ e ⦂ Ⓔ A.sig := by
  eq_calc e f ⊢ with
      k := λ x . case x of
          left z . head z :: interleave {A} f (tail z) e
        | right z . head z :: interleave {A} f e (tail z)
        | both a b . f (head a) (head b) :: interleave {A} f (tail a) (tail b)
      (λ Z . delay k ⧁ Z) ((λ x . both x x) ▹ e)
    = { unfold fmapE }
      k ▹ ((λ x . both x x) ▹ e)
    = { fmapE_comp }
      comp k (λ x . both x x) ▹ e
    = { unfold comp fmapE, interleave_self_tail }
      delay (λ w . f (head w) (head w) :: (map (λ x . f x x) ▹ tail w)) ⧁ e
    = { unfold fmapE map }
      map (λ x . f x x) ▹ e

/-- `interleave f e e = map (λ x . f x x) ▹ e` for stable `f`, `e` with
`select e e = (λ x . both x x) ▹ e`; no induction needed. -/
theorem interleave_self_diag {Γ} {A : Typ} {f e : Term} : A.Closed →
    (Γ ⊢[Δ] f ⦂ A ⟶ A ⟶ A) → f.Stable 0 → (Γ ⊢[Δ] e ⦂ Ⓔ A.sig) → e.Stable 0 →
    (Γ ⊢[Δ] [rz| select ~e ~e] = [rz| (λ x . both x x) ▹ ~e]
      ⦂ Ⓔ ((A.sig ⨁ A.sig) ⨁ (A.sig ⨂ A.sig))) →
    Γ ⊢[Δ] [rz| interleave {A} ~f ~e ~e] = [rz| map {A} (λ x . ~(f.shift 0) x x) ▹ ~e]
      ⦂ Ⓔ A.sig := by
  intro hA Tf hf Te he hd
  have hΓ₀ : Ctx.Closed [Ⓔ A.sig, A ⟶ A ⟶ A] :=
    Ctx.Closed.cons (by solve_wf) (Ctx.Closed.cons (by solve_wf) Ctx.Closed.nil)
  have hσ : ∀ {l r : Term}, SubstOK Δ Γ [Ⓔ A.sig, A ⟶ A ⟶ A] [e, f] l r := fun {l r} =>
    SubstOK.stable Te he (SubstOK.stable Tf hf trivial)
  have hU := EqJ.instantiate hΓ₀ (interleave_diag_unfold (Δ := Δ) hA) hσ
  have hC := EqJ.instantiate hΓ₀ (interleave_diag_cont (Δ := Δ) hA) hσ
  have TK : [Ⓔ A.sig, A ⟶ A ⟶ A] ⊢[Δ] [rz| e f ⊢ λ Z . delay (λ x . case x of
          left z . head z ::{A} interleave {A} f (tail z) e
        | right z . head z ::{A} interleave {A} f e (tail z)
        | both a b . f (head a) (head b) ::{A} interleave {A} f (tail a) (tail b))
        ⧁ Z] ⦂ Ⓔ ((A.sig ⨁ A.sig) ⨁ (A.sig ⨂ A.sig)) ⟶ Ⓔ A.sig := by
    eq_tc
  have hK := EqJ.instantiate hΓ₀ (EqJ.refl TK) hσ
  simp only [substs_cons, inst, List.length_cons, List.length_nil, Nat.zero_add, shiftN_succ, shiftN_zero,
    interleave_inst, Nat.not_lt_zero, ↓reduceIte, Nat.succ_ne_self, Nat.sub_self, lt_self_iff_false, inst_shift,
    substs_nil, Nat.reduceAdd, Nat.zero_lt_succ, Nat.reduceLT, Nat.add_one_sub_one, Nat.lt_add_one, fmapE_inst,
    map_inst, Nat.lt_one_iff, reduceCtorEq] at hU hC hK
  obtain ⟨TC, -⟩ := hK.presupposition
  exact hU.trans ((EqJ.app (.refl TC) hd).trans hC)

/-- `interleave (λ x _ . x) e e = e` for stable `e` with
`select e e = (λ x . both x x) ▹ e`. -/
theorem interleave_idem_diag {Γ} {A : Typ} {e : Term} : A.Closed →
    (Γ ⊢[Δ] e ⦂ Ⓔ A.sig) → e.Stable 0 →
    (Γ ⊢[Δ] [rz| select ~e ~e] = [rz| (λ x . both x x) ▹ ~e]
      ⦂ Ⓔ ((A.sig ⨁ A.sig) ⨁ (A.sig ⨂ A.sig))) →
    Γ ⊢[Δ] [rz| interleave {A} (λ x y . x) ~e ~e] = e ⦂ Ⓔ A.sig := by
  intro hA Te he hd
  eq_calc ⊢
      interleave {A} (λ x y . x) ~e ~e
    = { interleave_self_diag (f := [rz| λ x y . x]) hA (.lam hA (.lam hA (.var rfl))) .lam0 Te he hd }
      map {A} (λ x . (λ x y . x) x x) ▹ ~e
    = { map_fst_diag_var }
      ~e

----------------------------------
-- A kept `Ⓔ`-value             --
----------------------------------

/-- `interleave f xs (tail (s :: t)) ≗ interleave f xs t`, by uniqueness of fixed points
with `keep_cont`. Only under ownership: as an equation it would give `tail (s :: t) = t` at
`xs := never` (`interleave_tailR_not_derivable`). -/
theorem interleave_keepR {A : Typ} : A.Closed →
    [f : A ⟶ A ⟶ A, xs : Ⓔ A.sig, s : A, t : Ⓔ A.sig] ⊢[Δ]
      interleave f xs (tail (s :: t)) ≗ interleave f xs t ⦂ Ⓔ A.sig := by
  intro hA
  fix_unique ih
  eq_calc f xs s t ⊢
      interleave f xs (tail (s :: t))
    = { unfold interleave fmapE }
      (λ y . (λ x . case x of
          left z . head z :: interleave f (tail z) y
        | right z . head z :: interleave f xs (tail z)
        | both a b . f (head a) (head b) :: interleave f (tail a) (tail b))
        ▹ select xs y) (tail (s :: t))
    ≗ { keep_cont }
      ((λ x . case x of
          left z . head z :: interleave f (tail z) (tail (s :: t))
        | right z . head z :: interleave f xs (tail z)
        | both a b . f (head a) (head b) :: interleave f (tail a) (tail b))
        ▹ select xs (tail (s :: t)))
    = { unfold fmapE }
      (delay (λ x . case x of
          left z . head z :: interleave f (tail z) (tail (s :: t))
        | right z . head z :: interleave f xs (tail z)
        | both a b . f (head a) (head b) :: interleave f (tail a) (tail b))
        ⧁ select xs (tail (s :: t)))
    = { ih }
      (delay (λ x . case x of
          left z . head z :: interleave f (tail z) t
        | right z . head z :: interleave f xs (tail z)
        | both a b . f (head a) (head b) :: interleave f (tail a) (tail b))
        ⧁ select xs (tail (s :: t)))
    ≗ { tail_sig }
      (delay (λ x . case x of
          left z . head z :: interleave f (tail z) t
        | right z . head z :: interleave f xs (tail z)
        | both a b . f (head a) (head b) :: interleave f (tail a) (tail b))
        ⧁ select xs t)
    = { unfold interleave }
      interleave f xs t

/-- `interleave f (tail (s :: t)) ys ≗ interleave f t ys`, from
`interleave_keepR` by `interleave_comm`. -/
theorem interleave_keepL {A : Typ} : A.Closed →
    [f : A ⟶ A ⟶ A, ys : Ⓔ A.sig, s : A, t : Ⓔ A.sig] ⊢[Δ]
      interleave f (tail (s :: t)) ys ≗ interleave f t ys ⦂ Ⓔ A.sig := by
  intro hA
  eq_calc f ys s t ⊢
      interleave f (tail (s :: t)) ys
    = { interleave_comm }
      interleave (λ x y . f y x) ys (tail (s :: t))
    ≗ { interleave_keepR }
      interleave (λ x y . f y x) ys t
    = { interleave_comm }
      interleave f t ys

----------------------------------
-- Associativity                --
----------------------------------

/-- The left-hand side of `interleaveR_as_interleave3`, unfolded into the
seven cases of `interleave3`. -/
theorem interleaveR_lhs {A : Typ} (hA : A.Closed) :
    [f : A ⟶ A ⟶ A, xs : Ⓔ A.sig, ys : Ⓔ A.sig, zs : Ⓔ A.sig] ⊢[Δ]
      interleave f xs (interleave f ys zs)
        = delay (λ w . case w of
              left a . head a :: interleave {A} f (tail a) (interleave {A} f ys zs)
            | right s . (case s of
                    left b . head b :: interleave {A} f xs (interleave {A} f (tail b) zs)
                  | right c . head c :: interleave {A} f xs (interleave {A} f ys (tail c))
                  | both x y . (λ c . c :: interleave {A} f xs (interleave {A} f (tail x) (tail y)))
                      (f (head x) (head y)))
            | both a s . (λ u . case u of
                  left b . f (head a) (head b) :: interleave {A} f (tail a) (interleave {A} f (tail b) zs)
                | right c . f (head a) (head c) :: interleave {A} f (tail a) (interleave {A} f ys (tail c))
                | both x y . (λ c . f (head a) c ::
                    interleave {A} f (tail a) (interleave {A} f (tail x) (tail y)))
                    (f (head x) (head y))) s)
            ⧁ select xs (select ys zs) ⦂ Ⓔ A.sig := by
  eq_calc f xs ys zs ⊢ with
      kyz := λ x . case x of
          left z . head z :: interleave {A} f (tail z) zs
        | right z . head z :: interleave {A} f ys (tail z)
        | both u v . f (head u) (head v) :: interleave {A} f (tail u) (tail v),
      Eyz := delay kyz ⧁ select ys zs,
      kL := λ x . case x of
          left z . head z :: interleave {A} f (tail z) Eyz
        | right z . head z :: interleave {A} f xs (tail z)
        | both a b . f (head a) (head b) :: interleave {A} f (tail a) (tail b),
      mL := λ y . case y of
          in1 e . in1 (case e of in1 a . in1 ((λ x . x) a) | in2 b . in2 (kyz b))
        | in2 p . both ((λ x . x) (pr1 p)) (kyz (pr2 p))
      interleave f xs (interleave f ys zs)
    = { unfold interleave }
      delay kL ⧁ select xs Eyz
    = { unfold fmapE, fmapE_id }
      kL ▹ select ((λ x . x) ▹ xs) (kyz ▹ select ys zs)
    = { select_fmapE }
      kL ▹ (sel (λ x . x) kyz ▹ select xs (select ys zs))
    = { unfold sel }
      kL ▹ (mL ▹ select xs (select ys zs))
    = { fmapE_comp }
      comp kL mL ▹ select xs (select ys zs)
    = { unfold comp fmapE, sum_eta }
      delay (λ w . case w of
          in1 e . kL (mL (in1 e))
        | in2 p . (λ u . (λ z . f (head (pr1 p)) (head z) :: interleave f (tail (pr1 p)) (tail z))
            (kyz u)) (pr2 p)) ⧁ select xs (select ys zs)
    = { sum_eta }
      delay (λ w . case w of
          left a . head a :: interleave f (tail a) Eyz
        | right s . (λ z . head z :: interleave f xs (tail z)) (kyz s)
        | both a s . (λ u . case u of
              in1 e . (λ z . f (head a) (head z) :: interleave f (tail a) (tail z))
                (kyz (in1 e))
            | in2 q . (λ c . f (head a) c ::
                interleave f (tail a) (tail (c :: interleave f (tail (pr1 q)) (tail (pr2 q)))))
                (f (head (pr1 q)) (head (pr2 q)))) s) ⧁ select xs (select ys zs)
    = { sum_eta3 }
      delay (λ w . case w of
          left a . head a :: interleave f (tail a) Eyz
        | right s . (case s of
                left b . head b :: interleave f xs (tail (head b :: interleave f (tail b) zs))
              | right c . head c :: interleave f xs (tail (head c :: interleave f ys (tail c)))
              | both x y . (λ c . c :: interleave f xs (tail (c ::
                  interleave f (tail x) (tail y)))) (f (head x) (head y)))
        | both a s . (λ u . case u of
              left b . f (head a) (head b) ::
                    interleave f (tail a) (tail (head b :: interleave f (tail b) zs))
            | right c . f (head a) (head c) ::
                    interleave f (tail a) (tail (head c :: interleave f ys (tail c)))
            | both x y . (λ c . f (head a) c ::
                interleave f (tail a) (tail (c :: interleave f (tail x) (tail y))))
                (f (head x) (head y))) s) ⧁ select xs (select ys zs)
    = { interleave_keepR, unfold interleave }
      delay (λ w . case w of
          left a . head a :: interleave f (tail a) (interleave f ys zs)
        | right s . (case s of
                left b . head b :: interleave f xs (interleave f (tail b) zs)
              | right c . head c :: interleave f xs (interleave f ys (tail c))
              | both x y . (λ c . c :: interleave f xs (interleave f (tail x) (tail y)))
                  (f (head x) (head y)))
        | both a s . (λ u . case u of
              left b . f (head a) (head b) :: interleave f (tail a) (interleave f (tail b) zs)
            | right c . f (head a) (head c) :: interleave f (tail a) (interleave f ys (tail c))
            | both x y . (λ c . f (head a) c ::
                interleave f (tail a) (interleave f (tail x) (tail y)))
                (f (head x) (head y))) s)
        ⧁ select xs (select ys zs)

/-- `interleave f xs (interleave f ys zs) = interleave3 f (λ x y z . f x (f y z)) xs ys zs`,
by uniqueness of fixed points. -/
theorem interleaveR_as_interleave3 {A : Typ} : A.Closed →
    [f : A ⟶ A ⟶ A, xs : Ⓔ A.sig, ys : Ⓔ A.sig, zs : Ⓔ A.sig] ⊢[Δ]
      interleave f xs (interleave f ys zs)
        = interleave3 f (λ x y z . f x (f y z)) xs ys zs ⦂ Ⓔ A.sig := by
  intro hA
  fix_unique ih
  eq_calc f xs ys zs ⊢ with
      gR := λ x y z . f x (f y z)
      interleave f xs (interleave f ys zs)
    = { interleaveR_lhs }
      delay (λ w . case w of
          left a . head a :: interleave f (tail a) (interleave f ys zs)
        | right s . (case s of
                left b . head b :: interleave f xs (interleave f (tail b) zs)
              | right c . head c :: interleave f xs (interleave f ys (tail c))
              | both u v . (λ c . c :: interleave f xs (interleave f (tail u) (tail v)))
                  (f (head u) (head v)))
        | both a s . (λ u . case u of
              left b . f (head a) (head b) :: interleave f (tail a) (interleave f (tail b) zs)
            | right c . f (head a) (head c) :: interleave f (tail a) (interleave f ys (tail c))
            | both x y . (λ c . f (head a) c ::
                interleave f (tail a) (interleave f (tail x) (tail y)))
                (f (head x) (head y))) s)
        ⧁ select xs (select ys zs)
    = { ih }
      delay (λ w . case w of
          left a . head a :: interleave3 f gR (tail a) ys zs
        | right s . (case s of
                left b . head b :: interleave3 f gR xs (tail b) zs
              | right c . head c :: interleave3 f gR xs ys (tail c)
              | both x y . (λ c . c :: interleave3 f gR xs (tail x) (tail y))
                  (f (head x) (head y)))
        | both a s . (λ u . case u of
              left b . f (head a) (head b) :: interleave3 f gR (tail a) (tail b) zs
            | right c . f (head a) (head c) :: interleave3 f gR (tail a) ys (tail c)
            | both x y . (λ c . f (head a) c ::
                interleave3 f gR (tail a) (tail x) (tail y))
                (f (head x) (head y))) s)
        ⧁ select xs (select ys zs)
    = { unfold interleave3 }
      interleave3 f gR xs ys zs

/-- The left-hand side of `interleaveL_as_interleave3`, unfolded into the
seven cases of `interleave3`. -/
theorem interleaveL_lhs {A : Typ} (hA : A.Closed) :
    [f : A ⟶ A ⟶ A, xs : Ⓔ A.sig, ys : Ⓔ A.sig, zs : Ⓔ A.sig] ⊢[Δ]
      interleave f (interleave f xs ys) zs
        = delay (λ w . case w of
              left a . head a :: interleave {A} f (interleave {A} f (tail a) ys) zs
            | right s . (case s of
                    left b . head b :: interleave {A} f (interleave {A} f xs (tail b)) zs
                  | right c . head c :: interleave {A} f (interleave {A} f xs ys) (tail c)
                  | both b c . f (head b) (head c) ::
                      interleave {A} f (interleave {A} f xs (tail b)) (tail c))
            | both a s . (λ u . case u of
                  left b . (λ c . c :: interleave {A} f (interleave {A} f (tail a) (tail b)) zs)
                        (f (head a) (head b))
                | right c . f (head a) (head c) :: interleave {A} f (interleave {A} f (tail a) ys) (tail c)
                | both x y . (λ c . f c (head y) ::
                    interleave {A} f (interleave {A} f (tail a) (tail x)) (tail y))
                    (f (head a) (head x))) s)
            ⧁ select xs (select ys zs) ⦂ Ⓔ A.sig := by
  eq_calc f xs ys zs ⊢ with
      kxy := λ x . case x of
          left z . head z :: interleave {A} f (tail z) ys
        | right z . head z :: interleave {A} f xs (tail z)
        | both u v . f (head u) (head v) :: interleave {A} f (tail u) (tail v),
      Exy := delay kxy ⧁ select xs ys,
      kR := λ x . case x of
          left z . head z :: interleave {A} f (tail z) zs
        | right z . head z :: interleave {A} f Exy (tail z)
        | both a b . f (head a) (head b) :: interleave {A} f (tail a) (tail b),
      mR := λ y . case y of
          in1 e . in1 (case e of in1 a . in1 (kxy a) | in2 b . in2 ((λ x . x) b))
        | in2 p . both (kxy (pr1 p)) ((λ x . x) (pr2 p)),
      reassoc := λ y . case y of
          left a . left (left a)
        | right s . (case s of
              left b . left (right b) | right c . right c | both b c . both (right b) c)
        | both a s . (case s of
              left b . left (both a b) | right c . both (left a) c | both b c . both (both a b) c)
      interleave f (interleave f xs ys) zs
    = { unfold interleave }
      delay kR ⧁ select Exy zs
    = { unfold fmapE, fmapE_id }
      kR ▹ select (kxy ▹ select xs ys) ((λ x . x) ▹ zs)
    = { select_fmapE }
      kR ▹ (sel kxy (λ x . x) ▹ select (select xs ys) zs)
    = { unfold sel, select_assoc_fmapE }
      kR ▹ (mR ▹ (reassoc ▹ select xs (select ys zs)))
    = { fmapE_comp }
      kR ▹ (comp mR reassoc ▹ select xs (select ys zs))
    = { unfold comp }
      kR ▹ ((λ v . mR (reassoc v)) ▹ select xs (select ys zs))
    = { fmapE_comp }
      comp kR (λ v . mR (reassoc v)) ▹ select xs (select ys zs)
    = { unfold comp fmapE, sum_eta3 }
      delay (λ w . case w of
          left a . head a :: interleave f (tail (head a :: interleave f (tail a) ys)) zs
        | right s . kR (mR (reassoc (right s)))
        | both a s . (λ u . kR (mR (case u of
              left x . left (both a x)
            | right z . both (left a) z
            | both x₁ x₂ . both (both a x₁) x₂))) s)
        ⧁ select xs (select ys zs)
    = { sum_eta3 }
      delay (λ w . case w of
          left a . head a :: interleave f (tail (head a :: interleave f (tail a) ys)) zs
        | right s . (case s of
                left b . head b :: interleave f (tail (head b :: interleave f xs (tail b))) zs
              | right c . head c :: interleave f Exy (tail c)
              | both x y . f (head x) (head y) ::
                  interleave f (tail (head x :: interleave f xs (tail x))) (tail y))
        | both a s . (λ u . case u of
              left b . (λ c . c :: interleave f (tail (c :: interleave f (tail a) (tail b))) zs)
                    (f (head a) (head b))
            | right c . f (head a) (head c) ::
                    interleave f (tail (head a :: interleave f (tail a) ys)) (tail c)
            | both x y . (λ c . f c (head y) :: interleave f (tail (c ::
                  interleave f (tail a) (tail x))) (tail y))
                (f (head a) (head x))) s)
        ⧁ select xs (select ys zs)
    = { interleave_keepL, unfold interleave }
      delay (λ w . case w of
          left a . head a :: interleave f (interleave f (tail a) ys) zs
        | right s . (case s of
                left b . head b :: interleave f (interleave f xs (tail b)) zs
              | right c . head c :: interleave f (interleave f xs ys) (tail c)
              | both x y . f (head x) (head y) ::
                  interleave f (interleave f xs (tail x)) (tail y))
        | both a s . (λ u . case u of
              left b . (λ c . c :: interleave f (interleave f (tail a) (tail b)) zs)
                    (f (head a) (head b))
            | right c . f (head a) (head c) :: interleave f (interleave f (tail a) ys) (tail c)
            | both x y . (λ c . f c (head y) ::
                interleave f (interleave f (tail a) (tail x)) (tail y))
                (f (head a) (head x))) s)
        ⧁ select xs (select ys zs)

/-- `interleave f (interleave f xs ys) zs = interleave3 f (λ x y z . f (f x y) z) xs ys zs`,
by uniqueness of fixed points. -/
theorem interleaveL_as_interleave3 {A : Typ} : A.Closed →
    [f : A ⟶ A ⟶ A, xs : Ⓔ A.sig, ys : Ⓔ A.sig, zs : Ⓔ A.sig] ⊢[Δ]
      interleave f (interleave f xs ys) zs
        = interleave3 f (λ x y z . f (f x y) z) xs ys zs ⦂ Ⓔ A.sig := by
  intro hA
  fix_unique ih
  eq_calc f xs ys zs ⊢ with
      gL := λ x y z . f (f x y) z
      interleave f (interleave f xs ys) zs
    = { interleaveL_lhs }
      delay (λ w . case w of
          left a . head a :: interleave f (interleave f (tail a) ys) zs
        | right s . (case s of
                left b . head b :: interleave f (interleave f xs (tail b)) zs
              | right c . head c :: interleave f (interleave f xs ys) (tail c)
              | both b c . f (head b) (head c) ::
                  interleave f (interleave f xs (tail b)) (tail c))
        | both a s . (λ u . case u of
              left b . (λ c . c :: interleave f (interleave f (tail a) (tail b)) zs)
                    (f (head a) (head b))
            | right c . f (head a) (head c) :: interleave f (interleave f (tail a) ys) (tail c)
            | both x y . (λ c . f c (head y) ::
                interleave f (interleave f (tail a) (tail x)) (tail y))
                (f (head a) (head x))) s)
        ⧁ select xs (select ys zs)
    = { ih }
      delay (λ w . case w of
          left a . head a :: interleave3 f gL (tail a) ys zs
        | right s . (case s of
                left b . head b :: interleave3 f gL xs (tail b) zs
              | right c . head c :: interleave3 f gL xs ys (tail c)
              | both x y . f (head x) (head y) ::
                  interleave3 f gL xs (tail x) (tail y))
        | both a s . (λ u . case u of
              left b . (λ c . c :: interleave3 f gL (tail a) (tail b) zs)
                    (f (head a) (head b))
            | right c . f (head a) (head c) :: interleave3 f gL (tail a) ys (tail c)
            | both x y . (λ c . f c (head y) ::
                interleave3 f gL (tail a) (tail x) (tail y))
                (f (head a) (head x))) s)
        ⧁ select xs (select ys zs)
    = { unfold interleave3 }
      interleave3 f gL xs ys zs

/-- `interleave F xs (interleave F ys zs) = interleave F (interleave F xs ys) zs`
for a closed, stable, associative `F`: both sides are `interleave3` at `F`. -/
theorem interleave_assoc {A : Typ} {F} : A.Closed →
    (⊢[Δ] F ⦂ A ⟶ A ⟶ A) → F.Stable 0 →
    ([x : A, y : A, z : A] ⊢[Δ] ~F (~F x y) z = ~F x (~F y z) ⦂ A) →
    [xs : Ⓔ A.sig, ys : Ⓔ A.sig, zs : Ⓔ A.sig] ⊢[Δ]
      interleave {A} ~F xs (interleave {A} ~F ys zs)
        = interleave {A} ~F (interleave {A} ~F xs ys) zs ⦂ Ⓔ A.sig := by
  intro hA TF PF hF
  have CF : F.Closed := TF.closedAt
  have TF' : [Ⓔ A.sig, Ⓔ A.sig, Ⓔ A.sig] ⊢[Δ] F ⦂ A ⟶ A ⟶ A := TF.weaken_closed
  have hFA : (A ⟶ A ⟶ A).Closed := by solve_wf
  have hΓ : Ctx.Closed [A, A, A] :=
    Ctx.Closed.cons hA (Ctx.Closed.cons hA (Ctx.Closed.cons hA Ctx.Closed.nil))
  have hg : ⊢[Δ] [rz| λ x y z . ~F x (~F y z)] = [rz| λ x y z . ~F (~F x y) z]
      ⦂ A ⟶ A ⟶ A ⟶ A := .lam hA (.lam hA (.lam hA (by
    simpa [CF.shift, CF.inst] using (EqJ.instantiate (σ := [.var 2, .var 1, .var 0]) hΓ hF
      (.stable (.var rfl) .var (.stable (.var rfl) .var (.stable (.var rfl) .var .nil)))).sym)))
  eq_calc xs ys zs ⊢
      interleave {A} ~F xs (interleave {A} ~F ys zs)
    = { by simpa [CF.shift] using EqJ.subst_stable hFA (interleaveR_as_interleave3 hA) TF' PF }
      interleave3 {A} ~F (λ x y z . ~F x (~F y z)) xs ys zs
    = { hg }
      interleave3 {A} ~F (λ x y z . ~F (~F x y) z) xs ys zs
    = { by simpa [CF.shift] using (EqJ.subst_stable hFA (interleaveL_as_interleave3 hA) TF' PF).sym }
      interleave {A} ~F (interleave {A} ~F xs ys) zs

/-- `interleave (λ x _ . x)` is associative. -/
theorem interleave_assoc_fst {A : Typ} : A.Closed →
    [xs : Ⓔ A.sig, ys : Ⓔ A.sig, zs : Ⓔ A.sig] ⊢[Δ]
      interleave (λ x y . x) xs (interleave (λ x y . x) ys zs)
        = interleave (λ x y . x) (interleave (λ x y . x) xs ys) zs ⦂ Ⓔ A.sig :=
  fun hA => interleave_assoc hA (by eq_tc) .lam0 (by eq_step [beta])

----------------------------------
-- Naturality and merging       --
----------------------------------

/-- `map g ▹ interleave f xs ys = interleaveMap g (λ a b . g (f a b)) xs ys`,
by uniqueness of fixed points. -/
theorem map_interleave {A B : Typ} : A.Closed → B.Closed →
    [g : A ⟶ B, f : A ⟶ A ⟶ A, xs : Ⓔ A.sig, ys : Ⓔ A.sig] ⊢[Δ]
      map g ▹ interleave f xs ys
        = interleaveMap g (λ a b . g (f a b)) xs ys ⦂ Ⓔ B.sig := by
  intro hA hB
  fix_unique ih
  eq_calc g f xs ys ⊢ with
      kL := λ x . case x of
          left z . head z :: interleave {A} f (tail z) ys
        | right z . head z :: interleave {A} f xs (tail z)
        | both u v . f (head u) (head v) :: interleave {A} f (tail u) (tail v)
      map g ▹ interleave f xs ys
    = { unfold interleave fmapE }
      map g ▹ (kL ▹ select xs ys)
    = { fmapE_comp }
      comp (map g) kL ▹ select xs ys
    = { unfold comp fmapE, sum_eta3, unfold map }
      delay (λ w . case w of
          left z . g (head z) :: (delay (map g) ⧁ tail (head z :: interleave f (tail z) ys))
        | right z . g (head z) :: (delay (map g) ⧁ tail (head z :: interleave f xs (tail z)))
        | both u v . (λ c . g c :: (delay (map g) ⧁ tail (c :: interleave f (tail u) (tail v))))
            (f (head u) (head v)))
        ⧁ select xs ys
    = { tail_sig }
      delay (λ w . case w of
          left z . g (head z) :: (delay (map g) ⧁ interleave f (tail z) ys)
        | right z . g (head z) :: (delay (map g) ⧁ interleave f xs (tail z))
        | both a b . (λ c . g c :: (delay (map g) ⧁ interleave f (tail a) (tail b)))
            (f (head a) (head b)))
        ⧁ select xs ys
    = { unfold fmapE }
      delay (λ w . case w of
          left z . g (head z) :: (map g ▹ interleave f (tail z) ys)
        | right z . g (head z) :: (map g ▹ interleave f xs (tail z))
        | both a b . g (f (head a) (head b)) ::
            (map g ▹ interleave f (tail a) (tail b)))
        ⧁ select xs ys
    = { ih }
      delay (λ w . case w of
          left z . g (head z) :: interleaveMap g (λ a b . g (f a b)) (tail z) ys
        | right z . g (head z) :: interleaveMap g (λ a b . g (f a b)) xs (tail z)
        | both u v . g (f (head u) (head v)) ::
            interleaveMap g (λ a b . g (f a b)) (tail u) (tail v))
        ⧁ select xs ys
    = { unfold interleaveMap }
      interleaveMap g (λ a b . g (f a b)) xs ys

/-- `interleave f (map g ▹ xs) (map g ▹ ys) = interleaveMap g (λ a b . f (g a) (g b)) xs ys`,
by uniqueness of fixed points. -/
theorem interleave_map {A B : Typ} : A.Closed → B.Closed →
    [g : A ⟶ B, f : B ⟶ B ⟶ B, xs : Ⓔ A.sig, ys : Ⓔ A.sig] ⊢[Δ]
      interleave f (map g ▹ xs) (map g ▹ ys)
        = interleaveMap g (λ a b . f (g a) (g b)) xs ys ⦂ Ⓔ B.sig := by
  intro hA hB
  fix_unique ih
  eq_calc g f xs ys ⊢ with
      kR := λ x . case x of
          left z . head z :: interleave {B} f (tail z) (map {B} g ▹ ys)
        | right z . head z :: interleave {B} f (map {B} g ▹ xs) (tail z)
        | both u v . f (head u) (head v) :: interleave {B} f (tail u) (tail v),
      mm := λ y . case y of
            in1 e . in1 (case e of in1 a . in1 (map {B} g a) | in2 b . in2 (map {B} g b))
          | in2 p . both (map {B} g (pr1 p)) (map {B} g (pr2 p))
      interleave f (map g ▹ xs) (map g ▹ ys)
    = { unfold interleave fmapE, select_fmapE }
      kR ▹ (sel (map g) (map g) ▹ select xs ys)
    = { unfold sel }
      kR ▹ (mm ▹ select xs ys)
    = { fmapE_comp }
      comp kR mm ▹ select xs ys
    = { unfold comp fmapE, sum_eta3 }
      delay (λ w . case w of
          left a . (λ z . head z :: interleave f (tail z) (map g ▹ ys)) (map g a)
        | right b . (λ z . head z :: interleave f (map g ▹ xs) (tail z)) (map g b)
        | both x y . (λ z . (λ u . f (head z) (head u) :: interleave f (tail z) (tail u)) (map g y))
            (map g x))
        ⧁ select xs ys
    = { unfold map }
      delay (λ w . case w of
          left a . (λ c . c :: interleave f (tail (c :: (delay (map g) ⧁ tail a))) (map g ▹ ys))
                (g (head a))
        | right b . (λ c . c :: interleave f (map g ▹ xs) (tail (c :: (delay (map g) ⧁ tail b))))
                (g (head b))
        | both x y . (λ c . (λ u . f c (head u) :: interleave f (tail (c :: (delay (map g) ⧁ tail x)))
                (tail u)) (map g y)) (g (head x)))
        ⧁ select xs ys
    = { unfold map, interleave_keepL }
      delay (λ w . case w of
          left a . (λ c . c :: interleave f (delay (map g) ⧁ tail a) (map g ▹ ys)) (g (head a))
        | right b . (λ c . c :: interleave f (map g ▹ xs) (tail (c :: (delay (map g) ⧁ tail b))))
                (g (head b))
        | both x y . (λ c . (λ d . f c d :: interleave f (delay (map g) ⧁ tail x)
                (tail (d :: (delay (map g) ⧁ tail y)))) (g (head y))) (g (head x)))
        ⧁ select xs ys
    = { interleave_keepR }
      delay (λ w . case w of
          left a . (λ c . c :: interleave f (delay (map g) ⧁ tail a) (map g ▹ ys)) (g (head a))
        | right b . (λ c . c :: interleave f (map g ▹ xs) (delay (map g) ⧁ tail b)) (g (head b))
        | both x y . (λ c . (λ d . f c d :: interleave f (delay (map g) ⧁ tail x)
                (delay (map g) ⧁ tail y)) (g (head y))) (g (head x)))
        ⧁ select xs ys
    = { unfold fmapE }
      delay (λ w . case w of
          left a . g (head a) :: interleave f (map g ▹ tail a) (map g ▹ ys)
        | right b . g (head b) :: interleave f (map g ▹ xs) (map g ▹ tail b)
        | both x y . f (g (head x)) (g (head y)) ::
            interleave f (map g ▹ tail x) (map g ▹ tail y))
        ⧁ select xs ys
    = { ih }
      delay (λ w . case w of
          left a . g (head a) :: interleaveMap g (λ a b . f (g a) (g b)) (tail a) ys
        | right b . g (head b) :: interleaveMap g (λ a b . f (g a) (g b)) xs (tail b)
        | both x y . f (g (head x)) (g (head y)) ::
            interleaveMap g (λ a b . f (g a) (g b)) (tail x) (tail y))
        ⧁ select xs ys
    = { unfold interleaveMap }
      interleaveMap g (λ a b . f (g a) (g b)) xs ys

/-- `map g ▹ interleave (λ x _ . x) xs ys = interleave (λ x _ . x) (map g ▹ xs) (map g ▹ ys)`. -/
theorem interleave_natural_fst {A B : Typ} : A.Closed → B.Closed →
    [g : A ⟶ B, xs : Ⓔ A.sig, ys : Ⓔ A.sig] ⊢[Δ]
      map g ▹ interleave (λ a b . a) xs ys
        = interleave (λ a b . a) (map g ▹ xs) (map g ▹ ys) ⦂ Ⓔ B.sig := by
  intro hA hB
  eq_calc g xs ys ⊢
      map g ▹ interleave (λ a b . a) xs ys
    = { map_interleave }
      interleaveMap g (λ a b . g ((λ a b . a) a b)) xs ys
    = { beta }
      interleaveMap g (λ a b . (λ a b . a) (g a) (g b)) xs ys
    = { interleave_map }
      interleave (λ a b . a) (map g ▹ xs) (map g ▹ ys)

/-- `map G ▹ interleave F xs ys = interleave F' (map G ▹ xs) (map G ▹ ys)` for
closed, stable `G`, `F`, `F'` with `G (F x y) = F' (G x) (G y)`: both sides
are `interleaveMap` at `G`. -/
theorem interleave_natural {A B : Typ} {G F F'} : A.Closed → B.Closed →
    (⊢[Δ] G ⦂ A ⟶ B) → G.Stable 0 → (⊢[Δ] F ⦂ A ⟶ A ⟶ A) → F.Stable 0 →
    (⊢[Δ] F' ⦂ B ⟶ B ⟶ B) → F'.Stable 0 →
    ([x : A, y : A] ⊢[Δ] ~G (~F x y) = ~F' (~G x) (~G y) ⦂ B) →
    [xs : Ⓔ A.sig, ys : Ⓔ A.sig] ⊢[Δ]
      map {B} ~G ▹ interleave {A} ~F xs ys
        = interleave {B} ~F' (map {B} ~G ▹ xs) (map {B} ~G ▹ ys) ⦂ Ⓔ B.sig := by
  intro hA hB TG PG TF PF TF' PF' hF
  have CG : G.Closed := TG.closedAt
  have CF : F.Closed := TF.closedAt
  have CF' : F'.Closed := TF'.closedAt
  have hAB : (A ⟶ B).Closed := by solve_wf
  have hFA : (A ⟶ A ⟶ A).Closed := by solve_wf
  have hFB : (B ⟶ B ⟶ B).Closed := by solve_wf
  -- `G` typed at the calculation's context, for the checker
  have TG' : [Ⓔ A.sig, Ⓔ A.sig] ⊢[Δ] G ⦂ A ⟶ B := TG.weaken_closed
  have hΓ : Ctx.Closed [A, A] := Ctx.Closed.cons hA (Ctx.Closed.cons hA Ctx.Closed.nil)
  have hg : ⊢[Δ] [rz| λ a b . ~G (~F a b)] = [rz| λ a b . ~F' (~G a) (~G b)] ⦂ A ⟶ A ⟶ B :=
    .lam hA (.lam hA (by
      simpa [CG.shift, CG.inst, CF.shift, CF.inst, CF'.shift, CF'.inst] using
        EqJ.instantiate (σ := [.var 1, .var 0]) hΓ hF
          (.stable (.var rfl) .var (.stable (.var rfl) .var .nil))))
  eq_calc xs ys ⊢
      map {B} ~G ▹ interleave {A} ~F xs ys
    = { by
          simpa [CG.shift, CF.shift, CG.inst, CF.inst] using EqJ.subst_stable hFA
            (EqJ.subst_stable hAB (map_interleave hA hB) TG.weaken_closed PG) TF.weaken_closed PF }
      interleaveMap {B} ~G (λ a b . ~G (~F a b)) xs ys
    = { hg }
      interleaveMap {B} ~G (λ a b . ~F' (~G a) (~G b)) xs ys
    = { by
          simpa [CG.shift, CF'.shift, CG.inst, CF'.inst] using (EqJ.subst_stable hFB
            (EqJ.subst_stable hAB (interleave_map hA hB) TG.weaken_closed PG) TF'.weaken_closed PF').sym }
      interleave {B} ~F' (map {B} ~G ▹ xs) (map {B} ~G ▹ ys)

/-- De Morgan: `not (or x y) = and (not x) (not y)`. -/
theorem bool_not_or :
    [x : BoolT, y : BoolT] ⊢[Δ]
      (λ b . if b then false else true) ((λ a b . if a then true else b) x y)
        = (λ a b . a && b) ((λ b . if b then false else true) x)
            ((λ b . if b then false else true) y) ⦂ BoolT := by
  eq_calc x y ⊢
      (λ b . if b then false else true) ((λ a b . if a then true else b) x y)
    = { sum_eta }
      if x then false else (if y then false else true)
    = { sum_eta }
      (λ a b . a && b) ((λ b . if b then false else true) x)
        ((λ b . if b then false else true) y)

/-- `map not ▹ interleave or xs ys = interleave and (map not ▹ xs) (map not ▹ ys)`. -/
theorem interleave_natural_not :
    [xs : Ⓔ BoolT.sig, ys : Ⓔ BoolT.sig] ⊢[Δ]
      map {BoolT} (λ b . if b then false else true) ▹
          interleave {BoolT} (λ a b . if a then true else b) xs ys
        = interleave {BoolT} (λ a b . a && b)
            (map {BoolT} (λ b . if b then false else true) ▹ xs)
            (map {BoolT} (λ b . if b then false else true) ▹ ys) ⦂ Ⓔ BoolT.sig :=
  interleave_natural (by solve_wf) (by solve_wf) (by eq_tc) .lam0 (by eq_tc) .lam0
    (by eq_tc) .lam0 bool_not_or

/-- The left-hand side of `interleave_mkSig`, unfolded. -/
theorem interleave_mkSig_lhs {A : Typ} (hA : A.Closed) :
    [f : A ⟶ A ⟶ A, d : Ⓔ A, e : Ⓔ A] ⊢[Δ]
      interleave f (mkSig d) (mkSig e)
        = delay (λ w . case w of
              left a . a :: interleave {A} f (mkSig {A} d) (mkSig {A} e)
            | right b . b :: interleave {A} f (mkSig {A} d) (mkSig {A} e)
            | both x y . f x y :: interleave {A} f (mkSig {A} d) (mkSig {A} e)) ⧁ select d e ⦂ Ⓔ A.sig := by
  eq_calc f d e ⊢ with
      K := λ x . case x of
          left z . head z :: interleave {A} f (tail z) (delay (λ a . a :: mkSig {A} e) ⧁ e)
        | right z . head z :: interleave {A} f (delay (λ a . a :: mkSig {A} d) ⧁ d) (tail z)
        | both u v . f (head u) (head v) :: interleave {A} f (tail u) (tail v)
      interleave f (mkSig d) (mkSig e)
    = { unfold mkSig interleave fmapE }
      K ▹ select ((λ a . a :: mkSig d) ▹ d) ((λ a . a :: mkSig e) ▹ e)
    = { select_fmapE }
      K ▹ (sel (λ a . a :: mkSig d) (λ a . a :: mkSig e) ▹ select d e)
    = { fmapE_comp }
      comp K (sel (λ a . a :: mkSig d) (λ a . a :: mkSig e)) ▹ select d e
    = { unfold comp fmapE, sum_eta3, unfold sel }
      delay (λ w . case w of
          left a . a :: interleave f (tail (a :: mkSig d)) (delay (λ a . a :: mkSig e) ⧁ e)
        | right b . b :: interleave f (delay (λ a . a :: mkSig d) ⧁ d) (tail (b :: mkSig e))
        | both u v . f u v :: interleave f (tail (u :: mkSig d)) (tail (v :: mkSig e))) ⧁ select d e
    = { interleave_keepL }
      delay (λ w . case w of
          left a . a :: interleave f (mkSig d) (delay (λ a . a :: mkSig e) ⧁ e)
        | right b . b :: interleave f (delay (λ a . a :: mkSig d) ⧁ d) (tail (b :: mkSig e))
        | both u v . f u v :: interleave f (mkSig d) (tail (v :: mkSig e))) ⧁ select d e
    = { interleave_keepR }
      delay (λ w . case w of
          left a . a :: interleave f (mkSig d) (delay (λ a . a :: mkSig e) ⧁ e)
        | right b . b :: interleave f (delay (λ a . a :: mkSig d) ⧁ d) (mkSig e)
        | both u v . f u v :: interleave f (mkSig d) (mkSig e)) ⧁ select d e
    = { unfold mkSig }
      delay (λ w . case w of
          left a . a :: interleave f (mkSig d) (mkSig e)
        | right b . b :: interleave f (mkSig d) (mkSig e)
        | both u v . f u v :: interleave f (mkSig d) (mkSig e)) ⧁ select d e

/-- `interleave f (mkSig d) (mkSig e) = mkSig (m ▹ select d e)`, with
`m = λ y . case y of left a . a | right b . b | both a b . f a b`: the merge
of the two signals. By uniqueness of fixed points. -/
theorem interleave_mkSig {A : Typ} : A.Closed →
    [f : A ⟶ A ⟶ A, d : Ⓔ A, e : Ⓔ A] ⊢[Δ]
      interleave f (mkSig d) (mkSig e)
        = mkSig ((λ y . case y of left a . a | right b . b | both u v . f u v)
            ▹ select d e) ⦂ Ⓔ A.sig := by
  intro hA
  fix_unique ih
  eq_calc f d e ⊢ with
      m := λ y . case y of left a . a | right b . b | both x₁ x₂ . f x₁ x₂
      interleave f (mkSig d) (mkSig e)
    = { interleave_mkSig_lhs }
      delay (λ w . case w of
          left a . a :: interleave f (mkSig d) (mkSig e)
        | right b . b :: interleave f (mkSig d) (mkSig e)
        | both x₁ x₂ . f x₁ x₂ :: interleave f (mkSig d) (mkSig e)) ⧁ select d e
    = { ih }
      delay (λ w . case w of
          left a . a :: mkSig (m ▹ select d e)
        | right b . b :: mkSig (m ▹ select d e)
        | both u v . f u v :: mkSig (m ▹ select d e)) ⧁ select d e
    = { sum_eta3, unfold fmapE comp }
      comp (λ a . a :: mkSig (m ▹ select d e)) m ▹ select d e
    = { fmapE_comp }
      (λ a . a :: mkSig (m ▹ select d e)) ▹ (m ▹ select d e)
    = { unfold fmapE mkSig }
      mkSig (m ▹ select d e)

end Equality
