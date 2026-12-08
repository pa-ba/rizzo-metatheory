import Examples.Equations.Scan

/-!
The signal laws for `switch`, `switchS`, `switchR` and `switchAt`, derived by
calculation in the equational theory. `v @ d` evaluates `v` now, not when `d`
fires. Most proofs compose the continuation with what `select` fires with and
compare continuations case by case (`sum_eta`).
-/

open Term Typ EqCalc

variable {Δ : ChanCtx}

namespace Equality

open RizzoNotation

-----------------------------------
-- The laws                      --
-----------------------------------

/-- `map f (switch xs ys) = switch (map f xs) (map f ▹ ys)`, by uniqueness of fixed points. -/
theorem map_switch {A B : Typ} : A.Closed → B.Closed →
    [f : A ⟶ B, xs : A.sig, ys : Ⓔ A.sig] ⊢[Δ]
      map f (switch xs ys) = switch (map f xs) (map f ▹ ys) ⦂ B.sig := by
  intro hA hB
  fix_unique ih
  eq_calc f xs ys ⊢ with
      k := λ y . case y of left z . switch {A} z ys | right d . d | both _ b . b,
      ys' := map {B} f ▹ ys,
      k' := λ y . case y of left z . switch {B} z ys' | right d . d | both _ b . b,
      m := λ y . case y of in1 e . in1 (case e of in1 z . in1 (map {B} f z) | in2 d . in2 (map {B} f d))
             | in2 p . both (map {B} f (pr1 p)) (map {B} f (pr2 p))
      map f (switch xs ys)
    = { unfold map switch, tail_sig }
      f (head xs) :: (delay (map f) ⧁ (delay k ⧁ select (tail xs) ys))
    = { unfold fmapE }
      f (head xs) :: (map f ▹ (k ▹ select (tail xs) ys))
    = { fmapE_comp }
      f (head xs) :: (comp (map f) k ▹ select (tail xs) ys)
    = { unfold comp fmapE, sum_eta3 }
      f (head xs) :: (delay (λ y . case y of left z . map f (switch z ys)
                                         | right d . map f d
                                         | both _ b . map f b) ⧁ select (tail xs) ys)
    = { ih }
      f (head xs) :: (delay (λ y . case y of left z . switch (map f z) ys'
                                         | right d . map f d
                                         | both _ b . map f b) ⧁ select (tail xs) ys)
    = { sum_eta3, unfold fmapE comp }
      f (head xs) :: (comp k' m ▹ select (tail xs) ys)
    = { fmapE_comp }
      f (head xs) :: (k' ▹ (m ▹ select (tail xs) ys))
    = { unfold sel }
      f (head xs) :: (k' ▹ (sel (map f) (map f) ▹ select (tail xs) ys))
    = { select_fmapE }
      f (head xs) :: (k' ▹ select (map f ▹ tail xs) ys')
    = { unfold fmapE }
      (λ a . a :: (delay k' ⧁ select (delay (map f) ⧁ tail xs) ys')) (f (head xs))
    = { tail_sig }
      (λ a . a :: (delay k' ⧁ select (tail (a :: (delay (map f) ⧁ tail xs))) ys')) (f (head xs))
    = { unfold map switch }
      switch (map f xs) ys'

-----------------------------------
-- Inputs never updated          --
-----------------------------------

/-- `switch xs never = xs`, by uniqueness of fixed points. -/
theorem switch_never {A : Typ} : A.Closed → [xs : A.sig] ⊢[Δ] switch xs never = xs ⦂ A.sig := by
  intro hA
  fix_unique ih
  eq_calc xs ⊢ with
      k := λ y . case y of left z . switch {A} z never | right d . d | both _ b . b
      switch xs never
    = { unfold switch fmapE, select_neverR_fmapE }
      head xs :: (k ▹ ((λ x . left x) ▹ tail xs))
    = { fmapE_comp }
      head xs :: (comp k (λ y . left y) ▹ tail xs)
    = { unfold comp fmapE }
      head xs :: (delay (λ x . switch x never) ⧁ tail xs)
    = { ih }
      head xs :: (delay (λ x . x) ⧁ tail xs)
    = { unfold fmapE }
      head xs :: ((λ x . x) ▹ tail xs)
    = { fmapE_id }
      head xs :: tail xs
    = { sig_eta }
      xs

/-- `switchS (const x) d = x :: ((λ f . f x) ▹ d)`, without induction. -/
theorem switchS_const {A : Typ} : A.Closed →
    [x : A, d : Ⓔ (A ⟶ A.sig)] ⊢[Δ] switchS (const x) d = x :: ((λ f . f x) ▹ d) ⦂ A.sig := by
  intro hA
  eq_calc x d ⊢ with
      k := λ w . case w of left u . switchS {A} u d | right u . u x | both _ b . b x
      switchS (const x) d
    = { unfold const }
      switchS (x :: never) d
    = { unfold switchS, tail_sig }
      x :: (delay k ⧁ select never d)
    = { select_neverL_fmapE, unfold fmapE }
      x :: (k ▹ ((λ y . right y) ▹ d))
    = { fmapE_comp }
      x :: (comp k (λ y . right y) ▹ d)
    = { unfold comp }
      x :: ((λ f . f x) ▹ d)

/-- `switch (const x) d = x :: d`, via `switch_as_switchS` and `switchS_const`. -/
theorem switch_const {A : Typ} : A.Closed →
    [x : A, d : Ⓔ A.sig] ⊢[Δ] switch (const x) d = x :: d ⦂ A.sig := by
  intro hA
  eq_calc x d ⊢
      switch (const x) d
    = { switch_as_switchS }
      switchS (const x) ((λ ys acc . ys) ▹ d)
    = { switchS_const }
      x :: ((λ f . f x) ▹ ((λ ys acc . ys) ▹ d))
    = { fmapE_comp }
      x :: (comp (λ f . f x) (λ ys acc . ys) ▹ d)
    = { unfold comp }
      x :: ((λ y . (λ f . f x) ((λ ys acc . ys) y)) ▹ d)
    = { beta, fmapE_id }
      x :: d

/-- `switchS xs never = xs`, via `switch_as_switchS` and `switch_never`. -/
theorem switchS_never {A : Typ} : A.Closed → [xs : A.sig] ⊢[Δ] switchS xs never = xs ⦂ A.sig := by
  intro hA
  eq_calc xs ⊢
      switchS xs never
    = { appE_never, unfold fmapE }
      switchS xs ((λ ys acc . ys) ▹ never)
    = { switch_as_switchS }
      switch xs never
    = { switch_never }
      xs

/-- `switchR xs never = xs`, by uniqueness of fixed points. -/
theorem switchR_never {A : Typ} : A.Closed → [xs : A.sig] ⊢[Δ] switchR xs never = xs ⦂ A.sig := by
  intro hA
  fix_unique ih
  eq_calc xs ⊢
      switchR xs never
    = { unfold switchR fmapE, select_neverR_fmapE }
      let x = head xs in x :: ((λ y . case y of left u . switchR u never
                                              | right u . switchR ((head u) x) (tail u) | both _ b . switchR ((head b) x) (tail b))
        ▹ ((λ y . left y) ▹ tail xs))
    = { fmapE_comp }
      let x = head xs in x :: (comp (λ y . case y of left u . switchR u never
                                                   | right u . switchR ((head u) x) (tail u) | both _ b . switchR ((head b) x) (tail b))
        (λ y . left y) ▹ tail xs)
    = { unfold comp fmapE }
      let x = head xs in x :: (delay (λ w . switchR w never) ⧁ tail xs)
    = { ih }
      let x = head xs in x :: (delay (λ w . w) ⧁ tail xs)
    = { unfold fmapE }
      head xs :: ((λ w . w) ▹ tail xs)
    = { fmapE_id }
      head xs :: tail xs
    = { sig_eta }
      xs

-----------------------------------
-- `@` and `switchAt`            --
-----------------------------------

/-- `x @ (f ▹ d) = x @ d`: `x @ d` depends only on when `d` fires. -/
theorem atOp_fmapE {A B C : Typ} : A.Closed → B.Closed → C.Closed →
    [x : C, f : A ⟶ B, d : Ⓔ A] ⊢[Δ] x @ (f ▹ d) = x @ d ⦂ Ⓔ C := by
  intro hA hB hC
  eq_calc x f d ⊢
      x @ (f ▹ d)
    = { unfold atOp, fmapE_comp }
      comp (λ _ . x) f ▹ d
    = { unfold comp atOp }
      x @ d

/-- `f ▹ (x @ d) = (λ _ . f x) ▹ d`. Not `f x @ d`, which would evaluate
`f x` now. -/
theorem fmapE_atOp {A B C : Typ} : A.Closed → B.Closed → C.Closed →
    [f : B ⟶ C, x : B, d : Ⓔ A] ⊢[Δ] f ▹ (x @ d) = (λ _ . f x) ▹ d ⦂ Ⓔ C := by
  intro hA hB hC
  eq_calc f x d ⊢
      f ▹ (x @ d)
    = { unfold atOp }
      f ▹ ((λ _ . x) ▹ d)
    = { fmapE_comp }
      comp f (λ _ . x) ▹ d
    = { unfold comp }
      (λ _ . f x) ▹ d

/-- `switchAt xs ys never = xs`. -/
theorem switchAt_never {A : Typ} : A.Closed →
    [xs : A.sig, ys : A.sig] ⊢[Δ] switchAt xs ys never = xs ⦂ A.sig := by
  intro hA
  eq_calc xs ys ⊢
      switchAt xs ys never
    = { unfold switchAt atOp fmapE, appE_never }
      switch xs never
    = { switch_never }
      xs

/-- `switchAt (const x) ys d = x :: (ys @ d)`: a constant is replaced at the first firing of `d`. -/
theorem switchAt_const {A : Typ} : A.Closed →
    [x : A, ys : A.sig, d : Ⓔ 𝟭] ⊢[Δ] switchAt (const x) ys d = x :: (ys @ d) ⦂ A.sig := by
  intro hA
  eq_calc x ys d ⊢
      switchAt (const x) ys d
    = { unfold switchAt }
      switch (const x) (ys @ d)
    = { switch_const }
      x :: (ys @ d)

/-- `map f (switchAt xs ys d) = switch (map f xs) ((λ _ . map f ys) ▹ d)`.
Not `switchAt (map f xs) (map f ys) d`, which builds `map f ys` now. -/
theorem map_switchAt {A B : Typ} : A.Closed → B.Closed →
    [f : A ⟶ B, xs : A.sig, ys : A.sig, d : Ⓔ 𝟭] ⊢[Δ]
      map f (switchAt xs ys d) = switch (map f xs) ((λ _ . map f ys) ▹ d) ⦂ B.sig := by
  intro hA hB
  eq_calc f xs ys d ⊢
      map f (switchAt xs ys d)
    = { unfold switchAt }
      map f (switch xs (ys @ d))
    = { map_switch }
      switch (map f xs) (map f ▹ (ys @ d))
    = { fmapE_atOp }
      switch (map f xs) ((λ _ . map f ys) ▹ d)

-----------------------------------
-- An `Ⓔ`-value with itself      --
-----------------------------------

/-- `switch xs (tail xs) = xs`, without induction. Fails for an arbitrary
`Ⓔ`-value `d` in place of `tail xs`: its second advance may allocate channels. -/
theorem switch_tail_self {A : Typ} : A.Closed →
    [xs : A.sig] ⊢[Δ] switch xs (tail xs) = xs ⦂ A.sig := by
  intro hA
  eq_calc xs ⊢ with
      k := λ y . case y of left z . switch {A} z (tail xs) | right d' . d' | both _ d' . d'
      switch xs (tail xs)
    = { unfold switch fmapE, select_diag_tail_fmapE }
      head xs :: (k ▹ ((λ x . both x x) ▹ tail xs))
    = { fmapE_comp }
      head xs :: (comp k (λ x . both x x) ▹ tail xs)
    = { unfold comp }
      head xs :: ((λ w . w) ▹ tail xs)
    = { fmapE_id }
      head xs :: tail xs
    = { sig_eta }
      xs

/-- `select (x @ d) (y @ d) = (λ _ . both x y) ▹ d`, by `select_diag_fst_fmapE`. -/
theorem select_atOp {A B C : Typ} : A.Closed → B.Closed → C.Closed →
    [x : A, y : B, d : Ⓔ C] ⊢[Δ]
      select (x @ d) (y @ d) = (λ _ . both x y) ▹ d ⦂ Ⓔ ((A ⨁ B) ⨁ (A ⨂ B)) := by
  intro hA hB hC
  eq_calc x y d ⊢
      select (x @ d) (y @ d)
    = { unfold atOp }
      select ((λ _ . x) ▹ d) ((λ _ . y) ▹ d)
    = { select_fmapE }
      sel (λ _ . x) (λ _ . y) ▹ select d d
    = { unfold sel }
      (λ z . case z of in1 e . (λ e . in1 (case e of in1 a . in1 x | in2 b . in2 y)) e
        | in2 p . (λ _ . both x y) (pr1 p)) ▹ select d d
    = { select_diag_fst_fmapE }
      (λ _ . both x y) ▹ d

-----------------------------------
-- Nested switches               --
-----------------------------------

/-- The left-hand side of `switch_switch`, unfolded. `reassoc` is written out
as a `λ`: with the combinator `Term.reassoc` the steps cost ≈ 40% more. -/
theorem switch_switch_lhs {A : Typ} (hA : A.Closed) :
    [xs : A.sig, d₁ : Ⓔ A.sig, d₂ : Ⓔ A.sig] ⊢[Δ]
      switch (switch xs d₁) d₂
        = head xs :: (delay (λ w . case w of
              left x . switch {A} (switch {A} x d₁) d₂
            | right s . (case s of left x . switch {A} x d₂ | right z . z | both _ b . b)
            | both _ x₂ . (λ y . case y of left s . switch {A} s d₂
                                 | right s . s
                                 | both _ b . b) x₂)
            ⧁ select (tail xs) (select d₁ d₂)) ⦂ A.sig := by
  eq_calc xs d₁ d₂ ⊢ with
      k₁ := λ y . case y of left z . switch {A} z d₁ | right d' . d' | both _ b . b,
      race := λ y . case y of left s . switch {A} s d₂ | right s . s | both _ b . b,
      m := λ y . case y of
          in1 e . in1 (case e of in1 a . in1 (k₁ a) | in2 b . in2 ((λ x . x) b))
        | in2 p . both (k₁ (pr1 p)) ((λ x . x) (pr2 p)),
      g := λ v . case v of left a . switch {A} (k₁ a) d₂ | right b . b | both _ x₂ . x₂,
      reassoc := λ y . case y of
          left a . left (left a)
        | right s . (case s of
              left b . left (right b) | right c . right c | both b c . both (right b) c)
        | both a s . (case s of
              left b . left (both a b) | right c . both (left a) c | both b c . both (both a b) c)
      switch (switch xs d₁) d₂
    = { unfold switch }
      (λ s . head s :: (delay race ⧁ select (tail s) d₂)) (switch xs d₁)
    = { unfold switch, tail_sig }
      head xs :: (delay race ⧁ select (delay k₁ ⧁ select (tail xs) d₁) d₂)
    = { unfold fmapE, fmapE_id }
      head xs :: (race ▹ select (k₁ ▹ select (tail xs) d₁) ((λ x . x) ▹ d₂))
    = { select_fmapE }
      head xs :: (race ▹ (sel k₁ (λ x . x) ▹ select (select (tail xs) d₁) d₂))
    = { unfold sel }
      head xs :: (race ▹ (m ▹ select (select (tail xs) d₁) d₂))
    = { fmapE_comp }
      head xs :: (comp race m ▹ select (select (tail xs) d₁) d₂)
    = { unfold comp, sum_eta3, select_assoc_fmapE }
      head xs :: (g ▹ (reassoc ▹ select (tail xs) (select d₁ d₂)))
    = { fmapE_comp }
      head xs :: (comp g reassoc ▹ select (tail xs) (select d₁ d₂))
    = { unfold comp fmapE, sum_eta }
      head xs :: (delay (λ w . case w of
          in1 e . g (reassoc (in1 e))
        | in2 p . (λ u . g (case u of
              left x . left (both (pr1 p) x)
            | right z . both (left (pr1 p)) z
            | both x z . both (both (pr1 p) x) z)) (pr2 p)) ⧁ select (tail xs) (select d₁ d₂))
    = { sum_eta }
      head xs :: (delay (λ w . case w of
          left x . switch (switch x d₁) d₂
        | right s . g (reassoc (right s))
        | both a b . (λ u . case u of
              in1 f . g (case f of
                  in1 x . left (both a x)
                | in2 z . both (left a) z)
            | in2 q . pr2 q) b) ⧁ select (tail xs) (select d₁ d₂))
    = { sum_eta3 }
      head xs :: (delay (λ w . case w of
          left x . switch (switch x d₁) d₂
        | right s . (case s of left x . switch x d₂ | right z . z | both _ b . b)
        | both _ b . race b) ⧁ select (tail xs) (select d₁ d₂))

/-- The right-hand side of `switch_switch`, unfolded. -/
theorem switch_switch_rhs {A : Typ} (hA : A.Closed) :
    [xs : A.sig, d₁ : Ⓔ A.sig, d₂ : Ⓔ A.sig] ⊢[Δ]
      switch xs ((λ y . case y of left s . switch s d₂
                                    | right s . s
                                    | both _ b . b) ▹ select d₁ d₂)
        = head xs :: (delay (λ w . case w of
              left x . switch {A} x ((λ y . case y of left s . switch {A} s d₂
                                                   | right s . s
                                                   | both _ b . b) ▹ select d₁ d₂)
            | right s . (case s of left x . switch {A} x d₂ | right z . z | both _ b . b)
            | both _ v . (λ y . case y of left s . switch {A} s d₂
                                 | right s . s
                                 | both _ b . b) v)
            ⧁ select (tail xs) (select d₁ d₂)) ⦂ A.sig := by
  eq_calc xs d₁ d₂ ⊢ with
      race := λ y . case y of left s . switch {A} s d₂ | right s . s | both _ b . b,
      D := race ▹ select d₁ d₂,
      k := λ y . case y of left z . switch {A} z D | right d' . d' | both _ b . b,
      m' := λ y . case y of
          in1 e . in1 (case e of in1 a . in1 ((λ x . x) a) | in2 b . in2 (race b))
        | in2 p . both ((λ x . x) (pr1 p)) (race (pr2 p))
      switch xs D
    = { unfold switch fmapE, fmapE_id }
      head xs :: (k ▹ select ((λ x . x) ▹ tail xs) (race ▹ select d₁ d₂))
    = { select_fmapE }
      head xs :: (k ▹ (sel (λ x . x) race ▹ select (tail xs) (select d₁ d₂)))
    = { unfold sel }
      head xs :: (k ▹ (m' ▹ select (tail xs) (select d₁ d₂)))
    = { fmapE_comp }
      head xs :: (comp k m' ▹ select (tail xs) (select d₁ d₂))
    = { unfold comp fmapE, sum_eta3 }
      head xs :: (delay (λ w . case w of
          left x . switch x D
        | right s . (case s of left x . switch x d₂ | right z . z | both _ b . b)
        | both _ b . race b) ⧁ select (tail xs) (select d₁ d₂))

/-- `switch (switch xs d₁) d₂ = switch xs (race ▹ select d₁ d₂)`, by uniqueness of
fixed points: a signal switched twice is switched once, by the `Ⓔ`-value that fires first. -/
theorem switch_switch {A : Typ} (hA : A.Closed) :
    [xs : A.sig, d₁ : Ⓔ A.sig, d₂ : Ⓔ A.sig] ⊢[Δ]
      switch (switch xs d₁) d₂
        = switch xs ((λ y . case y of left s . switch s d₂
                                    | right s . s
                                    | both _ b . b) ▹ select d₁ d₂) ⦂ A.sig := by
  fix_unique ih
  eq_calc xs d₁ d₂ ⊢ with
      race := λ y . case y of left s . switch {A} s d₂ | right s . s | both _ b . b,
      D := race ▹ select d₁ d₂
      switch (switch xs d₁) d₂
    = { switch_switch_lhs }
      head xs :: (delay (λ w . case w of
          left x . switch (switch x d₁) d₂
        | right s . (case s of left x . switch x d₂ | right z . z | both _ b . b)
        | both _ v . race v) ⧁ select (tail xs) (select d₁ d₂))
    = { ih }
      head xs :: (delay (λ w . case w of
          left x . switch x D
        | right s . (case s of left x . switch x d₂ | right z . z | both _ b . b)
        | both _ v . race v) ⧁ select (tail xs) (select d₁ d₂))
    = { switch_switch_rhs }
      switch xs D

-----------------------------------
-- A kept `Ⓔ`-value              --
-----------------------------------

/-- `switch u (g ▹ tail (s :: t)) = switch u (g ▹ t)`, by uniqueness of fixed points and
`keep_cont`, although the two `Ⓔ`-values differ: `switch` uses its `Ⓔ`-value only in the
`select` and, now, in the case `left z`. -/
theorem switch_keep_fmapE {A B : Typ} : A.Closed → B.Closed →
    [u : A.sig, g : B.sig ⟶ A.sig, s : B, t : Ⓔ B.sig] ⊢[Δ]
      switch u (g ▹ tail (s :: t)) = switch u (g ▹ t) ⦂ A.sig := by
  intro hA hB
  fix_unique ih
  eq_calc u g s t ⊢ with
      m := λ y . case y of in1 e . in1 (case e of in1 a . in1 ((λ x . x) a) | in2 b . in2 (g b))
             | in2 p . both ((λ x . x) (pr1 p)) (g (pr2 p))
      switch u (g ▹ tail (s :: t))
    = { unfold switch }
      (λ y . (λ c . head u :: c) (delay (λ w . case w of
          left z . switch z y | right d' . d' | both _ b . b) ⧁ select (tail u) y))
        (g ▹ tail (s :: t))
    = { arg_letIn }
      (λ c . head u :: c) ((λ y . delay (λ w . case w of
          left z . switch z y | right d' . d' | both _ b . b) ⧁ select (tail u) y)
        (g ▹ tail (s :: t)))
    = { beta }
      head u :: ((λ y . delay (λ w . case w of
          left z . switch z y | right d' . d' | both _ b . b) ⧁ select (tail u) y)
        (g ▹ tail (s :: t)))
    = { beta }
      head u :: ((λ e . (λ y . delay (λ w . case w of
          left z . switch z y | right d' . d' | both _ b . b) ⧁ select (tail u) y)
        (g ▹ e)) (tail (s :: t)))
    = { beta }
      head u :: ((λ e . delay (λ w . case w of
          left z . switch z (g ▹ e) | right d' . d' | both _ b . b) ⧁ select (tail u) (g ▹ e))
        (tail (s :: t)))
    = { unfold fmapE, fmapE_id }
      head u :: ((λ e . (λ w . case w of
          left z . switch z (g ▹ e) | right d' . d' | both _ b . b) ▹ select ((λ x . x) ▹ tail u) (g ▹ e))
        (tail (s :: t)))
    = { select_fmapE }
      head u :: ((λ e . (λ w . case w of
          left z . switch z (g ▹ e) | right d' . d' | both _ b . b) ▹ (sel (λ x . x) g ▹ select (tail u) e))
        (tail (s :: t)))
    = { unfold sel }
      head u :: ((λ e . (λ w . case w of
          left z . switch z (g ▹ e) | right d' . d' | both _ b . b) ▹ (m ▹ select (tail u) e))
        (tail (s :: t)))
    = { fmapE_comp }
      head u :: ((λ e . comp (λ w . case w of
          left z . switch z (g ▹ e) | right d' . d' | both _ b . b) m ▹ select (tail u) e)
        (tail (s :: t)))
    = { unfold comp, sum_eta3 }
      head u :: ((λ e . (λ w . case w of
          left z . switch z (g ▹ e) | right d' . g d' | both _ b . g b) ▹ select (tail u) e)
        (tail (s :: t)))
    = { keep_cont }
      head u :: ((λ w . case w of
          left z . switch z (g ▹ tail (s :: t)) | right d' . g d' | both _ b . g b)
        ▹ select (tail u) (tail (s :: t)))
    = { unfold fmapE }
      head u :: (delay (λ w . case w of
          left z . switch z (g ▹ tail (s :: t)) | right d' . g d' | both _ b . g b)
        ⧁ select (tail u) (tail (s :: t)))
    = { ih }
      head u :: (delay (λ w . case w of
          left z . switch z (g ▹ t) | right d' . g d' | both _ b . g b)
        ⧁ select (tail u) (tail (s :: t)))
    = { tail_sig }
      head u :: (delay (λ w . case w of
          left z . switch z (g ▹ t) | right d' . g d' | both _ b . g b)
        ⧁ select (tail u) t)
    = { unfold fmapE }
      head u :: ((λ w . case w of
          left z . switch z (g ▹ t) | right d' . g d' | both _ b . g b)
        ▹ select (tail u) t)
    = { sum_eta3, unfold comp }
      head u :: (comp (λ w . case w of
          left z . switch z (g ▹ t) | right d' . d' | both _ b . b) m ▹ select (tail u) t)
    = { fmapE_comp }
      head u :: ((λ w . case w of
          left z . switch z (g ▹ t) | right d' . d' | both _ b . b) ▹ (m ▹ select (tail u) t))
    = { unfold sel }
      head u :: ((λ w . case w of
          left z . switch z (g ▹ t) | right d' . d' | both _ b . b) ▹ (sel (λ x . x) g ▹ select (tail u) t))
    = { select_fmapE }
      head u :: ((λ w . case w of
          left z . switch z (g ▹ t) | right d' . d' | both _ b . b) ▹ select ((λ x . x) ▹ tail u) (g ▹ t))
    = { fmapE_id, unfold fmapE switch }
      switch u (g ▹ t)

/-- `switch u (tail (s :: t)) = switch u t`: `switch_keep_fmapE` at the identity. -/
theorem switch_keep {A : Typ} : A.Closed →
    [u : A.sig, s : A, t : Ⓔ A.sig] ⊢[Δ] switch u (tail (s :: t)) = switch u t ⦂ A.sig := by
  intro hA
  eq_calc u s t ⊢
      switch u (tail (s :: t))
    = { fmapE_id }
      switch u ((λ x . x) ▹ tail (s :: t))
    = { switch_keep_fmapE }
      switch u ((λ x . x) ▹ t)
    = { fmapE_id }
      switch u t

------------------------------
-- Sampling a switch        --
------------------------------

/-- `sample xs (switch ys d) = switch (sample xs ys) ((λ s . sample xs s) ▹ d)`, by `map_switch`. -/
theorem sample_switch {A B : Typ} : A.Closed → B.Closed →
    [xs : A.sig, ys : B.sig, d : Ⓔ B.sig] ⊢[Δ]
      sample xs (switch ys d) = switch (sample xs ys) ((λ s . sample xs s) ▹ d) ⦂ (A ⨂ B).sig := by
  intro hA hB
  eq_calc xs ys d ⊢
      sample xs (switch ys d)
    = { unfold sample, map_switch }
      switch (map (λ y . (head xs, y)) ys) (map (λ y . (head xs, y)) ▹ d)
    = { unfold sample map }
      switch (sample xs ys) ((λ s . sample xs s) ▹ d)

-----------------------------------
-- Signals that are never updated --
-----------------------------------

/-- `switchS xs d = switchR xs ((λ f . const f) ▹ d)`, by uniqueness of fixed points. -/
theorem switchS_as_switchR {A : Typ} : A.Closed →
    [xs : A.sig, d : Ⓔ (A ⟶ A.sig)] ⊢[Δ]
      switchS xs d = switchR xs ((λ f . const f) ▹ d) ⦂ A.sig := by
  intro hA
  fix_unique ih
  eq_calc xs d ⊢ with
      D := delay (λ f . const {A ⟶ A.sig} f) ⧁ d,
      m := λ w . case w of in1 e . in1 (case e of in1 a . in1 a | in2 b . in2 (const {A ⟶ A.sig} b))
             | in2 p . both (pr1 p) (const {A ⟶ A.sig} (pr2 p))
      switchS xs d
    = { unfold switchS }
      let x = head xs in x :: (delay (λ y . case y of left u . switchS u d
             | right u . u x
             | both _ v . v x) ⧁ select (tail xs) d)
    = { ih }
      let x = head xs in x :: (delay (λ y . case y of
          left u . switchR u ((λ f . const f) ▹ d)
        | right u . u x
        | both _ x₂ . x₂ x) ⧁ select (tail xs) d)
    = { unfold fmapE, switchR_never }
      let x = head xs in x :: (delay (λ y . case y of
          left u . switchR u D
        | right u . switchR (u x) never
        | both _ b . switchR (b x) never) ⧁ select (tail xs) d)
    = { unfold const, tail_never }
      let x = head xs in x :: (delay (λ y . case y of
          left u . switchR u D
        | right u . switchR ((head (const u)) x) (tail (const u))
        | both _ b . switchR ((head (const b)) x) (tail (const b))) ⧁ select (tail xs) d)
    = { sum_eta3, unfold fmapE comp }
      let x = head xs in x :: (comp (λ w . case w of left u . switchR u D
                                                   | right u . switchR ((head u) x) (tail u) | both _ b . switchR ((head b) x) (tail b)) m
        ▹ select (tail xs) d)
    = { fmapE_comp }
      let x = head xs in x :: ((λ w . case w of left u . switchR u D
                                              | right u . switchR ((head u) x) (tail u) | both _ b . switchR ((head b) x) (tail b))
        ▹ (m ▹ select (tail xs) d))
    = { unfold sel }
      let x = head xs in x :: ((λ w . case w of left u . switchR u D
                                              | right u . switchR ((head u) x) (tail u) | both _ b . switchR ((head b) x) (tail b))
        ▹ (sel (λ v . v) (λ f . const f) ▹ select (tail xs) d))
    = { select_fmapE }
      let x = head xs in x :: ((λ w . case w of left u . switchR u D
                                              | right u . switchR ((head u) x) (tail u) | both _ b . switchR ((head b) x) (tail b))
        ▹ select ((λ v . v) ▹ tail xs) ((λ f . const f) ▹ d))
    = { fmapE_id, unfold fmapE switchR }
      switchR xs ((λ f . const f) ▹ d)

end Equality
