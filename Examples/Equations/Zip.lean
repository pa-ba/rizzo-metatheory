import Examples.Equations.Scan
import Examples.Equations.Sample

/-!
Laws for `zip` and `zipWith`, derived in the equational theory.

`zipWith` keeps a signal where only the other was updated, so it cannot be unfolded
at a signal that is not a variable. Such laws are proved for signals allocated from
stable terms (`keepS`) and instantiated at variables by `sig_eta`. Calculations write
`swap`/`reassoc` out as `λ`s: the combinators `Term.swap`/`Term.reassoc` cost ≈ 40% more.
-/

open Term Typ EqCalc

variable {Δ : ChanCtx}

namespace Equality

open RizzoNotation

/-- `zip xs ys = zipWith (λ x y . (x, y)) xs ys`, by uniqueness of fixed points. -/
theorem zip_as_zipWith {A B : Typ} : A.Closed → B.Closed →
    [xs : A.sig, ys : B.sig] ⊢[Δ] zip xs ys = zipWith (λ x y . (x, y)) xs ys ⦂ (A ⨂ B).sig := by
  intro hA hB
  fix_unique ih
  eq_calc xs ys ⊢ with
      k := λ w . case w of left z . zip {A} {B} z ys
             | right z . zip {A} {B} xs z
             | both a b . zip {A} {B} a b,
      k' := λ w . case w of
               left z . zipWith {A ⨂ B} (λ x y . (x, y)) z ys
             | right z . zipWith {A ⨂ B} (λ x y . (x, y)) xs z
             | both a b . zipWith {A ⨂ B} (λ x y . (x, y)) a b
      zip xs ys
    = { unfold zip }
      (head xs, head ys) :: (delay k ⧁ select (tail xs) (tail ys))
    = { ih }
      (head xs, head ys) :: (delay k' ⧁ select (tail xs) (tail ys))
    = { unfold zipWith }
      zipWith (λ x y . (x, y)) xs ys

/-- `map g (zipWith f xs ys) = zipWith (λ x y . g (f x y)) xs ys`, by uniqueness of fixed points. -/
theorem map_zipWith {A B C D : Typ} : A.Closed → B.Closed → C.Closed → D.Closed →
    [f : A ⟶ B ⟶ C, g : C ⟶ D, xs : A.sig, ys : B.sig] ⊢[Δ]
      map g (zipWith f xs ys) = zipWith (λ x y . g (f x y)) xs ys ⦂ D.sig := by
  intro hA hB hC hD
  fix_unique ih
  eq_calc f g xs ys ⊢ with
      k := λ w . case w of
               left z . zipWith {C} f z ys
             | right z . zipWith {C} f xs z
             | both a b . zipWith {C} f a b,
      k' := λ w . case w of
               left z . zipWith {D} (λ x y . g (f x y)) z ys
             | right z . zipWith {D} (λ x y . g (f x y)) xs z
             | both a b . zipWith {D} (λ x y . g (f x y)) a b
      map g (zipWith f xs ys)
    = { unfold map zipWith }
      (λ a . g a :: (delay (map g) ⧁ tail (a :: (delay k ⧁ select (tail xs) (tail ys)))))
        (f (head xs) (head ys))
    = { tail_sig }
      (λ a . g a :: (delay (map g) ⧁ (delay k ⧁ select (tail xs) (tail ys)))) (f (head xs) (head ys))
    = { unfold fmapE }
      g (f (head xs) (head ys)) :: (map g ▹ (k ▹ select (tail xs) (tail ys)))
    = { fmapE_comp }
      g (f (head xs) (head ys)) :: (comp (map g) k ▹ select (tail xs) (tail ys))
    = { unfold comp fmapE, sum_eta3 }
      g (f (head xs) (head ys)) :: (delay (λ w . case w of
          left z . map g (zipWith f z ys)
        | right z . map g (zipWith f xs z)
        | both x y . map g (zipWith f x y)) ⧁ select (tail xs) (tail ys))
    = { ih }
      g (f (head xs) (head ys)) :: (delay k' ⧁ select (tail xs) (tail ys))
    = { unfold zipWith }
      zipWith (λ x y . g (f x y)) xs ys

/-- `map f (zip xs ys) = zipWith (λ x y . f (x, y)) xs ys`: `map_zipWith` at the pairing function. -/
theorem map_zip {A B C : Typ} : A.Closed → B.Closed → C.Closed →
    [f : (A ⨂ B) ⟶ C, xs : A.sig, ys : B.sig] ⊢[Δ]
      map f (zip xs ys) = zipWith (λ x y . f (x, y)) xs ys ⦂ C.sig := by
  intro hA hB hC
  eq_calc f xs ys ⊢
      map f (zip xs ys)
    = { zip_as_zipWith }
      map f (zipWith (λ x y . (x, y)) xs ys)
    = { map_zipWith }
      zipWith (λ x y . f ((λ x y . (x, y)) x y)) xs ys
    = { beta }
      zipWith (λ x y . f (x, y)) xs ys

/-- `zipWith (λ x y . f x y) xs ys = zipWith f xs ys`: `map_zipWith` at the identity. `λ x y . f x y = f`
itself would need η at the application `f x`, which is not stable. -/
theorem zipWith_eta {A B C : Typ} : A.Closed → B.Closed → C.Closed →
    [f : A ⟶ B ⟶ C, xs : A.sig, ys : B.sig] ⊢[Δ]
      zipWith (λ x y . f x y) xs ys = zipWith f xs ys ⦂ C.sig := by
  intro hA hB hC
  eq_calc f xs ys ⊢
      zipWith (λ x y . f x y) xs ys
    = { beta }
      zipWith (λ x y . (λ z . z) (f x y)) xs ys
    = { map_zipWith }
      map (λ z . z) (zipWith f xs ys)
    = { map_id_var }
      zipWith f xs ys

/-- `zipWith f xs ys = map (λ p . f (pr1 p) (pr2 p)) (zip xs ys)`: not an instance of `map_zip`,
which gives `zipWith (λ x y . f x y)`; `zipWith_eta` bridges the gap. -/
theorem zipWith_as_map {A B C : Typ} : A.Closed → B.Closed → C.Closed →
    [f : A ⟶ B ⟶ C, xs : A.sig, ys : B.sig] ⊢[Δ]
      zipWith f xs ys = map (λ p . f (pr1 p) (pr2 p)) (zip xs ys) ⦂ C.sig := by
  intro hA hB hC
  eq_calc f xs ys ⊢
      zipWith f xs ys
    = { zipWith_eta, beta }
      zipWith (λ x y . (λ p . f (pr1 p) (pr2 p)) (x, y)) xs ys
    = { map_zip }
      map (λ p . f (pr1 p) (pr2 p)) (zip xs ys)

----------------------------------
-- With `select` rules          --
----------------------------------

/-- `zipWith f xs ys = zipWith (λ y x . f x y) ys xs`, by uniqueness of fixed points (`select_comm_fmapE`). -/
theorem zipWith_comm {A B C : Typ} : A.Closed → B.Closed → C.Closed →
    [f : A ⟶ B ⟶ C, xs : A.sig, ys : B.sig] ⊢[Δ]
      zipWith f xs ys = zipWith (λ y x . f x y) ys xs ⦂ C.sig := by
  intro hA hB hC
  fix_unique ih
  eq_calc f xs ys ⊢ with
      k := λ w . case w of
               left z . zipWith {C} f z ys
             | right z . zipWith {C} f xs z
             | both a b . zipWith {C} f a b,
      swap := λ y . case y of in1 e . in1 (case e of in1 x . in2 x | in2 x . in1 x) | in2 p . both (pr2 p) (pr1 p),
      k' := λ w . case w of
               left z . zipWith {C} (λ y x . f x y) z xs
             | right z . zipWith {C} (λ y x . f x y) ys z
             | both a b . zipWith {C} (λ y x . f x y) a b
      zipWith f xs ys
    = { unfold zipWith fmapE, select_comm_fmapE }
      f (head xs) (head ys) :: (k ▹ (swap ▹ select (tail ys) (tail xs)))
    = { fmapE_comp }
      f (head xs) (head ys) :: (comp k swap ▹ select (tail ys) (tail xs))
    = { unfold comp fmapE, sum_eta3 }
      f (head xs) (head ys) :: (delay (λ w . case w of
          left x . zipWith f xs x
        | right x . zipWith f x ys
        | both a b . zipWith f b a) ⧁ select (tail ys) (tail xs))
    = { ih }
      f (head xs) (head ys) :: (delay k' ⧁ select (tail ys) (tail xs))
    = { unfold zipWith }
      zipWith (λ y x . f x y) ys xs

/-- `zip ys xs = map (λ p . (pr2 p, pr1 p)) (zip xs ys)`: `zipWith_comm` and `map_zip`. -/
theorem zip_comm {A B : Typ} : A.Closed → B.Closed →
    [xs : A.sig, ys : B.sig] ⊢[Δ] zip ys xs = map (λ p . (pr2 p, pr1 p)) (zip xs ys) ⦂ (B ⨂ A).sig := by
  intro hA hB
  eq_calc xs ys ⊢
      zip ys xs
    = { zip_as_zipWith }
      zipWith (λ x y . (x, y)) ys xs
    = { zipWith_comm }
      zipWith (λ y x . (λ x y . (x, y)) x y) xs ys
    = { beta }
      zipWith (λ y x . (λ p . (pr2 p, pr1 p)) (y, x)) xs ys
    = { map_zip }
      map (λ p . (pr2 p, pr1 p)) (zip xs ys)

----------------------------------
-- Signals allocated from       --
-- stable terms                 --
----------------------------------

/-- `zipWith f (s :: t) ys = f s (head ys) :: (k ▹ select t (tail ys))` for stable `s`, `t`,
with `k` holding the signal allocated anew (`keepS_fnL`). The branches are written as functions
applied to the pattern variables, the form `keepS_fnL` is stated for. -/
theorem zipWith_sigL {A B C : Typ} (hA : A.Closed) (hB : B.Closed) (hC : C.Closed) :
    [f : A ⟶ B ⟶ C, s : A, t : Ⓔ A.sig, ys : B.sig] ⊢[Δ]
      zipWith f (s :: t) ys
        = f s (head ys) :: (delay (λ w . case w of
            left z . zipWith {C} f z ys
          | right z . zipWith {C} f (s :: t) z
          | both x y . zipWith {C} f x y) ⧁ select t (tail ys)) ⦂ C.sig := by
  eq_calc f s t ys ⊢
      zipWith f (s :: t) ys
    = { unfold zipWith }
      (λ c . (λ h . f s (head ys) :: h) (delay (λ w . case w of
          left z . zipWith f z ys
        | right z . zipWith f c z
        | both x y . zipWith f x y)
        ⧁ select (tail c) (tail ys))) (s :: t)
    = { arg_letIn }
      (λ h . f s (head ys) :: h) ((λ c . delay (λ w . case w of
          left z . zipWith f z ys
        | right z . zipWith f c z
        | both x y . zipWith f x y)
        ⧁ select (tail c) (tail ys)) (s :: t))
    = { unfold fmapE }
      (λ _ . f s (head ys)) unit :: ((λ c . (λ w . case w of
          in1 u . (case u of in1 z . (λ z . zipWith f z ys) z | in2 x . (λ x c . zipWith f c x) x c)
        | in2 p . (λ p . zipWith f (pr1 p) (pr2 p)) p)
        ▹ select (tail c) ((λ _ . tail ys) unit)) (s :: t))
    = { keepS_fnL }
      (λ _ . f s (head ys)) unit :: ((λ w . case w of
          in1 u . (case u of in1 z . (λ z . zipWith f z ys) z | in2 x . (λ x c . zipWith f c x) x (s :: t))
        | in2 p . (λ p . zipWith f (pr1 p) (pr2 p)) p)
        ▹ select (tail (s :: t)) ((λ _ . tail ys) unit))
    = { unfold fmapE }
      f s (head ys) :: (delay (λ w . case w of
          left z . zipWith f z ys
        | right z . zipWith f (s :: t) z
        | both x y . zipWith f x y)
        ⧁ select (tail (s :: t)) (tail ys))
    = { tail_sig }
      f s (head ys) :: (delay (λ w . case w of
          left z . zipWith f z ys
        | right z . zipWith f (s :: t) z
        | both x y . zipWith f x y)
        ⧁ select t (tail ys))

/-- `zipWith f (s₁ :: t₁) (s₂ :: t₂) = f s₁ s₂ :: (k ▹ select t₁ t₂)`, `k` holding each signal
allocated anew: `zipWith_sigL` and `keepS_fn`. -/
theorem zipWith_sig {A B C : Typ} (hA : A.Closed) (hB : B.Closed) (hC : C.Closed) :
    [f : A ⟶ B ⟶ C, s₁ : A, t₁ : Ⓔ A.sig, s₂ : B, t₂ : Ⓔ B.sig] ⊢[Δ]
      zipWith f (s₁ :: t₁) (s₂ :: t₂)
        = f s₁ s₂ :: (delay (λ w . case w of
            left z . zipWith {C} f z (s₂ :: t₂)
          | right z . zipWith {C} f (s₁ :: t₁) z
          | both x y . zipWith {C} f x y) ⧁ select t₁ t₂) ⦂ C.sig := by
  eq_calc f s₁ t₁ s₂ t₂ ⊢
      zipWith f (s₁ :: t₁) (s₂ :: t₂)
    = { zipWith_sigL }
      (λ b . f s₁ (head b) :: (delay (λ w . case w of
          left z . zipWith f z b
        | right z . zipWith f (s₁ :: t₁) z
        | both x y . zipWith f x y)
        ⧁ select t₁ (tail b))) (s₂ :: t₂)
    = { beta }
      (λ c . (λ hh . f s₁ s₂ :: hh) (delay (λ w . case w of
          left z . zipWith f z c
        | right z . zipWith f (s₁ :: t₁) z
        | both x y . zipWith f x y)
        ⧁ select t₁ (tail c))) (s₂ :: t₂)
    = { arg_letIn }
      (λ hh . f s₁ s₂ :: hh) ((λ c . delay (λ w . case w of
          left z . zipWith f z c
        | right z . zipWith f (s₁ :: t₁) z
        | both x y . zipWith f x y)
        ⧁ select t₁ (tail c)) (s₂ :: t₂))
    = { unfold fmapE }
      (λ _ . f s₁ s₂) unit :: ((λ c . (λ w . case w of
          in1 u . (case u of in1 x . (λ x c . zipWith f x c) x c | in2 z . (λ z . zipWith f (s₁ :: t₁) z) z)
        | in2 p . (λ p . zipWith f (pr1 p) (pr2 p)) p)
        ▹ select ((λ _ . t₁) unit) (tail c)) (s₂ :: t₂))
    = { keepS_fn }
      (λ _ . f s₁ s₂) unit :: ((λ w . case w of
          in1 u . (case u of in1 x . (λ x c . zipWith f x c) x (s₂ :: t₂) | in2 z . (λ z . zipWith f (s₁ :: t₁) z) z)
        | in2 p . (λ p . zipWith f (pr1 p) (pr2 p)) p)
        ▹ select ((λ _ . t₁) unit) (tail (s₂ :: t₂)))
    = { unfold fmapE }
      f s₁ s₂ :: (delay (λ w . case w of
          left z . zipWith f z (s₂ :: t₂)
        | right z . zipWith f (s₁ :: t₁) z
        | both x y . zipWith f x y)
        ⧁ select t₁ (tail (s₂ :: t₂)))
    = { tail_sig }
      f s₁ s₂ :: (delay (λ w . case w of
          left z . zipWith f z (s₂ :: t₂)
        | right z . zipWith f (s₁ :: t₁) z
        | both x y . zipWith f x y)
        ⧁ select t₁ t₂)

/-- `zip (s₁ :: t₁) (s₂ :: t₂) = (s₁, s₂) :: (k ▹ select t₁ t₂)`: `zipWith_sig` at the pairing function. -/
theorem zip_sig {A B : Typ} (hA : A.Closed) (hB : B.Closed) :
    [s₁ : A, t₁ : Ⓔ A.sig, s₂ : B, t₂ : Ⓔ B.sig] ⊢[Δ]
      zip (s₁ :: t₁) (s₂ :: t₂)
        = (s₁, s₂) :: (delay (λ w . case w of
            left z . zip {A} {B} z (s₂ :: t₂)
          | right z . zip {A} {B} (s₁ :: t₁) z
          | both x y . zip {A} {B} x y) ⧁ select t₁ t₂) ⦂ (A ⨂ B).sig := by
  eq_calc s₁ t₁ s₂ t₂ ⊢
      zip (s₁ :: t₁) (s₂ :: t₂)
    = { zip_as_zipWith }
      zipWith (λ x y . (x, y)) (s₁ :: t₁) (s₂ :: t₂)
    = { zipWith_sig }
      (λ x y . (x, y)) s₁ s₂ :: (delay (λ w . case w of
          left z . zipWith (λ x y . (x, y)) z (s₂ :: t₂)
        | right z . zipWith (λ x y . (x, y)) (s₁ :: t₁) z
        | both a b . zipWith (λ x y . (x, y)) a b) ⧁ select t₁ t₂)
    = { beta, zip_as_zipWith }
      (s₁, s₂) :: (delay (λ w . case w of
          left z . zip z (s₂ :: t₂)
        | right z . zip (s₁ :: t₁) z
        | both a b . zip a b) ⧁ select t₁ t₂)

----------------------------------
-- Two maps of one signal       --
----------------------------------

/-- `zipWith f (map g xs) (map h xs) = map (λ x . f (g x) (h x)) xs`, by uniqueness of fixed
points: both maps tick with `xs`, so only the `both` branch runs. -/
theorem zipWith_map_map {A B C D : Typ} : A.Closed → B.Closed → C.Closed → D.Closed →
    [f : B ⟶ C ⟶ D, g : A ⟶ B, h : A ⟶ C, xs : A.sig] ⊢[Δ]
      zipWith f (map g xs) (map h xs) = map (λ x . f (g x) (h x)) xs ⦂ D.sig := by
  intro hA hB hC hD
  fix_unique ih
  eq_calc f g h xs ⊢
      zipWith f (map g xs) (map h xs)
    = { unfold map }
      zipWith f (g (head xs) :: (delay (map g) ⧁ tail xs)) (h (head xs) :: (delay (map h) ⧁ tail xs))
    = { beta }
      let x = head xs in let a = g x in let b = h x in
        zipWith f (a :: (delay (map g) ⧁ tail xs)) (b :: (delay (map h) ⧁ tail xs))
    = { zipWith_sig }
      let x = head xs in let a = g x in let b = h x in
        f a b :: (delay (λ w . case w of
            left z . zipWith f z (b :: (delay (map h) ⧁ tail xs))
          | right z . zipWith f (a :: (delay (map g) ⧁ tail xs)) z
          | both u v . zipWith f u v) ⧁ select (delay (map g) ⧁ tail xs) (delay (map h) ⧁ tail xs))
    = { unfold fmapE }
      let x = head xs in let a = g x in let b = h x in
        f a b :: ((λ w . case w of
            left z . zipWith f z (b :: (delay (map h) ⧁ tail xs))
          | right z . zipWith f (a :: (delay (map g) ⧁ tail xs)) z
          | both u v . zipWith f u v) ▹ select (map g ▹ tail xs) (map h ▹ tail xs))
    = { select_fmapE }
      let x = head xs in let a = g x in let b = h x in
        f a b :: ((λ w . case w of
            left z . zipWith f z (b :: (delay (map h) ⧁ tail xs))
          | right z . zipWith f (a :: (delay (map g) ⧁ tail xs)) z
          | both u v . zipWith f u v) ▹ (sel (map g) (map h) ▹ select (tail xs) (tail xs)))
    = { select_diag_tail_fmapE }
      let x = head xs in let a = g x in let b = h x in
        f a b :: ((λ w . case w of
            left z . zipWith f z (b :: (delay (map h) ⧁ tail xs))
          | right z . zipWith f (a :: (delay (map g) ⧁ tail xs)) z
          | both u v . zipWith f u v) ▹ (sel (map g) (map h) ▹ ((λ y . both y y) ▹ tail xs)))
    = { fmapE_comp }
      let x = head xs in let a = g x in let b = h x in
        f a b :: ((λ w . case w of
            left z . zipWith f z (b :: (delay (map h) ⧁ tail xs))
          | right z . zipWith f (a :: (delay (map g) ⧁ tail xs)) z
          | both u v . zipWith f u v) ▹ (comp (sel (map g) (map h)) (λ y . both y y) ▹ tail xs))
    = { unfold comp sel }
      let x = head xs in let a = g x in let b = h x in
        f a b :: ((λ w . case w of
            left z . zipWith f z (b :: (delay (map h) ⧁ tail xs))
          | right z . zipWith f (a :: (delay (map g) ⧁ tail xs)) z
          | both u v . zipWith f u v) ▹ ((λ y . both (map g y) (map h y)) ▹ tail xs))
    = { fmapE_comp }
      let x = head xs in let a = g x in let b = h x in
        f a b :: (comp (λ w . case w of
            left z . zipWith f z (b :: (delay (map h) ⧁ tail xs))
          | right z . zipWith f (a :: (delay (map g) ⧁ tail xs)) z
          | both u v . zipWith f u v) (λ y . both (map g y) (map h y)) ▹ tail xs)
    = { unfold comp fmapE }
      let x = head xs in let a = g x in let b = h x in
        f a b :: (delay (λ y . zipWith f (map g y) (map h y)) ⧁ tail xs)
    = { ih }
      let x = head xs in let a = g x in let b = h x in
        f a b :: (delay (λ y . map (λ x . f (g x) (h x)) y) ⧁ tail xs)
    = { beta }
      let x = head xs in let a = g x in f a (h x) :: (delay (λ y . map (λ x . f (g x) (h x)) y) ⧁ tail xs)
    = { beta }
      let x = head xs in f (g x) (h x) :: (delay (λ y . map (λ x . f (g x) (h x)) y) ⧁ tail xs)
    = { beta }
      f (g (head xs)) (h (head xs)) :: (delay (λ y . map (λ x . f (g x) (h x)) y) ⧁ tail xs)
    = { unfold map }
      f (g (head xs)) (h (head xs)) :: (delay (map (λ x . f (g x) (h x))) ⧁ tail xs)
    = { unfold map }
      map (λ x . f (g x) (h x)) xs

/-- `zipWith f xs xs = map (λ x . f x x) xs`: `zipWith_map_map` at the identity. -/
theorem zipWith_self {A C : Typ} : A.Closed → C.Closed →
    [f : A ⟶ A ⟶ C, xs : A.sig] ⊢[Δ] zipWith f xs xs = map (λ x . f x x) xs ⦂ C.sig := by
  intro hA hC
  eq_calc f xs ⊢
      zipWith f xs xs
    = { map_id_var }
      zipWith f (map (λ x . x) xs) (map (λ x . x) xs)
    = { zipWith_map_map }
      map (λ x . f ((λ x . x) x) ((λ x . x) x)) xs
    = { beta }
      map (λ x . f x x) xs

/-- `zip xs xs = map (λ x . (x, x)) xs`: `zipWith_self` at the pairing function. -/
theorem zip_self {A : Typ} : A.Closed →
    [xs : A.sig] ⊢[Δ] zip xs xs = map (λ x . (x, x)) xs ⦂ (A ⨂ A).sig := by
  intro hA
  eq_calc xs ⊢
      zip xs xs
    = { zip_as_zipWith }
      zipWith (λ x y . (x, y)) xs xs
    = { zipWith_self }
      map (λ x . (λ x y . (x, y)) x x) xs
    = { beta }
      map (λ x . (x, x)) xs

----------------------------------
-- A signal and a map of itself --
----------------------------------

/-- `zipWith f xs (map g xs) = map (λ x . f x (g x)) xs`: `zipWith_map_map` at the identity. -/
theorem zipWith_self_map {A B C : Typ} : A.Closed → B.Closed → C.Closed →
    [f : A ⟶ B ⟶ C, g : A ⟶ B, xs : A.sig] ⊢[Δ]
      zipWith f xs (map g xs) = map (λ x . f x (g x)) xs ⦂ C.sig := by
  intro hA hB hC
  eq_calc f g xs ⊢
      zipWith f xs (map g xs)
    = { map_id_var }
      zipWith f (map (λ x . x) xs) (map g xs)
    = { zipWith_map_map }
      map (λ x . f ((λ x . x) x) (g x)) xs
    = { beta }
      map (λ x . f x (g x)) xs

/-- `zipWith f (map g xs) xs = map (λ x . f (g x) x) xs`: `zipWith_map_map` at the identity. -/
theorem zipWith_map_self {A B C : Typ} : A.Closed → B.Closed → C.Closed →
    [f : B ⟶ A ⟶ C, g : A ⟶ B, xs : A.sig] ⊢[Δ]
      zipWith f (map g xs) xs = map (λ x . f (g x) x) xs ⦂ C.sig := by
  intro hA hB hC
  eq_calc f g xs ⊢
      zipWith f (map g xs) xs
    = { map_id_var }
      zipWith f (map g xs) (map (λ x . x) xs)
    = { zipWith_map_map }
      map (λ x . f (g x) ((λ x . x) x)) xs
    = { beta }
      map (λ x . f (g x) x) xs

/-- `zip xs (map g xs) = map (λ x . (x, g x)) xs`: `zipWith_self_map` at the pairing function. -/
theorem zip_self_map {A B : Typ} : A.Closed → B.Closed →
    [g : A ⟶ B, xs : A.sig] ⊢[Δ] zip xs (map g xs) = map (λ x . (x, g x)) xs ⦂ (A ⨂ B).sig := by
  intro hA hB
  eq_calc g xs ⊢
      zip xs (map g xs)
    = { zip_as_zipWith }
      zipWith (λ x y . (x, y)) xs (map g xs)
    = { zipWith_self_map }
      map (λ x . (λ x y . (x, y)) x (g x)) xs
    = { beta }
      map (λ x . (x, g x)) xs

----------------------------------
-- Unzipping a signal of pairs  --
----------------------------------

/-- `map (λ p . (pr1 p, pr2 p)) ps = ps`: Prod-Eta under the `λ`, then `map_id_var`. -/
theorem map_prod_eta {A B : Typ} : A.Closed → B.Closed →
    [ps : (A ⨂ B).sig] ⊢[Δ] map (λ p . (pr1 p, pr2 p)) ps = ps ⦂ (A ⨂ B).sig := by
  intro hA hB
  eq_calc ps ⊢
      map (λ p . (pr1 p, pr2 p)) ps
    = { prod_eta }
      map (λ p . p) ps
    = { map_id_var }
      ps

/-- `zipWith f (map (λ p . pr1 p) ps) (map (λ p . pr2 p) ps) = map (λ p . f (pr1 p) (pr2 p)) ps`:
both maps tick with `ps`; `zipWith_map_map` at the projections. -/
theorem zipWith_unzip {A B C : Typ} : A.Closed → B.Closed → C.Closed →
    [f : A ⟶ B ⟶ C, ps : (A ⨂ B).sig] ⊢[Δ]
      zipWith f (map (λ p . pr1 p) ps) (map (λ p . pr2 p) ps) = map (λ p . f (pr1 p) (pr2 p)) ps
        ⦂ C.sig := by
  intro hA hB hC
  eq_calc f ps ⊢
      zipWith f (map (λ p . pr1 p) ps) (map (λ p . pr2 p) ps)
    = { zipWith_map_map }
      map (λ x . f ((λ p . pr1 p) x) ((λ p . pr2 p) x)) ps
    = { beta }
      map (λ p . f (pr1 p) (pr2 p)) ps

/-- `zip (map (λ p . pr1 p) ps) (map (λ p . pr2 p) ps) = ps`: `zipWith_unzip` at the pairing
function and `map_prod_eta`. -/
theorem zip_unzip {A B : Typ} : A.Closed → B.Closed →
    [ps : (A ⨂ B).sig] ⊢[Δ] zip (map (λ p . pr1 p) ps) (map (λ p . pr2 p) ps) = ps ⦂ (A ⨂ B).sig := by
  intro hA hB
  eq_calc ps ⊢
      zip (map (λ p . pr1 p) ps) (map (λ p . pr2 p) ps)
    = { zip_as_zipWith }
      zipWith (λ x y . (x, y)) (map (λ p . pr1 p) ps) (map (λ p . pr2 p) ps)
    = { zipWith_unzip }
      map (λ p . (λ x y . (x, y)) (pr1 p) (pr2 p)) ps
    = { beta }
      map (λ p . (pr1 p, pr2 p)) ps
    = { map_prod_eta }
      ps

----------------------------------
-- Associativity                --
----------------------------------

/-- The left-hand side of `zipWith_assoc_sig`, unfolded over `select ex (select ey ez)`. -/
theorem zipWith_assoc_lhs {A B C D : Typ} (hA : A.Closed) (hB : B.Closed) (hC : C.Closed)
    (hD : D.Closed) :
    [g : (A ⨂ B) ⟶ C ⟶ D, x₀ : A, ex : Ⓔ A.sig, y₀ : B, ey : Ⓔ B.sig, z₀ : C, ez : Ⓔ C.sig] ⊢[Δ]
      zipWith g (zip (x₀ :: ex) (y₀ :: ey)) (z₀ :: ez)
        = g (x₀, y₀) z₀ :: (delay (λ w . case w of
            left x . zipWith {D} g (zip {A} {B} x (y₀ ::{B} ey)) (z₀ ::{C} ez)
          | right s . (case s of
                  left y . zipWith {D} g (zip {A} {B} (x₀ ::{A} ex) y) (z₀ ::{C} ez)
                | right z . zipWith {D} g (zip {A} {B} (x₀ ::{A} ex) (y₀ ::{B} ey)) z
                | both y z . zipWith {D} g (zip {A} {B} (x₀ ::{A} ex) y) z)
          | both x s . (λ u . case u of
                left y . zipWith {D} g (zip {A} {B} x y) (z₀ ::{C} ez)
              | right z . zipWith {D} g (zip {A} {B} x (y₀ ::{B} ey)) z
              | both a b . zipWith {D} g (zip {A} {B} x a) b) s)
          ⧁ select ex (select ey ez)) ⦂ D.sig := by
  eq_calc g x₀ ex y₀ ey z₀ ez ⊢ with
      X := x₀ ::{A} ex,
      Y := y₀ ::{B} ey,
      Z := z₀ ::{C} ez,
      kXY := λ w . case w of
          left z . zip {A} {B} z Y
        | right z . zip {A} {B} X z
        | both x y . zip {A} {B} x y,
      TXY := delay kXY ⧁ select ex ey,
      kO := λ w . case w of
          left z . zipWith {D} g z Z
        | right z . zipWith {D} g ((x₀, y₀) ::{A ⨂ B} TXY) z
        | both x y . zipWith {D} g x y,
      mL := λ y . case y of
          in1 e . in1 (case e of in1 a . in1 (kXY a) | in2 b . in2 ((λ x . x) b))
        | in2 p . both (kXY (pr1 p)) ((λ x . x) (pr2 p)),
      reassoc := λ y . case y of
          left a . left (left a)
        | right s . (case s of
              left b . left (right b) | right c . right c | both b c . both (right b) c)
        | both a s . (case s of
              left b . left (both a b) | right c . both (left a) c | both b c . both (both a b) c)
      zipWith g (zip X Y) Z
    = { zip_sig }
      zipWith g ((x₀, y₀) :: TXY) Z
    = { zipWith_sig }
      g (x₀, y₀) z₀ :: (delay kO ⧁ select TXY ez)
    = { unfold fmapE, fmapE_id }
      g (x₀, y₀) z₀ :: (kO ▹ select (kXY ▹ select ex ey) ((λ x . x) ▹ ez))
    = { select_fmapE }
      g (x₀, y₀) z₀ :: (kO ▹ (sel kXY (λ x . x) ▹ select (select ex ey) ez))
    = { unfold sel, select_assoc_fmapE }
      g (x₀, y₀) z₀ :: (kO ▹ (mL ▹ (reassoc ▹ select ex (select ey ez))))
    = { fmapE_comp }
      g (x₀, y₀) z₀ :: (kO ▹ (comp mL reassoc ▹ select ex (select ey ez)))
    = { unfold comp }
      g (x₀, y₀) z₀ :: (kO ▹ ((λ v . mL (reassoc v)) ▹ select ex (select ey ez)))
    = { fmapE_comp }
      g (x₀, y₀) z₀ :: (comp kO (λ v . mL (reassoc v)) ▹ select ex (select ey ez))
    = { unfold comp fmapE, sum_eta3 }
      g (x₀, y₀) z₀ :: (delay (λ w . case w of
          left x . zipWith g (zip x Y) Z
        | right s . kO (mL (reassoc (right s)))
        | both a b . (λ u . kO (mL (case u of
              left x . left (both a x)
            | right z . both (left a) z
            | both x₁ x₂ . both (both a x₁) x₂))) b)
        ⧁ select ex (select ey ez))
    = { sum_eta }
      g (x₀, y₀) z₀ :: (delay (λ w . case w of
          left x . zipWith g (zip x Y) Z
        | right s . (case s of
                in1 f . kO (mL (reassoc (right (in1 f))))
              | in2 q . zipWith g (zip X (pr1 q)) (pr2 q))
        | both a b . (λ u . kO (mL (case u of
              left x . left (both a x)
            | right z . both (left a) z
            | both x₁ x₂ . both (both a x₁) x₂))) b)
        ⧁ select ex (select ey ez))
    = { sum_eta }
      g (x₀, y₀) z₀ :: (delay (λ w . case w of
          left x . zipWith g (zip x Y) Z
        | right s . (case s of
                left y . zipWith g (zip X y) Z
              | right z . zipWith g ((x₀, y₀) :: TXY) z
              | both a b . zipWith g (zip X a) b)
        | both a b . (λ u . case u of
              in1 f . kO (mL (case f of
                  in1 x . left (both a x)
                | in2 z . both (left a) z))
            | in2 q . zipWith g (zip a (pr1 q)) (pr2 q)) b)
        ⧁ select ex (select ey ez))
    = { sum_eta, zip_sig }
      g (x₀, y₀) z₀ :: (delay (λ w . case w of
          left x . zipWith g (zip x Y) Z
        | right s . (case s of
                left y . zipWith g (zip X y) Z
              | right z . zipWith g (zip X Y) z
              | both a b . zipWith g (zip X a) b)
        | both x s . (λ u . case u of
              left y . zipWith g (zip x y) Z
            | right z . zipWith g (zip x Y) z
            | both x₁ x₂ . zipWith g (zip x x₁) x₂) s)
        ⧁ select ex (select ey ez))

/-- The right-hand side of `zipWith_assoc_sig`, unfolded over `select ex (select ey ez)`. -/
theorem zipWith_assoc_rhs {A B C D : Typ} (hA : A.Closed) (hB : B.Closed) (hC : C.Closed)
    (hD : D.Closed) :
    [g : (A ⨂ B) ⟶ C ⟶ D, x₀ : A, ex : Ⓔ A.sig, y₀ : B, ey : Ⓔ B.sig, z₀ : C, ez : Ⓔ C.sig] ⊢[Δ]
      zipWith (λ x p . g (x, pr1 p) (pr2 p)) (x₀ :: ex) (zip (y₀ :: ey) (z₀ :: ez))
        = g (x₀, y₀) z₀ :: (delay (λ w . case w of
            left x . zipWith {D} (λ x p . g (x, pr1 p) (pr2 p)) x (zip {B} {C} (y₀ ::{B} ey) (z₀ ::{C} ez))
          | right s . (case s of
                  left y . zipWith {D} (λ x p . g (x, pr1 p) (pr2 p)) (x₀ ::{A} ex) (zip {B} {C} y (z₀ ::{C} ez))
                | right z . zipWith {D} (λ x p . g (x, pr1 p) (pr2 p)) (x₀ ::{A} ex) (zip {B} {C} (y₀ ::{B} ey) z)
                | both y z . zipWith {D} (λ x p . g (x, pr1 p) (pr2 p)) (x₀ ::{A} ex) (zip {B} {C} y z))
          | both x₁ x₂ . (λ u . case u of
                left y . zipWith {D} (λ x p . g (x, pr1 p) (pr2 p)) x₁ (zip {B} {C} y (z₀ ::{C} ez))
              | right z . zipWith {D} (λ x p . g (x, pr1 p) (pr2 p)) x₁ (zip {B} {C} (y₀ ::{B} ey) z)
              | both a b . zipWith {D} (λ x p . g (x, pr1 p) (pr2 p)) x₁ (zip {B} {C} a b)) x₂)
          ⧁ select ex (select ey ez)) ⦂ D.sig := by
  eq_calc g x₀ ex y₀ ey z₀ ez ⊢ with
      g' := λ x p . g (x, pr1 p) (pr2 p),
      X := x₀ ::{A} ex,
      Y := y₀ ::{B} ey,
      Z := z₀ ::{C} ez,
      kYZ := λ w . case w of
          left z . zip {B} {C} z Z
        | right z . zip {B} {C} Y z
        | both a b . zip {B} {C} a b,
      TYZ := delay kYZ ⧁ select ey ez,
      kO' := λ w . case w of
          left z . zipWith {D} g' z ((y₀, z₀) ::{B ⨂ C} TYZ)
        | right z . zipWith {D} g' X z
        | both x y . zipWith {D} g' x y,
      mR := λ y . case y of
          in1 e . in1 (case e of in1 a . in1 ((λ x . x) a) | in2 b . in2 (kYZ b))
        | in2 p . both ((λ x . x) (pr1 p)) (kYZ (pr2 p))
      zipWith g' X (zip Y Z)
    = { zip_sig }
      zipWith g' X ((y₀, z₀) :: TYZ)
    = { zipWith_sig }
      g' x₀ (y₀, z₀) :: (delay kO' ⧁ select ex TYZ)
    = { unfold fmapE, fmapE_id }
      g (x₀, y₀) z₀ :: (kO' ▹ select ((λ x . x) ▹ ex) (kYZ ▹ select ey ez))
    = { select_fmapE }
      g (x₀, y₀) z₀ :: (kO' ▹ (sel (λ x . x) kYZ ▹ select ex (select ey ez)))
    = { unfold sel }
      g (x₀, y₀) z₀ :: (kO' ▹ (mR ▹ select ex (select ey ez)))
    = { fmapE_comp }
      g (x₀, y₀) z₀ :: (comp kO' mR ▹ select ex (select ey ez))
    = { unfold comp fmapE, sum_eta3 }
      g (x₀, y₀) z₀ :: (delay (λ w . case w of
          left x . zipWith g' x ((y₀, z₀) :: TYZ)
        | right s . zipWith g' X (kYZ s)
        | both x s . (λ u . zipWith g' x (kYZ u)) s)
        ⧁ select ex (select ey ez))
    = { sum_eta, sum_eta3, zip_sig }
      g (x₀, y₀) z₀ :: (delay (λ w . case w of
          left x . zipWith g' x (zip Y Z)
        | right s . (case s of
                left y . zipWith g' X (zip y Z)
              | right z . zipWith g' X (zip Y z)
              | both a b . zipWith g' X (zip a b))
        | both x s . (λ u . case u of
              left y . zipWith g' x (zip y Z)
            | right z . zipWith g' x (zip Y z)
            | both x₁ x₂ . zipWith g' x (zip x₁ x₂)) s)
        ⧁ select ex (select ey ez))

/-- `zipWith g (zip X Y) Z = zipWith g' X (zip Y Z)`, `g' = λ x p . g (x, pr1 p) (pr2 p)`, for
`X`, `Y`, `Z` allocated from stable terms, by uniqueness of fixed points. For signal variables the induction
fails: a kept `zip xs ys` holds old heads, which the induction hypothesis would read anew. -/
theorem zipWith_assoc_sig {A B C D : Typ} : A.Closed → B.Closed → C.Closed → D.Closed →
    [g : (A ⨂ B) ⟶ C ⟶ D, x₀ : A, ex : Ⓔ A.sig, y₀ : B, ey : Ⓔ B.sig, z₀ : C, ez : Ⓔ C.sig] ⊢[Δ]
      zipWith g (zip (x₀ :: ex) (y₀ :: ey)) (z₀ :: ez)
        = zipWith (λ x p . g (x, pr1 p) (pr2 p)) (x₀ :: ex) (zip (y₀ :: ey) (z₀ :: ez)) ⦂ D.sig := by
  intro hA hB hC hD
  fix_unique ih
  eq_calc g x₀ ex y₀ ey z₀ ez ⊢ with
      g' := λ x p . g (x, pr1 p) (pr2 p),
      X := x₀ ::{A} ex,
      Y := y₀ ::{B} ey,
      Z := z₀ ::{C} ez
      zipWith g (zip X Y) Z
    = { zipWith_assoc_lhs }
      g (x₀, y₀) z₀ :: (delay (λ w . case w of
          left x . zipWith g (zip x Y) Z
        | right s . (case s of
                left y . zipWith g (zip X y) Z
              | right z . zipWith g (zip X Y) z
              | both y z . zipWith g (zip X y) z)
        | both a b . (λ u . case u of
              left y . zipWith g (zip a y) Z
            | right z . zipWith g (zip a Y) z
            | both x₁ x₂ . zipWith g (zip a x₁) x₂) b)
        ⧁ select ex (select ey ez))
    = { sig_eta }
      g (x₀, y₀) z₀ :: (delay (λ w . case w of
          left x . zipWith g (zip (head x :: tail x) Y) Z
        | right s . (case s of
                left y . zipWith g (zip X (head y :: tail y)) Z
              | right z . zipWith g (zip X Y) (head z :: tail z)
              | both u v . zipWith g (zip X (head u :: tail u))
                          (head v :: tail v))
        | both x s . (λ u . case u of
              left y . zipWith g (zip (head x :: tail x) (head y :: tail y))
                            Z
            | right z . zipWith g (zip (head x :: tail x) Y)
                            (head z :: tail z)
            | both a b . zipWith g (zip (head x :: tail x) (head a :: tail a))
                        (head b :: tail b)) s)
        ⧁ select ex (select ey ez))
    = { ih }
      g (x₀, y₀) z₀ :: (delay (λ w . case w of
          left x . zipWith g' (head x :: tail x) (zip Y Z)
        | right s . (case s of
                left y . zipWith g' X (zip (head y :: tail y) Z)
              | right z . zipWith g' X (zip Y (head z :: tail z))
              | both a b . zipWith g' X
                          (zip (head a :: tail a) (head b :: tail b)))
        | both x s . (λ u . case u of
              left y . zipWith g' (head x :: tail x)
                            (zip (head y :: tail y) Z)
            | right z . zipWith g' (head x :: tail x)
                            (zip Y (head z :: tail z))
            | both a b . zipWith g' (head x :: tail x)
                        (zip (head a :: tail a) (head b :: tail b))) s)
        ⧁ select ex (select ey ez))
    = { sig_eta }
      g (x₀, y₀) z₀ :: (delay (λ w . case w of
          left x . zipWith g' x (zip Y Z)
        | right s . (case s of
                left y . zipWith g' X (zip y Z)
              | right z . zipWith g' X (zip Y z)
              | both y z . zipWith g' X (zip y z))
        | both x s . (λ u . case u of
              left y . zipWith g' x (zip y Z)
            | right z . zipWith g' x (zip Y z)
            | both a b . zipWith g' x (zip a b)) s)
        ⧁ select ex (select ey ez))
    = { zipWith_assoc_rhs }
      zipWith g' X (zip Y Z)

/-- `zipWith g (zip xs ys) zs = zipWith (λ x p . g (x, pr1 p) (pr2 p)) xs (zip ys zs)`:
`zipWith_assoc_sig` by `sig_eta`. With `zipWith f` for the inner `zip`s it fails for an `f` that
reads a signal. -/
theorem zipWith_assoc {A B C D : Typ} : A.Closed → B.Closed → C.Closed → D.Closed →
    [g : (A ⨂ B) ⟶ C ⟶ D, xs : A.sig, ys : B.sig, zs : C.sig] ⊢[Δ]
      zipWith g (zip xs ys) zs = zipWith (λ x p . g (x, pr1 p) (pr2 p)) xs (zip ys zs) ⦂ D.sig := by
  intro hA hB hC hD
  eq_calc g xs ys zs ⊢
      zipWith g (zip xs ys) zs
    = { sig_eta }
      zipWith g (zip (head xs :: tail xs) (head ys :: tail ys)) (head zs :: tail zs)
    = { zipWith_assoc_sig }
      zipWith (λ x p . g (x, pr1 p) (pr2 p)) (head xs :: tail xs)
        (zip (head ys :: tail ys) (head zs :: tail zs))
    = { sig_eta }
      zipWith (λ x p . g (x, pr1 p) (pr2 p)) xs (zip ys zs)

/-- `zip (zip xs ys) zs = map assoc (zip xs (zip ys zs))`,
`assoc = λ p . ((pr1 p, pr1 (pr2 p)), pr2 (pr2 p))`: `zipWith_assoc` at the pairing function. -/
theorem zip_assoc {A B C : Typ} : A.Closed → B.Closed → C.Closed →
    [xs : A.sig, ys : B.sig, zs : C.sig] ⊢[Δ]
      zip (zip xs ys) zs = map (λ p . ((pr1 p, pr1 (pr2 p)), pr2 (pr2 p))) (zip xs (zip ys zs))
        ⦂ ((A ⨂ B) ⨂ C).sig := by
  intro hA hB hC
  eq_calc xs ys zs ⊢
      zip (zip xs ys) zs
    = { zip_as_zipWith }
      zipWith (λ x y . (x, y)) (zip xs ys) zs
    = { zipWith_assoc }
      zipWith (λ x p . (λ x y . (x, y)) (x, pr1 p) (pr2 p)) xs (zip ys zs)
    = { beta }
      zipWith (λ x p . (λ p . ((pr1 p, pr1 (pr2 p)), pr2 (pr2 p))) (x, p)) xs (zip ys zs)
    = { map_zip }
      map (λ p . ((pr1 p, pr1 (pr2 p)), pr2 (pr2 p))) (zip xs (zip ys zs))

----------------------------------
-- A switching signal           --
----------------------------------

/-- `switch (zipWith f (h :: tail xs) ys) (delay (λ s . zipWith f s ys) ⧁ d)`, unfolded over
`select (tail xs) (select d (tail ys))`: the right-hand side of `zipWith_switch_sig`. -/
theorem switch_zipWith_sig {A B C : Typ} (hA : A.Closed) (hB : B.Closed) (hC : C.Closed) :
    [f : A ⟶ B ⟶ C, h : A, xs : A.sig, d : Ⓔ A.sig, ys : B.sig] ⊢[Δ]
      switch (zipWith f (h :: tail xs) ys) (delay (λ s . zipWith {C} f s ys) ⧁ d)
        = f h (head ys) :: (delay (λ w . case w of
          left x . switch (zipWith f x ys) (delay (λ s . zipWith {C} f s ys) ⧁ d)
        | right s . (case s of
                left y . zipWith f y ys
              | right z . switch (zipWith f (h :: tail xs) ys) (delay (λ s . zipWith {C} f s ys) ⧁ d)
              | both y _ . zipWith f y ys)
        | both x y . (λ u . case u of
              left b . zipWith f b ys
            | right c . switch (zipWith f x ys) (delay (λ s . zipWith {C} f s ys) ⧁ d)
            | both b _ . zipWith f b ys) y)
        ⧁ select (tail xs) (select d (tail ys))) ⦂ C.sig := by
  eq_calc f h xs d ys ⊢ with
      D := delay (λ s . zipWith {C} f s ys) ⧁ d,
      kD := λ y . case y of left z . switch {C} z D | right d' . d' | both _ d' . d',
      kz := λ w . case w of
          left z . zipWith {C} f z ys
        | right z . zipWith {C} f (h ::{A} tail xs) z
        | both u v . zipWith {C} f u v,
      mz := λ y . case y of
          in1 e . in1 (case e of in1 a . in1 ((λ x . x) a) | in2 b . in2 ((λ _ . ys) b))
        | in2 p . both ((λ x . x) (pr1 p)) ((λ _ . ys) (pr2 p)),
      mR := λ y . case y of
          in1 e . in1 (case e of in1 a . in1 ((λ w . kz (mz w)) a)
                              | in2 b . in2 ((λ s . zipWith {C} f s ys) b))
        | in2 p . both ((λ w . kz (mz w)) (pr1 p)) ((λ s . zipWith {C} f s ys) (pr2 p)),
      reassoc := λ y . case y of
          left a . left (left a)
        | right s . (case s of
              left b . left (right b) | right c . right c | both b c . both (right b) c)
        | both a s . (case s of
              left b . left (both a b) | right c . both (left a) c | both b c . both (both a b) c),
      swap := λ y . case y of in1 e . in1 (case e of in1 x . in2 x | in2 x . in1 x) | in2 p . both (pr2 p) (pr1 p),
      mS := λ y . case y of
          in1 e . in1 (case e of in1 a . in1 ((λ x . x) a) | in2 b . in2 (swap b))
        | in2 p . both ((λ x . x) (pr1 p)) (swap (pr2 p))
      switch (zipWith f (h :: tail xs) ys) D
    = { unfold switch }
      (λ s . head s :: (delay kD ⧁ select (tail s) D)) (zipWith f (h :: tail xs) ys)
    = { zipWith_sigL }
      (λ s . head s :: (delay kD ⧁ select (tail s) D))
        (f h (head ys) :: (delay kz ⧁ select (tail xs) (tail ys)))
    = { beta }
      (λ a . a :: (delay kD ⧁ select (tail (a :: (delay kz ⧁ select (tail xs) (tail ys)))) D))
        (f h (head ys))
    = { tail_sig }
      (λ a . a :: (delay kD ⧁ select (delay kz ⧁ select (tail xs) (tail ys)) D)) (f h (head ys))
    = { beta, tail_self_atOp }
      f h (head ys) :: (delay kD ⧁ select (delay kz ⧁ select (tail xs) (ys @ tail ys)) D)
    = { unfold atOp, fmapE_id }
      f h (head ys) :: (delay kD ⧁
        select (delay kz ⧁ select ((λ x . x) ▹ tail xs) ((λ _ . ys) ▹ tail ys)) D)
    = { select_fmapE }
      f h (head ys) :: (delay kD ⧁ select (delay kz ⧁
        (sel (λ x . x) (λ _ . ys) ▹ select (tail xs) (tail ys))) D)
    = { unfold sel }
      f h (head ys) :: (delay kD ⧁ select (delay kz ⧁ (mz ▹ select (tail xs) (tail ys))) D)
    = { unfold fmapE }
      f h (head ys) :: (kD ▹ select (kz ▹ (mz ▹ select (tail xs) (tail ys)))
        ((λ s . zipWith f s ys) ▹ d))
    = { fmapE_comp }
      f h (head ys) :: (kD ▹ select (comp kz mz ▹ select (tail xs) (tail ys))
        ((λ s . zipWith f s ys) ▹ d))
    = { unfold comp }
      f h (head ys) :: (kD ▹ select ((λ w . kz (mz w)) ▹ select (tail xs) (tail ys))
        ((λ s . zipWith f s ys) ▹ d))
    = { select_fmapE }
      f h (head ys) :: (kD ▹ (sel (λ w . kz (mz w)) (λ s . zipWith f s ys)
        ▹ select (select (tail xs) (tail ys)) d))
    = { unfold sel, select_assoc_fmapE }
      f h (head ys) :: (kD ▹ (mR ▹ (reassoc ▹ select (tail xs) (select (tail ys) d))))
    = { select_comm_fmapE, fmapE_id }
      f h (head ys) :: (kD ▹ (mR ▹ (reassoc ▹ select ((λ x . x) ▹ tail xs) (swap ▹ select d (tail ys)))))
    = { select_fmapE }
      f h (head ys) :: (kD ▹ (mR ▹ (reassoc ▹ (sel (λ x . x) swap
        ▹ select (tail xs) (select d (tail ys))))))
    = { unfold sel }
      f h (head ys) :: (kD ▹ (mR ▹ (reassoc ▹ (mS ▹ select (tail xs) (select d (tail ys))))))
    = { fmapE_comp }
      f h (head ys) :: (kD ▹ (mR ▹ (comp reassoc mS ▹ select (tail xs) (select d (tail ys)))))
    = { unfold comp }
      f h (head ys) :: (kD ▹ (mR ▹ ((λ v . reassoc (mS v)) ▹ select (tail xs) (select d (tail ys)))))
    = { fmapE_comp }
      f h (head ys) :: (kD ▹ (comp mR (λ v . reassoc (mS v))
        ▹ select (tail xs) (select d (tail ys))))
    = { unfold comp }
      f h (head ys) :: (kD ▹ ((λ v . mR ((λ v . reassoc (mS v)) v))
        ▹ select (tail xs) (select d (tail ys))))
    = { beta, fmapE_comp }
      f h (head ys) :: (comp kD (λ v . mR (reassoc (mS v))) ▹ select (tail xs) (select d (tail ys)))
    = { unfold comp fmapE, sum_eta3 }
      f h (head ys) :: (delay (λ w . case w of
          left x . switch (zipWith f x ys) D
        | right s . kD (mR (reassoc (right (swap s))))
        | both x s . (λ u . kD (mR (reassoc (both x (swap u))))) s)
        ⧁ select (tail xs) (select d (tail ys)))
    = { sum_eta, sum_eta3 }
      f h (head ys) :: (delay (λ w . case w of
          left x . switch (zipWith f x ys) D
        | right s . (case s of
                left y . zipWith f y ys
              | right z . switch (zipWith f (h :: tail xs) ys) D
              | both y _ . zipWith f y ys)
        | both x s . (λ u . case u of
              left b . zipWith f b ys
            | right c . switch (zipWith f x ys) D
            | both b _ . zipWith f b ys) s)
        ⧁ select (tail xs) (select d (tail ys)))

/-- `zipWith f (h :: T) ys = switch (zipWith f (h :: tail xs) ys) (delay (λ s . zipWith f s ys) ⧁ d)`,
`T` the stored tail of `switch xs d`, by uniqueness of fixed points. The head is bound to `h`: for a signal
variable `xs`, `head xs` would be read anew. -/
theorem zipWith_switch_sig {A B C : Typ} (hA : A.Closed) (hB : B.Closed) (hC : C.Closed) :
    [f : A ⟶ B ⟶ C, h : A, xs : A.sig, d : Ⓔ A.sig, ys : B.sig] ⊢[Δ]
      zipWith f (h :: (delay (λ y . case y of left z . switch {A} z d
                                          | right d' . d'
                                          | both _ d' . d') ⧁ select (tail xs) d)) ys
        = switch (zipWith f (h :: tail xs) ys) (delay (λ s . zipWith {C} f s ys) ⧁ d) ⦂ C.sig := by
  fix_unique ih
  eq_calc f h xs d ys ⊢ with
      kd := λ y . case y of left z . switch {A} z d | right d' . d' | both _ b . b,
      T := delay kd ⧁ select (tail xs) d,
      D := delay (λ s . zipWith {C} f s ys) ⧁ d,
      kz := λ w . case w of
          left z . zipWith {C} f z ys
        | right z . zipWith {C} f (h ::{A} T) z
        | both a b . zipWith {C} f a b,
      mL := λ y . case y of
          in1 e . in1 (case e of in1 a . in1 (kd a) | in2 b . in2 ((λ _ . ys) b))
        | in2 p . both (kd (pr1 p)) ((λ _ . ys) (pr2 p)),
      reassoc := λ y . case y of
          left a . left (left a)
        | right s . (case s of
              left b . left (right b) | right c . right c | both b c . both (right b) c)
        | both a s . (case s of
              left b . left (both a b) | right c . both (left a) c | both b c . both (both a b) c)
      zipWith f (h :: T) ys
    = { zipWith_sigL }
      f h (head ys) :: (delay kz ⧁ select T (tail ys))
    = { tail_self_atOp }
      f h (head ys) :: (delay kz ⧁ select T (ys @ tail ys))
    = { unfold atOp fmapE }
      f h (head ys) :: (kz ▹ select (kd ▹ select (tail xs) d) ((λ _ . ys) ▹ tail ys))
    = { select_fmapE }
      f h (head ys) :: (kz ▹ (sel kd (λ _ . ys) ▹ select (select (tail xs) d) (tail ys)))
    = { unfold sel, select_assoc_fmapE }
      f h (head ys) :: (kz ▹ (mL ▹ (reassoc ▹ select (tail xs) (select d (tail ys)))))
    = { fmapE_comp }
      f h (head ys) :: (kz ▹ (comp mL reassoc ▹ select (tail xs) (select d (tail ys))))
    = { unfold comp }
      f h (head ys) :: (kz ▹ ((λ v . mL (reassoc v)) ▹ select (tail xs) (select d (tail ys))))
    = { fmapE_comp }
      f h (head ys) :: (comp kz (λ v . mL (reassoc v)) ▹ select (tail xs) (select d (tail ys)))
    = { unfold comp fmapE, sum_eta3 }
      f h (head ys) :: (delay (λ w . case w of
          left x . zipWith f (switch x d) ys
        | right s . kz (mL (reassoc (right s)))
        | both x₁ x₂ . (λ u . kz (mL (case u of
              left x . left (both x₁ x)
            | right z . both (left x₁) z
            | both a b . both (both x₁ a) b))) x₂)
        ⧁ select (tail xs) (select d (tail ys)))
    = { sum_eta, sum_eta3 }
      f h (head ys) :: (delay (λ w . case w of
          left x . zipWith f (switch x d) ys
        | right s . (case s of
                left y . zipWith f y ys
              | right z . zipWith f (h :: T) ys
              | both a _ . zipWith f a ys)
        | both x₁ x₂ . (λ u . case u of
              left b . zipWith f b ys
            | right c . zipWith f (switch x₁ d) ys
            | both b _ . zipWith f b ys) x₂)
        ⧁ select (tail xs) (select d (tail ys)))
    = { unfold switch }
      f h (head ys) :: (delay (λ w . case w of
          left x . zipWith f (head x :: (delay kd ⧁ select (tail x) d)) ys
        | right s . (case s of
                left y . zipWith f y ys
              | right z . zipWith f (h :: T) ys
              | both y _ . zipWith f y ys)
        | both x s . (λ u . case u of
              left b . zipWith f b ys
            | right c . zipWith f (head x :: (delay kd ⧁ select (tail x) d)) ys
            | both b _ . zipWith f b ys) s)
        ⧁ select (tail xs) (select d (tail ys)))
    = { ih }
      f h (head ys) :: (delay (λ w . case w of
          left x . switch (zipWith f (head x :: tail x) ys) D
        | right s . (case s of
                left y . zipWith f y ys
              | right z . switch (zipWith f (h :: tail xs) ys) D
              | both y _ . zipWith f y ys)
        | both x s . (λ u . case u of
              left b . zipWith f b ys
            | right c . switch (zipWith f (head x :: tail x) ys) D
            | both b _ . zipWith f b ys) s)
        ⧁ select (tail xs) (select d (tail ys)))
    = { sig_eta }
      f h (head ys) :: (delay (λ w . case w of
          left x . switch (zipWith f x ys) D
        | right s . (case s of
                left y . zipWith f y ys
              | right z . switch (zipWith f (h :: tail xs) ys) D
              | both y _ . zipWith f y ys)
        | both x s . (λ u . case u of
              left b . zipWith f b ys
            | right c . switch (zipWith f x ys) D
            | both b _ . zipWith f b ys) s)
        ⧁ select (tail xs) (select d (tail ys)))
    = { switch_zipWith_sig }
      switch (zipWith f (h :: tail xs) ys) D

/-- `zipWith f (switch xs d) ys = switch (zipWith f xs ys) ((λ s . zipWith f s ys) ▹ d)`:
`zipWith_switch_sig` at `h := head xs`, and `sig_eta`. -/
theorem zipWith_switch {A B C : Typ} : A.Closed → B.Closed → C.Closed →
    [f : A ⟶ B ⟶ C, xs : A.sig, d : Ⓔ A.sig, ys : B.sig] ⊢[Δ]
      zipWith f (switch xs d) ys
        = switch (zipWith f xs ys) ((λ s . zipWith {C} f s ys) ▹ d) ⦂ C.sig := by
  intro hA hB hC
  eq_calc f xs d ys ⊢
      zipWith f (switch xs d) ys
    = { unfold switch }
      zipWith f (head xs :: (delay (λ y . case y of left z . switch z d
                                          | right d' . d'
                                          | both _ d' . d') ⧁ select (tail xs) d)) ys
    = { zipWith_switch_sig }
      switch (zipWith f (head xs :: tail xs) ys) (delay (λ s . zipWith f s ys) ⧁ d)
    = { sig_eta, unfold fmapE }
      switch (zipWith f xs ys) ((λ s . zipWith f s ys) ▹ d)

/-- `zip (switch xs d) ys = switch (zip xs ys) ((λ s . zip s ys) ▹ d)`: `zipWith_switch` at the pairing function. -/
theorem zip_switch {A B : Typ} : A.Closed → B.Closed →
    [xs : A.sig, d : Ⓔ A.sig, ys : B.sig] ⊢[Δ]
      zip (switch xs d) ys = switch (zip xs ys) ((λ s . zip {A} {B} s ys) ▹ d) ⦂ (A ⨂ B).sig := by
  intro hA hB
  eq_calc xs d ys ⊢
      zip (switch xs d) ys
    = { zip_as_zipWith }
      zipWith (λ x y . (x, y)) (switch xs d) ys
    = { zipWith_switch }
      switch (zipWith (λ x y . (x, y)) xs ys) ((λ s . zipWith (λ x y . (x, y)) s ys) ▹ d)
    = { zip_as_zipWith }
      switch (zip xs ys) ((λ s . zip s ys) ▹ d)

----------------------------------
-- Two scans of one signal      --
----------------------------------

/-- `λ y . zipWith h (scan f b y) (scan g c y)`, unfolded. Both `scan`s are updated whenever `y` is,
so the `select` fires only with `both` (`select_diag_tail_fmapE`). -/
theorem zipWith_scan_lhs {A B C D : Typ} : A.Closed → B.Closed → C.Closed → D.Closed →
    [h : B ⟶ C ⟶ D, f : B ⟶ A ⟶ B, g : C ⟶ A ⟶ C, b : B, c : C] ⊢[Δ]
      (λ y . zipWith h (scan f b y) (scan g c y))
        = λ y . let b' = f b (head y) in let c' = g c (head y) in
            h b' c' :: (delay (λ x . zipWith {D} h (scan {B} f b' x) (scan {C} g c' x)) ⧁ tail y) ⦂
      A.sig ⟶ D.sig := by
  intro hA hB hC hD
  eq_calc h f g b c ⊢
      λ y . zipWith h (scan f b y) (scan g c y)
    = { unfold scan }
      λ y . zipWith h (let b' = f b (head y) in b' :: (delay (scan f b') ⧁ tail y))
                (let c' = g c (head y) in c' :: (delay (scan g c') ⧁ tail y))
    = { arg_letIn }
      λ y . (let b' = f b (head y) in zipWith h (b' :: (delay (scan f b') ⧁ tail y)))
                (let c' = g c (head y) in c' :: (delay (scan g c') ⧁ tail y))
    = { app_letIn }
      λ y . let b' = f b (head y) in zipWith h (b' :: (delay (scan f b') ⧁ tail y))
                (let c' = g c (head y) in c' :: (delay (scan g c') ⧁ tail y))
    = { arg_letIn }
      λ y . let b' = f b (head y) in let c' = g c (head y) in
        zipWith h (b' :: (delay (scan f b') ⧁ tail y)) (c' :: (delay (scan g c') ⧁ tail y))
    = { zipWith_sig }
      λ y . let b' = f b (head y) in let c' = g c (head y) in
        h b' c' :: (delay (λ w . case w of
            left z . zipWith h z (c' :: (delay (scan g c') ⧁ tail y))
          | right z . zipWith h (b' :: (delay (scan f b') ⧁ tail y)) z
          | both u v . zipWith h u v)
          ⧁ select (delay (scan f b') ⧁ tail y) (delay (scan g c') ⧁ tail y))
    = { unfold fmapE }
      λ y . let b' = f b (head y) in let c' = g c (head y) in
        h b' c' :: ((λ w . case w of
            left z . zipWith h z (c' :: (delay (scan g c') ⧁ tail y))
          | right z . zipWith h (b' :: (delay (scan f b') ⧁ tail y)) z
          | both u v . zipWith h u v)
          ▹ select (scan f b' ▹ tail y) (scan g c' ▹ tail y))
    = { select_fmapE }
      λ y . let b' = f b (head y) in let c' = g c (head y) in
        h b' c' :: ((λ w . case w of
            left z . zipWith h z (c' :: (delay (scan g c') ⧁ tail y))
          | right z . zipWith h (b' :: (delay (scan f b') ⧁ tail y)) z
          | both u v . zipWith h u v)
          ▹ (sel (scan f b') (scan g c') ▹ select (tail y) (tail y)))
    = { select_diag_tail_fmapE, unfold sel }
      λ y . let b' = f b (head y) in let c' = g c (head y) in
        h b' c' :: ((λ w . case w of
            left z . zipWith h z (c' :: (delay (scan g c') ⧁ tail y))
          | right z . zipWith h (b' :: (delay (scan f b') ⧁ tail y)) z
          | both u v . zipWith h u v)
          ▹ ((λ v . case v of
                in1 e . in1 (case e of in1 a . in1 (scan f b' a) | in2 a . in2 (scan g c' a))
              | in2 p . both (scan f b' (pr1 p)) (scan g c' (pr2 p))) ▹ ((λ x . both x x) ▹ tail y)))
    = { fmapE_comp }
      λ y . let b' = f b (head y) in let c' = g c (head y) in
        h b' c' :: ((λ w . case w of
            left z . zipWith h z (c' :: (delay (scan g c') ⧁ tail y))
          | right z . zipWith h (b' :: (delay (scan f b') ⧁ tail y)) z
          | both x₁ x₂ . zipWith h x₁ x₂)
          ▹ (comp (λ v . case v of
                in1 e . in1 (case e of in1 a . in1 (scan f b' a) | in2 a . in2 (scan g c' a))
              | in2 p . both (scan f b' (pr1 p)) (scan g c' (pr2 p))) (λ x . both x x) ▹ tail y))
    = { unfold comp }
      λ y . let b' = f b (head y) in let c' = g c (head y) in
        h b' c' :: ((λ w . case w of
            left z . zipWith h z (c' :: (delay (scan g c') ⧁ tail y))
          | right z . zipWith h (b' :: (delay (scan f b') ⧁ tail y)) z
          | both x₁ x₂ . zipWith h x₁ x₂)
          ▹ ((λ x . both (scan f b' x) (scan g c' x)) ▹ tail y))
    = { fmapE_comp }
      λ y . let b' = f b (head y) in let c' = g c (head y) in
        h b' c' :: (comp (λ w . case w of
            left z . zipWith h z (c' :: (delay (scan g c') ⧁ tail y))
          | right z . zipWith h (b' :: (delay (scan f b') ⧁ tail y)) z
          | both u v . zipWith h u v)
          (λ x . both (scan f b' x) (scan g c' x)) ▹ tail y)
    = { unfold comp fmapE }
      λ y . let b' = f b (head y) in let c' = g c (head y) in
        h b' c' :: (delay (λ x . zipWith h (scan f b' x) (scan g c' x)) ⧁ tail y)

/-- `λ y . zip (scan f b y) (scan g c y) = scan G (b, c)` (banana split), by uniqueness of fixed points. -/
theorem zip_scan {A B C : Typ} : A.Closed → B.Closed → C.Closed →
    [f : B ⟶ A ⟶ B, g : C ⟶ A ⟶ C, b : B, c : C] ⊢[Δ]
      (λ y . zip (scan f b y) (scan g c y)) = scan (λ (b, c) a . (f b a, g c a)) (b, c) ⦂
      A.sig ⟶ (B ⨂ C).sig := by
  intro hA hB hC
  fix_unique ih
  eq_calc f g b c ⊢ with G := λ (b, c) a . (f b a, g c a)
      λ y . zip (scan f b y) (scan g c y)
    = { zip_as_zipWith }
      λ y . zipWith (λ x y . (x, y)) (scan f b y) (scan g c y)
    = { zipWith_scan_lhs }
      λ y . let b' = f b (head y) in let c' = g c (head y) in
        (λ x y . (x, y)) b' c' :: (delay (λ x . zipWith (λ x y . (x, y)) (scan f b' x) (scan g c' x)) ⧁ tail y)
    = { beta, zip_as_zipWith }
      λ y . let b' = f b (head y) in let c' = g c (head y) in
        (b', c') :: (delay (λ x . zip (scan f b' x) (scan g c' x)) ⧁ tail y)
    = { ih }
      λ y . let b' = f b (head y) in let c' = g c (head y) in
        (b', c') :: (delay (scan G (b', c')) ⧁ tail y)
    = { unfold scan }
      scan G (b, c)

/-- `λ y . zipWith h (scan f b y) (scan g c y) = map H ∘ scan G (b, c)`, with
`G = λ (b, c) a . (f b a, g c a)` and `H = λ p . h (pr1 p) (pr2 p)`: `zipWith_as_map` and `zip_scan`. -/
theorem zipWith_scan {A B C D : Typ} : A.Closed → B.Closed → C.Closed → D.Closed →
    [h : B ⟶ C ⟶ D, f : B ⟶ A ⟶ B, g : C ⟶ A ⟶ C, b : B, c : C] ⊢[Δ]
      (λ y . zipWith h (scan f b y) (scan g c y))
        = map (λ p . h (pr1 p) (pr2 p)) ∘ scan (λ (b, c) a . (f b a, g c a)) (b, c) ⦂
      A.sig ⟶ D.sig := by
  intro hA hB hC hD
  eq_calc h f g b c ⊢ with G := λ (b, c) a . (f b a, g c a), H := λ p . h (pr1 p) (pr2 p)
      λ y . zipWith h (scan f b y) (scan g c y)
    = { zipWith_as_map, beta }
      λ y . map H ((λ y . zip (scan f b y) (scan g c y)) y)
    = { zip_scan }
      map H ∘ scan G (b, c)

----------------------------------
-- Naturality                   --
----------------------------------

/-- `map (λ a u . f a) (x :: d) = (λ _ . f x) :: (map (λ a u . f a) ▹ d)`, at a signal allocated
from stable terms. -/
theorem map_thunk_sig {A B : Typ} : A.Closed → B.Closed →
    [f : A ⟶ B, x : A, d : Ⓔ A.sig] ⊢[Δ]
      map (λ a u . f a) (x :: d)
        = (λ _ . f x) :: (delay (map {𝟭 ⟶ B} (λ a u . f a)) ⧁ d) ⦂ (𝟭 ⟶ B).sig := by
  intro hA hB
  eq_calc f x d ⊢
      map (λ a u . f a) (x :: d)
    = { unfold map, tail_sig }
      (λ _ . f x) :: (delay (map (λ a u . f a)) ⧁ d)

/-- The left-hand side of `zip_map_thunk_sig`, unfolded. -/
theorem zip_map_thunk_lhs {A B C : Typ} (hA : A.Closed) (hB : B.Closed) (hC : C.Closed) :
    [f : A ⟶ B, x : A, d : Ⓔ A.sig, y : C, e : Ⓔ C.sig] ⊢[Δ]
      zip (map (λ a u . f a) (x :: d)) (y :: e)
        = ((λ _ . f x), y) :: (delay (λ w . case w of
            left z . zip {𝟭 ⟶ B} {C} (map {𝟭 ⟶ B} (λ a u . f a) z) (y ::{C} e)
          | right z . zip {𝟭 ⟶ B} {C} ((λ _ . f x) ::{𝟭 ⟶ B} (delay (map {𝟭 ⟶ B} (λ a u . f a)) ⧁ d)) z
          | both x₁ x₂ . zip {𝟭 ⟶ B} {C} (map {𝟭 ⟶ B} (λ a u . f a) x₁) x₂) ⧁ select d e)
        ⦂ ((𝟭 ⟶ B) ⨂ C).sig := by
  eq_calc f x d y e ⊢ with
      g := λ a u . f a,
      X' := (λ _ . f x) ::{𝟭 ⟶ B} (delay (map {𝟭 ⟶ B} g) ⧁ d),
      Y := y ::{C} e,
      kL := λ w . case w of
          left z . zip {𝟭 ⟶ B} {C} z Y
        | right z . zip {𝟭 ⟶ B} {C} X' z
        | both x₁ x₂ . zip {𝟭 ⟶ B} {C} x₁ x₂,
      mL := λ q . case q of
          in1 v . in1 (case v of in1 a . in1 (map {𝟭 ⟶ B} g a) | in2 b . in2 ((λ z . z) b))
        | in2 p . both (map {𝟭 ⟶ B} g (pr1 p)) ((λ z . z) (pr2 p))
      zip (map g (x :: d)) Y
    = { map_thunk_sig }
      zip X' Y
    = { zip_sig }
      ((λ _ . f x), y) :: (delay kL ⧁ select (delay (map g) ⧁ d) e)
    = { unfold fmapE, fmapE_id }
      ((λ _ . f x), y) :: (kL ▹ select (map g ▹ d) ((λ z . z) ▹ e))
    = { select_fmapE }
      ((λ _ . f x), y) :: (kL ▹ (sel (map g) (λ z . z) ▹ select d e))
    = { unfold sel }
      ((λ _ . f x), y) :: (kL ▹ (mL ▹ select d e))
    = { fmapE_comp }
      ((λ _ . f x), y) :: (comp kL mL ▹ select d e)
    = { unfold comp fmapE, sum_eta3 }
      ((λ _ . f x), y) :: (delay (λ w . case w of
          left z . zip (map g z) Y
        | right z . zip X' z
        | both x₁ x₂ . zip (map g x₁) x₂) ⧁ select d e)

/-- The right-hand side of `zip_map_thunk_sig`, unfolded. -/
theorem zip_map_thunk_rhs {A B C : Typ} (hA : A.Closed) (hB : B.Closed) (hC : C.Closed) :
    [f : A ⟶ B, x : A, d : Ⓔ A.sig, y : C, e : Ⓔ C.sig] ⊢[Δ]
      map (λ p . (λ _ . f (pr1 p), pr2 p)) (zip (x :: d) (y :: e))
        = ((λ _ . f x), y) :: (delay (λ w . case w of
            left z . map {(𝟭 ⟶ B) ⨂ C} (λ p . (λ _ . f (pr1 p), pr2 p)) (zip {A} {C} z (y ::{C} e))
          | right z . map {(𝟭 ⟶ B) ⨂ C} (λ p . (λ _ . f (pr1 p), pr2 p)) (zip {A} {C} (x ::{A} d) z)
          | both a b . map {(𝟭 ⟶ B) ⨂ C} (λ p . (λ _ . f (pr1 p), pr2 p)) (zip {A} {C} a b))
          ⧁ select d e)
        ⦂ ((𝟭 ⟶ B) ⨂ C).sig := by
  eq_calc f x d y e ⊢ with
      F := λ p . (λ _ . f (pr1 p), pr2 p),
      X := x ::{A} d,
      Y := y ::{C} e
      map F (zip X Y)
    = { map_zip }
      zipWith (λ a b . F (a, b)) X Y
    = { zipWith_sig }
      (λ a b . F (a, b)) x y :: (delay (λ w . case w of
          left z . zipWith (λ a b . F (a, b)) z Y
        | right z . zipWith (λ a b . F (a, b)) X z
        | both u v . zipWith (λ a b . F (a, b)) u v) ⧁ select d e)
    = { beta, map_zip }
      ((λ _ . f x), y) :: (delay (λ w . case w of
          left z . map F (zip z Y)
        | right z . map F (zip X z)
        | both a b . map F (zip a b)) ⧁ select d e)

/-- `zip (map (λ a u . f a) X) Y = map (λ p . (λ _ . f (pr1 p), pr2 p)) (zip X Y)` for `X`, `Y`
allocated from stable terms, by uniqueness of fixed points: naturality of `zip` for a thunk-returning function. -/
theorem zip_map_thunk_sig {A B C : Typ} : A.Closed → B.Closed → C.Closed →
    [f : A ⟶ B, x : A, d : Ⓔ A.sig, y : C, e : Ⓔ C.sig] ⊢[Δ]
      zip (map (λ a u . f a) (x :: d)) (y :: e)
        = map (λ p . (λ _ . f (pr1 p), pr2 p)) (zip (x :: d) (y :: e)) ⦂ ((𝟭 ⟶ B) ⨂ C).sig := by
  intro hA hB hC
  fix_unique ih
  eq_calc f x d y e ⊢ with
      g := λ a u . f a,
      F := λ p . (λ _ . f (pr1 p), pr2 p),
      X := x ::{A} d,
      Y := y ::{C} e
      zip (map g X) Y
    = { zip_map_thunk_lhs }
      ((λ _ . f x), y) :: (delay (λ w . case w of
          left z . zip (map g z) Y
        | right z . zip ((λ _ . f x) :: (delay (map g) ⧁ d)) z
        | both x₁ x₂ . zip (map g x₁) x₂) ⧁ select d e)
    = { map_thunk_sig, sig_eta }
      ((λ _ . f x), y) :: (delay (λ w . case w of
          left z . zip (map g (head z :: tail z)) Y
        | right z . zip (map g X) (head z :: tail z)
        | both a b . zip (map g (head a :: tail a)) (head b :: tail b))
        ⧁ select d e)
    = { ih }
      ((λ _ . f x), y) :: (delay (λ w . case w of
          left z . map F (zip (head z :: tail z) Y)
        | right z . map F (zip X (head z :: tail z))
        | both a b . map F (zip (head a :: tail a) (head b :: tail b)))
        ⧁ select d e)
    = { sig_eta }
      ((λ _ . f x), y) :: (delay (λ w . case w of
          left z . map F (zip z Y)
        | right z . map F (zip X z)
        | both a b . map F (zip a b)) ⧁ select d e)
    = { zip_map_thunk_rhs }
      map F (zip X Y)

/-- `zip (map (λ a u . f a) xs) ys = map (λ p . (λ _ . f (pr1 p), pr2 p)) (zip xs ys)`: `zip_map_thunk_sig` by `sig_eta`. -/
theorem zip_map_thunk {A B C : Typ} : A.Closed → B.Closed → C.Closed →
    [f : A ⟶ B, xs : A.sig, ys : C.sig] ⊢[Δ]
      zip (map (λ a u . f a) xs) ys
        = map (λ p . (λ _ . f (pr1 p), pr2 p)) (zip xs ys) ⦂ ((𝟭 ⟶ B) ⨂ C).sig := by
  intro hA hB hC
  eq_calc f xs ys ⊢
      zip (map (λ a u . f a) xs) ys
    = { sig_eta }
      zip (map (λ a u . f a) (head xs :: tail xs)) (head ys :: tail ys)
    = { zip_map_thunk_sig }
      map (λ p . (λ _ . f (pr1 p), pr2 p)) (zip (head xs :: tail xs) (head ys :: tail ys))
    = { sig_eta }
      map (λ p . (λ _ . f (pr1 p), pr2 p)) (zip xs ys)

/-- `map H (zip (map (λ a u . f a) xs) ys) = map (λ p . (f (pr1 p), pr2 p)) (zip xs ys)`, with
`H = λ q . ((pr1 q) unit, pr2 q)`: `zip_map_thunk` and `map_map_var`. -/
theorem zip_map_recompute {A B C : Typ} : A.Closed → B.Closed → C.Closed →
    [f : A ⟶ B, xs : A.sig, ys : C.sig] ⊢[Δ]
      map (λ q . ((pr1 q) unit, pr2 q)) (zip (map (λ a u . f a) xs) ys)
        = map (λ p . (f (pr1 p), pr2 p)) (zip xs ys) ⦂ (B ⨂ C).sig := by
  intro hA hB hC
  eq_calc f xs ys ⊢
      map (λ q . ((pr1 q) unit, pr2 q)) (zip (map (λ a u . f a) xs) ys)
    = { zip_map_thunk }
      map (λ q . ((pr1 q) unit, pr2 q)) (map (λ p . (λ _ . f (pr1 p), pr2 p)) (zip xs ys))
    = { map_map_var }
      map (λ p . (λ q . ((pr1 q) unit, pr2 q)) ((λ p . (λ _ . f (pr1 p), pr2 p)) p)) (zip xs ys)
    = { beta }
      map (λ p . (f (pr1 p), pr2 p)) (zip xs ys)

/-- `map H (zip (map (λ a . (λ v u . v) (f a)) xs) ys) = zip (map f xs) ys`, with
`H = λ q . ((pr1 q) unit, pr2 q)`: `zip_map_recompute` at `f := λ v . v`. -/
theorem zip_map_keep {A B C : Typ} : A.Closed → B.Closed → C.Closed →
    [f : A ⟶ B, xs : A.sig, ys : C.sig] ⊢[Δ]
      map (λ q . ((pr1 q) unit, pr2 q)) (zip (map (λ a . (λ v u . v) (f a)) xs) ys)
        = zip (map f xs) ys ⦂ (B ⨂ C).sig := by
  intro hA hB hC
  eq_calc f xs ys ⊢
      map (λ q . ((pr1 q) unit, pr2 q)) (zip (map (λ a . (λ v u . v) (f a)) xs) ys)
    = { map_map_var, beta }
      map (λ q . ((pr1 q) unit, pr2 q)) (zip (map (λ a u . (λ v . v) a) (map f xs)) ys)
    = { zip_map_recompute }
      map (λ p . ((λ v . v) (pr1 p), pr2 p)) (zip (map f xs) ys)
    = { beta }
      map (λ p . (pr1 p, pr2 p)) (zip (map f xs) ys)
    = { map_zip }
      zipWith (λ x y . (λ p . (pr1 p, pr2 p)) (x, y)) (map f xs) ys
    = { beta, zip_as_zipWith }
      zip (map f xs) ys

/-- `zip (map t xs) ys = map (λ p . (t (pr1 p), pr2 p)) (zip xs ys)`, naturality of `zip`, for
`t` with `t x` stable (dup `Ω`); it fails for a function variable (`zipMap_not_derivable`). -/
theorem zip_map {Γ} {A B C : Typ} {t : Term} : A.Closed → B.Closed → C.Closed →
    (Γ ⊢[Δ] t ⦂ A ⟶ B) → (Term.app (t.shift 0) x₀).dupAt B = .thunk →
    ([A.sig, C.sig] ++ Γ) ⊢[Δ]
      [rz| xs ys ⊢ zip {B} {C} (map {B} ~(t.shiftN 2) xs) ys] =
      [rz| xs ys ⊢ map {B ⨂ C} (λ p . (~(t.shiftN 3) (pr1 p), pr2 p)) (zip {A} {C} xs ys)]
      ⦂ (B ⨂ C).sig := by
  intro hA hB hC Tt ht
  have hAB : (A ⟶ B).Closed := by solve_wf
  have S0 : t.Stable 0 := by
    have S := Term.Stable.of_dup (Term.dupAt_eq_thunk.mp ht)
    cases S with
    | app S₁ _ => exact (Term.Stable.of_dup
        (by rw [← Term.dup_shift (c := 0)]; exact Term.dup_eq_thunk_iff.mpr S₁)).pred
  have T2 : ([A.sig, C.sig] ++ Γ) ⊢[Δ] t.shiftN 2 ⦂ A ⟶ B := HasType.shiftN [A.sig, C.sig] Tt
  have hg : (t.shiftN 2).dupAt (A ⟶ B) = .thunk := by
    rw [Term.dupAt_shiftN]; exact S0.dupAt
  -- the two sides as `zip` of thunks, at `f := t`
  have hK := EqJ.subst hAB (EqJ.weaken (Γ' := Γ) (zip_map_keep (Δ := Δ) hA hB hC)) T2
    (by rw [hg]; exact Usage.le_thunk _) (by rw [hg]; exact Usage.le_thunk _)
  have hR := EqJ.subst hAB (EqJ.weaken (Γ' := Γ) (zip_map_recompute (Δ := Δ) hA hB hC)) T2
    (by rw [hg]; exact Usage.le_thunk _) (by rw [hg]; exact Usage.le_thunk _)
  simp only [List.append_eq, List.cons_append, List.nil_append, inst, shiftN_succ, shiftN_zero, map_inst,
    Nat.zero_add, Nat.lt_add_one, ↓reduceIte, zip_inst, Nat.reduceAdd, Nat.reduceLT, lt_self_iff_false, Nat.not_lt_zero,
    Nat.succ_ne_self, Nat.sub_self, reduceCtorEq, Nat.add_one_sub_one] at hK hR
  -- `λ a . (λ v u . v) (t a) = λ a u . t a`, by β at `t a`, which is stable
  have hβ : ([A.sig, C.sig] ++ Γ) ⊢[Δ] [rz| λ a . (λ v u . v) (~(t.shiftN 3) a)] =
      [rz| λ a u . ~(t.shiftN 4) a] ⦂ A ⟶ 𝟭 ⟶ B := by
    have Tta : (A :: [A.sig, C.sig] ++ Γ) ⊢[Δ] Term.app (t.shiftN 3) x₀ ⦂ B :=
      .app (HasType.shiftN [A, A.sig, C.sig] Tt) (.var rfl)
    have Tb : (B :: A :: [A.sig, C.sig] ++ Γ) ⊢[Δ] Term.lam (Term.var 1) ⦂ 𝟭 ⟶ B :=
      .lam .unit (.var rfl)
    have hg3 : (Term.app (t.shiftN 3) x₀).dupAt B = .thunk := by
      simpa [Term.dupAt, Term.dup, Term.dup_shift] using ht
    have h := EqJ.beta hB Tb Tta (by rw [hg3]; exact Usage.le_thunk _)
    simpa using EqJ.lam hA h
  eq_calc xs ys ⊢
      zip {B} {C} (map {B} ~(t.shiftN 2) xs) ys
    = { hK }
      map {B ⨂ C} (λ q . ((pr1 q) unit, pr2 q))
        (zip {𝟭 ⟶ B} {C} (map {𝟭 ⟶ B} (λ a . (λ v u . v) (~(t.shiftN 3) a)) xs) ys)
    = { hβ }
      map {B ⨂ C} (λ q . ((pr1 q) unit, pr2 q))
        (zip {𝟭 ⟶ B} {C} (map {𝟭 ⟶ B} (λ a u . ~(t.shiftN 4) a) xs) ys)
    = { hR }
      map {B ⨂ C} (λ p . (~(t.shiftN 3) (pr1 p), pr2 p)) (zip {A} {C} xs ys)

-- `zip_map` at the projection `λ p . pr1 p`
example {A B C : Typ} (hA : A.Closed) (hB : B.Closed) (hC : C.Closed) :
    [xs : (A ⨂ B).sig, ys : C.sig] ⊢[Δ]
      zip (map (λ p . pr1 p) xs) ys = map (λ q . (pr1 (pr1 q), pr2 q)) (zip xs ys)
        ⦂ (A ⨂ C).sig := by
  have h := zip_map (Δ := Δ) (Γ := []) (A := A ⨂ B) (B := A) (C := C) (t := [rz| λ p . pr1 p])
    (by solve_wf) hA hC (by eq_tc) (by rw [Term.dupAt_eq_thunk]; rfl)
  eq_calc xs ys ⊢
      zip (map (λ p . pr1 p) xs) ys
    = { h }
      map (λ q . ((λ p . pr1 p) (pr1 q), pr2 q)) (zip xs ys)
    = { beta }
      map (λ q . (pr1 (pr1 q), pr2 q)) (zip xs ys)

----------------------------------
-- The first signal, renewed    --
----------------------------------

/-- `zipWith (λ x y . x) xs ys = renew xs (tail ys)`, by uniqueness of fixed points. -/
theorem zipWith_fst_renew {A B : Typ} : A.Closed → B.Closed →
    [xs : A.sig, ys : B.sig] ⊢[Δ] zipWith (λ x y . x) xs ys = renew xs (tail ys) ⦂ A.sig := by
  intro hA hB
  fix_unique ih
  eq_calc xs ys ⊢ with
      K := λ w . case w of
          left z . zipWith (λ x y . x) z ys
        | right z . zipWith (λ x y . x) xs z
        | both a b . zipWith (λ x y . x) a b
      zipWith (λ x y . x) xs ys
    = { unfold zipWith, tail_self_atOp }
      head xs :: (delay K ⧁ select (xs @ tail xs) (ys @ tail ys))
    = { unfold atOp }
      head xs :: (delay K ⧁ select ((λ _ . xs) ▹ tail xs) ((λ _ . ys) ▹ tail ys))
    = { select_fmapE }
      head xs :: (delay K ⧁ (sel (λ _ . xs) (λ _ . ys) ▹ select (tail xs) (tail ys)))
    = { unfold sel fmapE }
      head xs :: (K ▹ ((λ y . case y of
          in1 e . in1 (case e of in1 a . in1 xs | in2 b . in2 ys)
        | in2 p . both xs ys) ▹ select (tail xs) (tail ys)))
    = { fmapE_comp }
      head xs :: (comp K (λ y . case y of
          in1 e . in1 (case e of in1 a . in1 xs | in2 b . in2 ys)
        | in2 p . both xs ys) ▹ select (tail xs) (tail ys))
    = { unfold comp fmapE, sum_eta3 }
      head xs :: (delay (λ w . case w of
          left a . zipWith (λ x y . x) xs ys
        | right b . zipWith (λ x y . x) xs ys
        | both _ _ . zipWith (λ x y . x) xs ys) ⧁ select (tail xs) (tail ys))
    = { ih }
      head xs :: (delay (λ w . case w of
          left a . renew xs (tail ys)
        | right b . renew xs (tail ys)
        | both _ _ . renew xs (tail ys)) ⧁ select (tail xs) (tail ys))
    = { sum_eta3, unfold renew }
      renew xs (tail ys)

/-- `map (λ p . pr1 p) (zip xs ys) = renew xs (tail ys)`, by `zipWith_fst_renew`. It is not `xs`
(`mapFstZip_not_derivable`): it is also updated when `ys` is. -/
theorem map_fst_zip_renew {A B : Typ} : A.Closed → B.Closed →
    [xs : A.sig, ys : B.sig] ⊢[Δ] map (λ p . pr1 p) (zip xs ys) = renew xs (tail ys) ⦂ A.sig := by
  intro hA hB
  eq_calc xs ys ⊢
      map (λ p . pr1 p) (zip xs ys)
    = { map_zip }
      zipWith (λ x y . (λ p . pr1 p) (x, y)) xs ys
    = { beta, zipWith_fst_renew }
      renew xs (tail ys)

----------------------------------
-- Sampling the first signal    --
----------------------------------

/-- `sample (zipWith (λ x y . x) xs ys) = sample xs`, as functions of the sampling signal:
`zipWith_fst_renew` and `sample_renew`. -/
theorem sample_zipWith_fst {A B C : Typ} : A.Closed → B.Closed → C.Closed →
    [xs : A.sig, ys : B.sig] ⊢[Δ]
      sample (zipWith (λ x y . x) xs ys) = sample xs ⦂ C.sig ⟶ (A ⨂ C).sig := by
  intro hA hB hC
  eq_calc xs ys ⊢
      sample (zipWith (λ x y . x) xs ys)
    = { zipWith_fst_renew }
      sample (renew xs (tail ys))
    = { sample_renew }
      sample xs

/-- `sample (map (λ p . pr1 p) (zip xs ys)) = sample xs`, as functions of the sampling signal:
`map_fst_zip_renew` and `sample_renew`. -/
theorem sample_map_fst_zip {A B C : Typ} : A.Closed → B.Closed → C.Closed →
    [xs : A.sig, ys : B.sig] ⊢[Δ]
      sample (map (λ p . pr1 p) (zip xs ys)) = sample xs ⦂ C.sig ⟶ (A ⨂ C).sig := by
  intro hA hB hC
  eq_calc xs ys ⊢
      sample (map (λ p . pr1 p) (zip xs ys))
    = { map_fst_zip_renew }
      sample (renew xs (tail ys))
    = { sample_renew }
      sample xs

-----------------------------------
-- Signals that are never updated --
-----------------------------------

/-- `zipWith f xs (const y) = map (λ x . f x y) xs`, by uniqueness of fixed points; the tail of `const y`
never fires (`select_neverR_fmapE`). -/
theorem zipWith_constR {A B C : Typ} : A.Closed → B.Closed → C.Closed →
    [f : A ⟶ B ⟶ C, xs : A.sig, y : B] ⊢[Δ]
      zipWith f xs (const y) = map (λ x . f x y) xs ⦂ C.sig := by
  intro hA hB hC
  fix_unique ih
  eq_calc f xs y ⊢ with
      k := λ w . case w of
               left z . zipWith {C} f z (const y)
             | right z . zipWith {C} f xs z
             | both a b . zipWith {C} f a b
      zipWith f xs (const y)
    = { unfold zipWith const, tail_never }
      f (head xs) y :: (delay k ⧁ select (tail xs) never)
    = { select_neverR_fmapE, unfold fmapE }
      f (head xs) y :: (k ▹ ((λ x . left x) ▹ tail xs))
    = { fmapE_comp }
      f (head xs) y :: (comp k (λ x . left x) ▹ tail xs)
    = { unfold comp fmapE }
      f (head xs) y :: (delay (λ w . zipWith f w (const y)) ⧁ tail xs)
    = { ih }
      f (head xs) y :: (delay (λ w . map (λ x . f x y) w) ⧁ tail xs)
    = { unfold map }
      f (head xs) y :: (delay (map (λ x . f x y)) ⧁ tail xs)
    = { unfold map }
      map (λ x . f x y) xs

/-- `zip xs (const y) = map (λ x . (x, y)) xs`: `zipWith_constR` at the pairing function. -/
theorem zip_constR {A B : Typ} : A.Closed → B.Closed →
    [xs : A.sig, y : B] ⊢[Δ] zip xs (const y) = map (λ x . (x, y)) xs ⦂ (A ⨂ B).sig := by
  intro hA hB
  eq_calc xs y ⊢
      zip xs (const y)
    = { zip_as_zipWith }
      zipWith (λ x y . (x, y)) xs (const y)
    = { zipWith_constR }
      map (λ x . (λ x y . (x, y)) x y) xs
    = { beta }
      map (λ x . (x, y)) xs

/-- `zipWith f (const x) ys = map (λ y . f x y) ys`: `zipWith_comm` and `zipWith_constR`. -/
theorem zipWith_constL {A B C : Typ} : A.Closed → B.Closed → C.Closed →
    [f : A ⟶ B ⟶ C, x : A, ys : B.sig] ⊢[Δ]
      zipWith f (const x) ys = map (λ y . f x y) ys ⦂ C.sig := by
  intro hA hB hC
  eq_calc f x ys ⊢
      zipWith f (const x) ys
    = { zipWith_comm }
      zipWith (λ y x . f x y) ys (const x)
    = { zipWith_constR }
      map (λ y . (λ y x . f x y) y x) ys
    = { beta }
      map (λ y . f x y) ys

/-- `zip (const x) ys = map (λ y . (x, y)) ys`: `zipWith_constL` at the pairing function. -/
theorem zip_constL {A B : Typ} : A.Closed → B.Closed →
    [x : A, ys : B.sig] ⊢[Δ] zip (const x) ys = map (λ y . (x, y)) ys ⦂ (A ⨂ B).sig := by
  intro hA hB
  eq_calc x ys ⊢
      zip (const x) ys
    = { zip_as_zipWith }
      zipWith (λ x y . (x, y)) (const x) ys
    = { zipWith_constL }
      map (λ y . (λ x y . (x, y)) x y) ys
    = { beta }
      map (λ y . (x, y)) ys

/-- `zipWith f (const x) (const y) = const (f x y)`: `zipWith_constR` and `map_const`. -/
theorem zipWith_const {A B C : Typ} : A.Closed → B.Closed → C.Closed →
    [f : A ⟶ B ⟶ C, x : A, y : B] ⊢[Δ] zipWith f (const x) (const y) = const (f x y) ⦂ C.sig := by
  intro hA hB hC
  eq_calc f x y ⊢
      zipWith f (const x) (const y)
    = { zipWith_constR }
      map (λ z . f z y) (const x)
    = { map_const }
      const ((λ z . f z y) x)
    = { beta }
      const (f x y)

/-- `zip (const x) (const y) = const (x, y)`: `zipWith_const` at the pairing function. -/
theorem zip_const {A B : Typ} : A.Closed → B.Closed →
    [x : A, y : B] ⊢[Δ] zip (const x) (const y) = const (x, y) ⦂ (A ⨂ B).sig := by
  intro hA hB
  eq_calc x y ⊢
      zip (const x) (const y)
    = { zip_as_zipWith }
      zipWith (λ x y . (x, y)) (const x) (const y)
    = { zipWith_const }
      const ((λ x y . (x, y)) x y)
    = { beta }
      const (x, y)

/-- `map (λ p . pr2 p) (zip (const x) ys) = ys`: `zip_constL`, `map_map_var` and `map_id_var`. -/
theorem map_snd_zip_const {A B : Typ} : A.Closed → B.Closed →
    [x : A, ys : B.sig] ⊢[Δ] map (λ p . pr2 p) (zip (const x) ys) = ys ⦂ B.sig := by
  intro hA hB
  eq_calc x ys ⊢
      map (λ p . pr2 p) (zip (const x) ys)
    = { zip_constL }
      map (λ p . pr2 p) (map (λ y . (x, y)) ys)
    = { map_map_var }
      map ((λ p . pr2 p) ∘ (λ y . (x, y))) ys
    = { beta, map_id_var }
      ys

end Equality
