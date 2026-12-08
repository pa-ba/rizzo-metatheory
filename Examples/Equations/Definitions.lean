import Examples.Equations.Atoms

/-!
The defining equations of the library combinators at a `::`, the pattern variables arbitrary
terms. They hold as equations, not only as owned ones, since each combinator consumes the
tail of its pattern inside the tail of a `::`.
-/

open Term Typ EqCalc

variable {Δ : ChanCtx}

namespace Equality

open RizzoNotation

/-- `map f (s :: t) = f s :: (map f ▹ t)`. -/
theorem map_sig {A B : Typ} : A.Closed → B.Closed →
    [f : A ⟶ B, s : A, t : Ⓔ A.sig] ⊢[Δ]
      map f (s :: t) = f s :: (map f ▹ t) ⦂ B.sig := by
  intro hA hB
  eq_calc f s t ⊢
      map f (s :: t)
    = { unfold map, tail_sig }
      f s :: (delay (map f) ⧁ t)
    = { unfold fmapE }
      f s :: (map f ▹ t)

/-- `scan f b (s :: t) = let b' = f b s in b' :: (scan f b' ▹ t)`. -/
theorem scan_sig {A B : Typ} : A.Closed → B.Closed →
    [f : B ⟶ A ⟶ B, b : B, s : A, t : Ⓔ A.sig] ⊢[Δ]
      scan f b (s :: t) = let b' = f b s in b' :: (scan f b' ▹ t) ⦂ B.sig := by
  intro hA hB
  eq_calc f b s t ⊢
      scan f b (s :: t)
    = { unfold scan, tail_sig }
      let b' = f b s in b' :: (delay (scan f b') ⧁ t)
    = { unfold fmapE }
      let b' = f b s in b' :: (scan f b' ▹ t)

/-- `switch (s :: t) d = s :: (k ▹ select t d)`: `s` runs on until `t` ticks (and `d` does not), or `d`
replaces the whole signal. -/
theorem switch_sig {A : Typ} : A.Closed →
    [s : A, t : Ⓔ A.sig, d : Ⓔ A.sig] ⊢[Δ]
      switch (s :: t) d
        = s :: (delay (λ w . case w of
            left z . switch {A} z d
          | right d' . d'
          | both _ d' . d') ⧁ select t d) ⦂ A.sig := by
  intro hA
  eq_calc s t d ⊢
      switch (s :: t) d
    = { unfold switch, tail_sig }
      s :: (delay (λ w . case w of
            left z . switch {A} z d
          | right d' . d'
          | both _ d' . d') ⧁ select t d)

/-- `sample xs (s :: t) = (head xs, s) :: (map (λ y . (head xs, y)) ▹ t)`: the head of `xs` is read
when the sampling signal is, and again at each of its updates. -/
theorem sample_sig {A B : Typ} : A.Closed → B.Closed →
    [xs : A.sig, s : B, t : Ⓔ B.sig] ⊢[Δ]
      sample xs (s :: t) = (head xs, s) :: (map (λ y . (head xs, y)) ▹ t) ⦂ (A ⨂ B).sig := by
  intro hA hB
  eq_calc xs s t ⊢
      sample xs (s :: t)
    = { unfold sample map, tail_sig }
      (head xs, s) :: (delay (map (λ y . (head xs, y))) ⧁ t)
    = { unfold fmapE }
      (head xs, s) :: (map (λ y . (head xs, y)) ▹ t)

/-- `renew x d = head x :: ((λ _ . renew x d) ▹ select (tail x) d)`: `renew` keeps its signal, so its
equation is at the signal itself. -/
theorem renew_sig {A B : Typ} : A.Closed → B.Closed →
    [x : A.sig, d : Ⓔ B] ⊢[Δ]
      renew x d = head x :: ((λ _ . renew x d) ▹ select (tail x) d) ⦂ A.sig := by
  intro hA hB
  eq_calc x d ⊢
      renew x d
    = { unfold renew }
      head x :: (delay (λ _ . renew x d) ⧁ select (tail x) d)
    = { unfold fmapE }
      head x :: ((λ _ . renew x d) ▹ select (tail x) d)

/-- `tail (map f xs) ≗ map f ▹ tail xs`: the next update of `map f xs` is `xs`'s, mapped. -/
theorem tail_map {A B : Typ} : A.Closed → B.Closed →
    [f : A ⟶ B, xs : A.sig] ⊢[Δ] tail (map f xs) ≗ map f ▹ tail xs ⦂ Ⓔ B.sig := by
  intro hA hB
  eq_calc f xs ⊢
      tail (map f xs)
    = { sig_eta }
      tail (map f (head xs :: tail xs))
    = { map_sig }
      tail (f (head xs) :: (map f ▹ tail xs))
    ≗ { tail_sig }
      map f ▹ tail xs

end Equality
