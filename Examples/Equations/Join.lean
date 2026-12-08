import Examples.Equations.Switch

/-!
The signal laws for `joinS`, derived by calculation in the equational theory: the monad
laws of `Sig`, with `const` as unit and `joinS` as multiplication.
-/

open Term Typ EqCalc

variable {Δ : ChanCtx}

namespace Equality

open RizzoNotation

/-- `head (joinS xss) = head (head xss)`: the current value is that of the current inner signal. -/
theorem head_joinS {A : Typ} : A.Closed →
    [xss : A.sig.sig] ⊢[Δ] head (joinS xss) = head (head xss) ⦂ A := by
  intro hA
  eq_calc xss ⊢
      head (joinS xss)
    = { unfold joinS switch }
      head (head xss)

/-- `joinS (s :: t) = switch s (joinS ▹ t)`, the defining equation, by `switch_keep_fmapE`. -/
theorem joinS_sig {A : Typ} : A.Closed →
    [s : A.sig, t : Ⓔ A.sig.sig] ⊢[Δ] joinS (s :: t) = switch s (joinS ▹ t) ⦂ A.sig := by
  intro hA
  eq_calc s t ⊢
      joinS (s :: t)
    = { unfold joinS fmapE }
      switch s (joinS ▹ tail (s :: t))
    = { switch_keep_fmapE }
      switch s (joinS ▹ t)

/-- `joinS (const xs) = xs`: an outer signal never updated follows its one inner signal. -/
theorem joinS_const {A : Typ} : A.Closed → [xs : A.sig] ⊢[Δ] joinS (const xs) = xs ⦂ A.sig := by
  intro hA
  eq_calc xs ⊢
      joinS (const xs)
    = { unfold const joinS, tail_never }
      switch xs (delay joinS ⧁ never)
    = { appE_never }
      switch xs never
    = { switch_never }
      xs

/-- `joinS (map const xs) = xs`, by uniqueness of fixed points: each update of `xs`
switches to a constant signal of its new value. -/
theorem joinS_map_const {A : Typ} : A.Closed →
    [xs : A.sig] ⊢[Δ] joinS (map (λ x . const x) xs) = xs ⦂ A.sig := by
  intro hA
  fix_unique ih
  eq_calc xs ⊢
      joinS (map (λ x . const x) xs)
    = { unfold map fmapE }
      joinS (const (head xs) :: (map (λ x . const x) ▹ tail xs))
    = { joinS_sig }
      switch (const (head xs)) (joinS ▹ (map (λ x . const x) ▹ tail xs))
    = { switch_const }
      head xs :: (joinS ▹ (map (λ x . const x) ▹ tail xs))
    = { fmapE_comp }
      head xs :: (comp joinS (map (λ x . const x)) ▹ tail xs)
    = { unfold comp fmapE }
      head xs :: (delay (λ y . joinS (map (λ x . const x) y)) ⧁ tail xs)
    = { ih }
      head xs :: (delay (λ y . y) ⧁ tail xs)
    = { unfold fmapE }
      head xs :: ((λ y . y) ▹ tail xs)
    = { fmapE_id }
      head xs :: tail xs
    = { sig_eta }
      xs

/-- `map f (joinS xss) = joinS (map (map f) xss)`, by uniqueness of fixed points:
mapping the joined signal maps every inner signal. -/
theorem map_joinS {A B : Typ} : A.Closed → B.Closed →
    [f : A ⟶ B, xss : A.sig.sig] ⊢[Δ]
      map f (joinS xss) = joinS (map (λ xs . map f xs) xss) ⦂ B.sig := by
  intro hA hB
  fix_unique ih
  eq_calc f xss ⊢
      map f (joinS xss)
    = { unfold joinS fmapE }
      map f (switch (head xss) (joinS ▹ tail xss))
    = { map_switch }
      switch (map f (head xss)) (map f ▹ (joinS ▹ tail xss))
    = { fmapE_comp }
      switch (map f (head xss)) (comp (map f) joinS ▹ tail xss)
    = { unfold comp fmapE }
      switch (map f (head xss)) (delay (λ y . map f (joinS y)) ⧁ tail xss)
    = { ih }
      switch (map f (head xss)) (delay (λ y . joinS (map (λ xs . map f xs) y)) ⧁ tail xss)
    = { unfold fmapE comp }
      switch (map f (head xss)) (comp joinS (map (λ xs . map f xs)) ▹ tail xss)
    = { fmapE_comp }
      switch (map f (head xss)) (joinS ▹ (map (λ xs . map f xs) ▹ tail xss))
    = { joinS_sig }
      joinS (map f (head xss) :: (map (λ xs . map f xs) ▹ tail xss))
    = { unfold map fmapE }
      joinS (map (λ xs . map f xs) xss)

/-- `joinS (joinS xsss) = joinS (map joinS xsss)`, by uniqueness of fixed points: both
sides switch when the middle or the outer signal is updated, the outer taking priority
(`switch_switch`). -/
theorem joinS_joinS {A : Typ} : A.Closed →
    [xsss : A.sig.sig.sig] ⊢[Δ]
      joinS (joinS xsss) = joinS (map (λ xss . joinS xss) xsss) ⦂ A.sig := by
  intro hA
  fix_unique ih
  eq_calc xsss ⊢ with
      k₁ := λ y . case y of left z . switch {A.sig} z (joinS ▹ tail xsss) | right d . d | both _ d . d,
      J := map {A.sig} (λ xss . joinS {A} xss),
      d₂ := joinS {A} ▹ (J ▹ tail xsss),
      race := λ y . case y of left s . switch {A} s d₂ | right s . s | both _ b . b,
      m := λ y . case y of in1 e . in1 (case e of in1 a . in1 (joinS {A} a) | in2 b . in2 (joinS {A} (J b)))
             | in2 p . both (joinS {A} (pr1 p)) (joinS {A} (J (pr2 p)))
      joinS (joinS xsss)
    = { unfold joinS fmapE }
      joinS (switch (head xsss) (joinS ▹ tail xsss))
    = { sig_eta }
      joinS (switch (head (head xsss) :: tail (head xsss)) (joinS ▹ tail xsss))
    = { unfold switch }
      joinS (head (head xsss) :: (delay k₁ ⧁ select (tail (head (head xsss) :: tail (head xsss))) (joinS ▹ tail xsss)))
    = { tail_sig }
      joinS (head (head xsss) :: (delay k₁ ⧁ select (tail (head xsss)) (joinS ▹ tail xsss)))
    = { joinS_sig }
      switch (head (head xsss)) (joinS ▹ (delay k₁ ⧁ select (tail (head xsss)) (joinS ▹ tail xsss)))
    = { unfold fmapE }
      switch (head (head xsss)) (joinS ▹ (k₁ ▹ select (tail (head xsss)) (joinS ▹ tail xsss)))
    = { unfold fmapE, fmapE_id }
      switch (head (head xsss)) (joinS ▹ (k₁ ▹ select ((λ x . x) ▹ tail (head xsss)) (joinS ▹ tail xsss)))
    = { select_fmapE }
      switch (head (head xsss)) (joinS ▹ (k₁ ▹ (sel (λ x . x) joinS ▹ select (tail (head xsss)) (tail xsss))))
    = { fmapE_comp }
      switch (head (head xsss)) (joinS ▹ (comp k₁ (sel (λ x . x) joinS) ▹ select (tail (head xsss)) (tail xsss)))
    = { unfold comp sel, sum_eta3 }
      switch (head (head xsss)) (joinS ▹ ((λ y . case y of
              left xss . switch xss (joinS ▹ tail xsss)
            | right xsss' . joinS xsss'
            | both _ xsss' . joinS xsss') ▹ select (tail (head xsss)) (tail xsss)))
    = { fmapE_comp }
      switch (head (head xsss)) (comp joinS (λ y . case y of
              left xss . switch xss (joinS ▹ tail xsss)
            | right xsss' . joinS xsss'
            | both _ xsss' . joinS xsss') ▹ select (tail (head xsss)) (tail xsss))
    = { unfold comp, sum_eta3 }
      switch (head (head xsss)) ((λ y . case y of
              left xss . joinS (switch xss (joinS ▹ tail xsss))
            | right xsss' . joinS (joinS xsss')
            | both _ xsss' . joinS (joinS xsss')) ▹ select (tail (head xsss)) (tail xsss))
    = { joinS_sig }
      switch (head (head xsss)) ((λ y . case y of
              left xss . joinS (joinS (xss :: tail xsss))
            | right xsss' . joinS (joinS xsss')
            | both _ xsss' . joinS (joinS xsss')) ▹ select (tail (head xsss)) (tail xsss))
    = { unfold fmapE }
      switch (head (head xsss)) (delay (λ y . case y of
              left xss . joinS (joinS (xss :: tail xsss))
            | right xsss' . joinS (joinS xsss')
            | both _ xsss' . joinS (joinS xsss'))
            ⧁ select (tail (head xsss)) (tail xsss))
    = { ih }
      switch (head (head xsss)) (delay (λ y . case y of
              left xss . joinS (J (xss :: tail xsss))
            | right xsss' . joinS (J xsss')
            | both _ xsss' . joinS (J xsss'))
            ⧁ select (tail (head xsss)) (tail xsss))
    = { unfold map }
      switch (head (head xsss)) (delay (λ y . case y of
              left xss . joinS (joinS xss :: (delay J ⧁ tail (xss :: tail xsss)))
            | right xsss' . joinS (J xsss')
            | both _ xsss' . joinS (J xsss'))
            ⧁ select (tail (head xsss)) (tail xsss))
    = { tail_sig }
      switch (head (head xsss)) (delay (λ y . case y of
              left xss . joinS (joinS xss :: (delay J ⧁ tail xsss))
            | right xsss' . joinS (J xsss')
            | both _ xsss' . joinS (J xsss'))
            ⧁ select (tail (head xsss)) (tail xsss))
    = { unfold fmapE }
      switch (head (head xsss)) ((λ y . case y of
              left xss . joinS (joinS xss :: (J ▹ tail xsss))
            | right xsss' . joinS (J xsss')
            | both _ xsss' . joinS (J xsss')) ▹ select (tail (head xsss)) (tail xsss))
    = { joinS_sig }
      switch (head (head xsss)) ((λ y . case y of
              left xss . switch (joinS xss) d₂
            | right xsss' . joinS (J xsss')
            | both _ xsss' . joinS (J xsss')) ▹ select (tail (head xsss)) (tail xsss))
    = { unfold comp, sum_eta3 }
      switch (head (head xsss)) (comp race m ▹ select (tail (head xsss)) (tail xsss))
    = { fmapE_comp }
      switch (head (head xsss)) (race ▹ (m ▹ select (tail (head xsss)) (tail xsss)))
    = { unfold sel }
      switch (head (head xsss)) (race ▹ (sel (joinS {A}) (λ xsss' . joinS {A} (J xsss'))
        ▹ select (tail (head xsss)) (tail xsss)))
    = { select_fmapE }
      switch (head (head xsss)) (race ▹ select (joinS ▹ tail (head xsss)) ((λ xsss' . joinS {A} (J xsss')) ▹ tail xsss))
    = { unfold comp }
      switch (head (head xsss)) (race ▹ select (joinS ▹ tail (head xsss)) (comp (joinS {A}) J ▹ tail xsss))
    = { fmapE_comp }
      switch (head (head xsss)) (race ▹ select (joinS ▹ tail (head xsss)) d₂)
    = { switch_switch }
      switch (switch (head (head xsss)) (joinS ▹ tail (head xsss))) d₂
    = { joinS_sig }
      switch (joinS (head (head xsss) :: tail (head xsss))) d₂
    = { sig_eta }
      switch (joinS (head xsss)) d₂
    = { joinS_sig }
      joinS (joinS (head xsss) :: (J ▹ tail xsss))
    = { unfold map fmapE }
      joinS (map (λ xss . joinS xss) xsss)

end Equality
