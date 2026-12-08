import Examples.Equations.Map

/-!
Laws for `scan`, `scanMap` and `scanAwait`.

The `let` in the unfolding of `scan` stays: `f b (head s)` has dup `1`
and is used under the `delay`, so β does not apply.
-/

open Term Typ EqCalc

variable {Δ : ChanCtx}

namespace Equality

open RizzoNotation

/-- `map p ∘ scan f b = scanMap f p b`, by uniqueness of fixed points. -/
theorem map_scan {A B C : Typ} : A.Closed → B.Closed → C.Closed →
    [f : B ⟶ A ⟶ B, p : B ⟶ C, b : B] ⊢[Δ]
      map p ∘ scan f b = scanMap f p b ⦂ A.sig ⟶ C.sig := by
  intro hA hB hC
  fix_unique ih
  eq_calc f p b ⊢
      map p ∘ scan f b
    = { unfold scan map, tail_sig }
      λ y . let b' = f b (head y) in p b' :: (delay (map p) ⧁ (delay (scan f b') ⧁ tail y))
    = { unfold fmapE }
      λ y . let b' = f b (head y) in p b' :: (map p ▹ (scan f b' ▹ tail y))
    = { fmapE_comp }
      λ y . let b' = f b (head y) in
        p b' :: (comp (map p) (scan f b') ▹ tail y)
    = { unfold comp fmapE }
      λ y . let b' = f b (head y) in p b' :: (delay (map p ∘ scan f b') ⧁ tail y)
    = { ih }
      λ y . let b' = f b (head y) in p b' :: (delay (scanMap f p b') ⧁ tail y)
    = { unfold scanMap }
      scanMap f p b

/-- `scan g c ∘ scanMap f p b = scanMap F snd (b, c)` with
`F = λ (b, c) a . let b' = f b a in (b', g c (p b'))`, by uniqueness of fixed points.
The pair holds `b'`, not `p b'`: `f (p b) a` is not `p (f b a)`. -/
theorem scan_scanMap {A B C D : Typ} : A.Closed → B.Closed → C.Closed → D.Closed →
    [f : B ⟶ A ⟶ B, p : B ⟶ C, g : D ⟶ C ⟶ D, b : B, c : D] ⊢[Δ]
      scan g c ∘ scanMap f p b =
        scanMap (λ (b, c) a . let b' = f b a in (b', g c (p b'))) (λ x . pr2 x) (b, c) ⦂
      A.sig ⟶ D.sig := by
  intro hA hB hC hD
  fix_unique ih
  eq_calc f p g b c ⊢ with F := λ (b, c) a . let b' = f b a in (b', g c (p b')), snd := λ x . pr2 x
      scan g c ∘ scanMap f p b
    = { unfold scanMap scan }
      λ y . let b' = f b (head y) in let z = p b' in let c' = g c z in
        c' :: (delay (scan g c') ⧁ tail (z :: (delay (scanMap f p b') ⧁ tail y)))
    = { tail_sig }
      λ y . let b' = f b (head y) in let z = p b' in let c' = g c z in
        c' :: (delay (scan g c') ⧁ (delay (scanMap f p b') ⧁ tail y))
    = { unfold fmapE }
      λ y . let b' = f b (head y) in let c' = g c (p b') in
        c' :: (scan g c' ▹ (scanMap f p b' ▹ tail y))
    = { fmapE_comp }
      λ y . let b' = f b (head y) in let c' = g c (p b') in
        c' :: (comp (scan g c') (scanMap f p b') ▹ tail y)
    = { unfold comp fmapE }
      λ y . let b' = f b (head y) in let c' = g c (p b') in
        c' :: (delay (scan g c' ∘ scanMap f p b') ⧁ tail y)
    = { ih }
      λ y . let b' = f b (head y) in let c' = g c (p b') in
        c' :: (delay (scanMap F snd (b', c')) ⧁ tail y)
    = { unfold scanMap }
      scanMap F snd (b, c)

/-- `scan g c ∘ scan f b = scanMap F snd (b, c)` with
`F = λ (b, c) a . let b' = f b a in (b', g c b')`: `scan_scanMap` at `p = λ x . x`. -/
theorem scan_scan {A B C : Typ} : A.Closed → B.Closed → C.Closed →
    [f : B ⟶ A ⟶ B, g : C ⟶ B ⟶ C, b : B, c : C] ⊢[Δ]
      scan g c ∘ scan f b =
        scanMap (λ (b, c) a . let b' = f b a in (b', g c b')) (λ x . pr2 x) (b, c) ⦂
      A.sig ⟶ C.sig := by
  intro hA hB hC
  eq_calc f g b c ⊢ with F := λ (b, c) a . let b' = f b a in (b', g c b'), snd := λ x . pr2 x
      scan g c ∘ scan f b
    = { map_id_var, beta }
      λ y . scan g c ((map (λ x . x) ∘ scan f b) y)
    = { map_scan }
      scan g c ∘ scanMap f (λ x . x) b
    = { scan_scanMap }
      scanMap (λ (b, c) a . let b' = f b a in (b', g c ((λ x . x) b'))) snd (b, c)
    = { beta }
      scanMap F snd (b, c)

/-- `scan f b ∘ map g = scan (λ b a . f b (g a)) b`, by uniqueness of fixed points: scanning
a mapped signal is scanning with the composed step. -/
theorem scan_map {A B C : Typ} : A.Closed → B.Closed → C.Closed →
    [f : C ⟶ B ⟶ C, g : A ⟶ B, b : C] ⊢[Δ]
      scan f b ∘ map g = scan (λ b a . f b (g a)) b ⦂ A.sig ⟶ C.sig := by
  intro hA hB hC
  fix_unique ih
  eq_calc f g b ⊢ with F := λ b a . f b (g a)
      scan f b ∘ map g
    = { unfold map scan }
      λ y . let a = g (head y) in let b' = f b a in
        b' :: (delay (scan f b') ⧁ tail (a :: (delay (map g) ⧁ tail y)))
    = { tail_sig }
      λ y . let a = g (head y) in let b' = f b a in
        b' :: (delay (scan f b') ⧁ (delay (map g) ⧁ tail y))
    = { unfold fmapE }
      λ y . let b' = f b (g (head y)) in b' :: (scan f b' ▹ (map g ▹ tail y))
    = { fmapE_comp }
      λ y . let b' = f b (g (head y)) in b' :: (comp (scan f b') (map g) ▹ tail y)
    = { unfold comp fmapE }
      λ y . let b' = f b (g (head y)) in b' :: (delay (scan f b' ∘ map g) ⧁ tail y)
    = { ih }
      λ y . let b' = f b (g (head y)) in b' :: (delay (scan F b') ⧁ tail y)
    = { unfold scan }
      scan F b

/-- `scan f b (map g xs) = scan (λ b a . f b (g a)) b xs`. -/
theorem scan_map_var {A B C : Typ} : A.Closed → B.Closed → C.Closed →
    [f : C ⟶ B ⟶ C, g : A ⟶ B, b : C, xs : A.sig] ⊢[Δ]
      scan f b (map g xs) = scan (λ b a . f b (g a)) b xs ⦂ C.sig := by
  intro hA hB hC
  eq_calc f g b xs ⊢
      scan f b (map g xs)
    = { beta }
      (scan f b ∘ map g) xs
    = { scan_map }
      scan (λ b a . f b (g a)) b xs

/-- `scanAwait f b (map g ▹ d) = scanAwait (λ b a . f b (g a)) b d`: the later updates are
mapped before they are scanned. -/
theorem scanAwait_map {A B C : Typ} : A.Closed → B.Closed → C.Closed →
    [f : C ⟶ B ⟶ C, g : A ⟶ B, b : C, d : Ⓔ A.sig] ⊢[Δ]
      scanAwait f b (map g ▹ d) = scanAwait (λ b a . f b (g a)) b d ⦂ C.sig := by
  intro hA hB hC
  eq_calc f g b d ⊢
      scanAwait f b (map g ▹ d)
    = { unfold scanAwait }
      b :: (scan f b ▹ (map g ▹ d))
    = { fmapE_comp }
      b :: (comp (scan f b) (map g) ▹ d)
    = { unfold comp, scan_map }
      b :: (scan (λ b a . f b (g a)) b ▹ d)
    = { unfold scanAwait }
      scanAwait (λ b a . f b (g a)) b d

/-- `scan f b xs = let b' = f b (head xs) in scanAwait f b' (tail xs)`: a scan is a scan of the
later updates from the first accumulated value. -/
theorem scan_as_scanAwait {A B : Typ} : A.Closed → B.Closed →
    [f : B ⟶ A ⟶ B, b : B, xs : A.sig] ⊢[Δ]
      scan f b xs = let b' = f b (head xs) in scanAwait f b' (tail xs) ⦂ B.sig := by
  intro hA hB
  eq_calc f b xs ⊢
      scan f b xs
    = { unfold scan }
      let b' = f b (head xs) in b' :: (delay (scan f b') ⧁ tail xs)
    = { unfold fmapE scanAwait }
      let b' = f b (head xs) in scanAwait f b' (tail xs)

-----------------------------------
-- Inputs never updated          --
-----------------------------------

/-- `scan f b (const a) = const (f b a)`, without induction. -/
theorem scan_const {A B : Typ} : A.Closed → B.Closed →
    [f : B ⟶ A ⟶ B, b : B, a : A] ⊢[Δ] scan f b (const a) = const (f b a) ⦂ B.sig := by
  intro hA hB
  eq_calc f b a ⊢
      scan f b (const a)
    = { unfold const scan }
      let b' = f b a in b' :: (delay (scan f b') ⧁ tail (a :: never))
    = { tail_sig }
      let b' = f b a in b' :: (delay (scan f b') ⧁ never)
    = { appE_never }
      let b' = f b a in b' :: never
    = { unfold const }
      const (f b a)

/-- `scanAwait f b never = const b`, without induction. -/
theorem scanAwait_never {A B : Typ} : A.Closed → B.Closed →
    [f : B ⟶ A ⟶ B, b : B] ⊢[Δ] scanAwait f b never = const b ⦂ B.sig := by
  intro hA hB
  eq_calc f b ⊢
      scanAwait f b never
    = { unfold scanAwait fmapE const, appE_never }
      const b

-----------------------------------
-- Map as a scan                 --
-----------------------------------

/-- `map f = scan (λ _ a . f a) b` for any `b`, by uniqueness of fixed points. -/
theorem map_as_scan {A B : Typ} : A.Closed → B.Closed →
    [f : A ⟶ B, b : B] ⊢[Δ] map f = scan (λ _ a . f a) b ⦂ A.sig ⟶ B.sig := by
  intro hA hB
  fix_unique ih
  eq_calc f b ⊢
      map f
    = { unfold map }
      λ s . let b' = f (head s) in b' :: (delay (map f) ⧁ tail s)
    = { ih }
      λ s . let b' = f (head s) in b' :: (delay (scan (λ _ a . f a) b') ⧁ tail s)
    = { unfold scan }
      scan (λ _ a . f a) b

/-- `scan (λ _ a . a) b xs = xs`: keeping the newest element is the identity. -/
theorem scan_newest {A B : Typ} : A.Closed → B.Closed →
    [b : A, xs : A.sig] ⊢[Δ] scan (λ _ a . a) b xs = xs ⦂ A.sig := by
  intro hA hB
  eq_calc b xs ⊢
      scan (λ _ a . a) b xs
    = { beta }
      scan (λ _ a . (λ x . x) a) b xs
    = { map_as_scan }
      map (λ x . x) xs
    = { map_id_var }
      xs

/-- `map p (scanAwait f b s) = p b :: (scanMap f p b ▹ s)`, from `map_scan`. -/
theorem map_scanAwait {A B C : Typ} : A.Closed → B.Closed → C.Closed →
    [f : B ⟶ A ⟶ B, p : B ⟶ C, b : B, s : Ⓔ A.sig] ⊢[Δ]
      map p (scanAwait f b s) = p b :: (scanMap f p b ▹ s) ⦂ C.sig := by
  intro hA hB hC
  eq_calc f p b s ⊢
      map p (scanAwait f b s)
    = { unfold scanAwait map, tail_sig }
      p b :: (delay (map p) ⧁ (scan f b ▹ s))
    = { unfold fmapE }
      p b :: (map p ▹ (scan f b ▹ s))
    = { fmapE_comp }
      p b :: (comp (map p) (scan f b) ▹ s)
    = { unfold comp, map_scan }
      p b :: (scanMap f p b ▹ s)

-----------------------------------
-- Scan across a switch          --
-----------------------------------

/-- `scan f b (switch xs d) = switchS (scan f b xs) ((λ ys acc . scan f acc ys) ▹ d)`,
by uniqueness of fixed points: the accumulator carries over the switch (the naive
`switch (scan f b xs) (scan f b ▹ d)` would restart from `b`). -/
theorem scan_switch {A B : Typ} : A.Closed → B.Closed →
    [f : B ⟶ A ⟶ B, b : B, xs : A.sig, d : Ⓔ A.sig] ⊢[Δ]
      scan f b (switch xs d) = switchS (scan f b xs) ((λ ys acc . scan f acc ys) ▹ d) ⦂
      B.sig := by
  intro hA hB
  fix_unique ih
  eq_calc f b xs d ⊢ with
      D := (λ ys acc . scan {B} f acc ys) ▹ d,
      k := λ y . case y of left z . switch {A} z d | right d' . d' | both _ d' . d'
      scan f b (switch xs d)
    = { unfold scan switch, tail_sig }
      let b' = f b (head xs) in b' :: (delay (scan f b') ⧁ (delay k ⧁ select (tail xs) d))
    = { unfold fmapE }
      let b' = f b (head xs) in b' :: (scan f b' ▹ (k ▹ select (tail xs) d))
    = { fmapE_comp }
      let b' = f b (head xs) in b' :: (comp (scan f b') k ▹ select (tail xs) d)
    = { unfold comp fmapE, sum_eta3 }
      let b' = f b (head xs) in b' :: (delay (λ w . case w of
          left z . scan f b' (switch z d)
        | right d' . scan f b' d'
        | both _ y . scan f b' y) ⧁ select (tail xs) d)
    = { ih }
      let b' = f b (head xs) in b' :: (delay (λ w . case w of
          left z . switchS (scan f b' z) D
        | right d' . scan f b' d'
        | both _ y . scan f b' y) ⧁ select (tail xs) d)
    = { sum_eta3, unfold fmapE comp }
      let b' = f b (head xs) in b' :: (comp
          (λ y . case y of left u . switchS u D | right u . u b' | both _ x₂ . x₂ b')
          (λ y . case y of
              in1 e . in1 (case e of in1 a . in1 (scan f b' a) | in2 c . in2 (λ acc . scan f acc c))
            | in2 p . both (scan f b' (pr1 p)) (λ acc . scan f acc (pr2 p))) ▹ select (tail xs) d)
    = { fmapE_comp }
      let b' = f b (head xs) in b' :: ((λ y . case y of left u . switchS u D | right u . u b' | both _ x₂ . x₂ b')
          ▹ ((λ y . case y of
              in1 e . in1 (case e of in1 a . in1 (scan f b' a) | in2 c . in2 (λ acc . scan f acc c))
            | in2 p . both (scan f b' (pr1 p)) (λ acc . scan f acc (pr2 p))) ▹ select (tail xs) d))
    = { unfold sel }
      let b' = f b (head xs) in b' :: ((λ y . case y of left u . switchS u D | right u . u b' | both _ x₂ . x₂ b')
          ▹ (sel (scan f b') (λ ys acc . scan f acc ys) ▹ select (tail xs) d))
    = { select_fmapE }
      let b' = f b (head xs) in b' :: ((λ y . case y of left u . switchS u D | right u . u b' | both _ x₂ . x₂ b')
          ▹ select (scan f b' ▹ tail xs) D)
    = { unfold fmapE }
      let b' = f b (head xs) in b' :: (delay (λ y . case y of left u . switchS u D | right u . u b' | both _ x₂ . x₂ b')
          ⧁ select (delay (scan f b') ⧁ tail xs) D)
    = { tail_sig, unfold scan switchS }
      switchS (scan f b xs) D

/-- `switch xs d = switchS xs ((λ ys acc . ys) ▹ d)`, from `scan_switch` at the
identity `scan`. The `scan` stays `scan (λ _ a . (λ x . x) a)`: a lemma hint
is not normalised. -/
theorem switch_as_switchS {A : Typ} : A.Closed →
    [xs : A.sig, d : Ⓔ A.sig] ⊢[Δ] switch xs d = switchS xs ((λ ys acc . ys) ▹ d) ⦂ A.sig := by
  intro hA
  eq_calc xs d ⊢
      switch xs d
    = { map_id_var }
      map (λ x . x) (switch xs d)
    = { map_as_scan }
      scan (λ _ a . (λ x . x) a) (head xs) (switch xs d)
    = { scan_switch }
      switchS (scan (λ _ a . (λ x . x) a) (head xs) xs)
        ((λ ys acc . scan (λ _ a . (λ x . x) a) acc ys) ▹ d)
    = { map_as_scan }
      switchS (map (λ x . x) xs) ((λ ys acc . map (λ x . x) ys) ▹ d)
    = { map_id_var }
      switchS xs ((λ ys acc . ys) ▹ d)

-----------------------------------
-- Projections of pair scans     --
-----------------------------------

/-- `map fst ∘ scan G (b, c) = scan f b` with `G = λ (b, c) a . (f b a, g c a)`,
by uniqueness of fixed points. -/
theorem map_fst_scan_pair {A B C : Typ} : A.Closed → B.Closed → C.Closed →
    [f : B ⟶ A ⟶ B, g : C ⟶ A ⟶ C, b : B, c : C] ⊢[Δ]
      map (λ x . pr1 x) ∘ scan (λ (b, c) a . (f b a, g c a)) (b, c) = scan f b ⦂
      A.sig ⟶ B.sig := by
  intro hA hB hC
  fix_unique ih
  eq_calc f g b c ⊢ with G := λ (b, c) a . (f b a, g c a), fst := λ x . pr1 x
      map fst ∘ scan G (b, c)
    = { map_scan }
      scanMap G fst (b, c)
    = { unfold scanMap, map_scan }
      λ y . let b' = f b (head y) in let c' = g c (head y) in
        b' :: (delay (map fst ∘ scan G (b', c')) ⧁ tail y)
    = { ih }
      λ y . let b' = f b (head y) in let c' = g c (head y) in b' :: (delay (scan f b') ⧁ tail y)
    = { unfold scan }
      scan f b

/-- `map snd ∘ scan G (b, c) = scan g c` with `G = λ (b, c) a . (f b a, g c a)`,
by uniqueness of fixed points. -/
theorem map_snd_scan_pair {A B C : Typ} : A.Closed → B.Closed → C.Closed →
    [f : B ⟶ A ⟶ B, g : C ⟶ A ⟶ C, b : B, c : C] ⊢[Δ]
      map (λ x . pr2 x) ∘ scan (λ (b, c) a . (f b a, g c a)) (b, c) = scan g c ⦂
      A.sig ⟶ C.sig := by
  intro hA hB hC
  fix_unique ih
  eq_calc f g b c ⊢ with G := λ (b, c) a . (f b a, g c a), snd := λ x . pr2 x
      map snd ∘ scan G (b, c)
    = { map_scan }
      scanMap G snd (b, c)
    = { unfold scanMap, map_scan }
      λ y . let b' = f b (head y) in let c' = g c (head y) in
        c' :: (delay (map snd ∘ scan G (b', c')) ⧁ tail y)
    = { ih }
      λ y . let b' = f b (head y) in let c' = g c (head y) in c' :: (delay (scan g c') ⧁ tail y)
    = { unfold scan }
      scan g c

end Equality
