import Examples.Equations.Map

/-!
Laws for `sample`, `sampleWith` and `renew`. `sample` and `sampleWith` are maps whose
function reads `head xs` at every update of the sampling signal, so most of their laws
need no induction of their own.
-/

open Term Typ EqCalc

variable {Δ : ChanCtx}

namespace Equality

open RizzoNotation

/-- `sample xs ys = sampleWith (λ x y . (x, y)) xs ys`. -/
theorem sample_as_sampleWith {A B : Typ} : A.Closed → B.Closed →
    [xs : A.sig, ys : B.sig] ⊢[Δ] sample xs ys = sampleWith (λ x y . (x, y)) xs ys ⦂ (A ⨂ B).sig := by
  intro hA hB
  eq_calc xs ys ⊢
      sample xs ys
    = { unfold sample sampleWith }
      sampleWith (λ x y . (x, y)) xs ys

/-- `map f (sample xs ys) = sampleWith (λ x y . f (x, y)) xs ys`. -/
theorem map_sample {A B C : Typ} : A.Closed → B.Closed → C.Closed →
    [f : (A ⨂ B) ⟶ C, xs : A.sig, ys : B.sig] ⊢[Δ]
      map f (sample xs ys) = sampleWith (λ x y . f (x, y)) xs ys ⦂ C.sig := by
  intro hA hB hC
  eq_calc f xs ys ⊢
      map f (sample xs ys)
    = { unfold sample }
      map f (map (λ y . (head xs, y)) ys)
    = { map_map_var }
      map (f ∘ (λ y . (head xs, y))) ys
    = { unfold sampleWith }
      sampleWith (λ x y . f (x, y)) xs ys

/-- `sample xs xs = map (λ x . (x, x)) xs`, by uniqueness of fixed points; `tail_self_atOp`
lets the continuation use `xs` itself, so the hypothesis applies. -/
theorem sample_self {A : Typ} : A.Closed →
    [xs : A.sig] ⊢[Δ] sample xs xs = map (λ x . (x, x)) xs ⦂ (A ⨂ A).sig := by
  intro hA
  fix_unique ih
  eq_calc xs ⊢
      sample xs xs
    = { unfold sample map, tail_self_atOp }
      (head xs, head xs) :: (delay (map (λ x . (head xs, x))) ⧁ (xs @ tail xs))
    = { unfold atOp fmapE }
      (head xs, head xs) :: (map (λ x . (head xs, x)) ▹ ((λ _ . xs) ▹ tail xs))
    = { fmapE_comp }
      (head xs, head xs) :: (comp (map (λ x . (head xs, x))) (λ _ . xs) ▹ tail xs)
    = { unfold comp fmapE sample }
      (head xs, head xs) :: (delay (λ _ . sample xs xs) ⧁ tail xs)
    = { ih }
      (head xs, head xs) :: (delay (λ _ . map (λ x . (x, x)) xs) ⧁ tail xs)
    = { unfold fmapE comp }
      (head xs, head xs) :: (comp (map (λ x . (x, x))) (λ _ . xs) ▹ tail xs)
    = { fmapE_comp }
      (head xs, head xs) :: (map (λ x . (x, x)) ▹ ((λ _ . xs) ▹ tail xs))
    = { unfold atOp }
      (head xs, head xs) :: (map (λ x . (x, x)) ▹ (xs @ tail xs))
    = { tail_self_atOp, unfold fmapE map }
      map (λ x . (x, x)) xs

/-- `sampleWith f xs (sampleWith g xs ys) = sampleWith (λ x y . f x (g x y)) xs ys`: both read
`head xs` at the same updates of `ys`. -/
theorem sampleWith_twice {A B C D : Typ} : A.Closed → B.Closed → C.Closed → D.Closed →
    [f : A ⟶ C ⟶ D, g : A ⟶ B ⟶ C, xs : A.sig, ys : B.sig] ⊢[Δ]
      sampleWith f xs (sampleWith g xs ys) = sampleWith (λ x y . f x (g x y)) xs ys ⦂ D.sig := by
  intro hA hB hC hD
  eq_calc f g xs ys ⊢
      sampleWith f xs (sampleWith g xs ys)
    = { unfold sampleWith }
      map (λ y . f (head xs) y) (map (λ y . g (head xs) y) ys)
    = { map_map_var }
      map ((λ y . f (head xs) y) ∘ (λ y . g (head xs) y)) ys
    = { beta }
      map (λ y . f (head xs) (g (head xs) y)) ys
    = { beta }
      map (λ y . (λ x y . f x (g x y)) (head xs) y) ys
    = { unfold sampleWith }
      sampleWith (λ x y . f x (g x y)) xs ys

/-- `sample xs (sample xs ys) = map (λ p . (pr1 p, p)) (sample xs ys)`: the outer sample reads the
head the inner one has just read. -/
theorem sample_twice {A B : Typ} : A.Closed → B.Closed →
    [xs : A.sig, ys : B.sig] ⊢[Δ]
      sample xs (sample xs ys) = map (λ p . (pr1 p, p)) (sample xs ys) ⦂ (A ⨂ (A ⨂ B)).sig := by
  intro hA hB
  eq_calc xs ys ⊢
      sample xs (sample xs ys)
    = { unfold sample }
      map (λ y . (head xs, y)) (map (λ y . (head xs, y)) ys)
    = { map_map_var }
      map ((λ y . (head xs, y)) ∘ (λ y . (head xs, y))) ys
    = { beta }
      map (λ y . (head xs, (head xs, y))) ys
    = { beta }
      map ((λ p . (pr1 p, p)) ∘ (λ y . (head xs, y))) ys
    = { map_map_var }
      map (λ p . (pr1 p, p)) (map (λ y . (head xs, y)) ys)
    = { unfold sample }
      map (λ p . (pr1 p, p)) (sample xs ys)

/-- `map (λ p . pr2 p) (sample xs ys) = ys`. -/
theorem map_snd_sample {A B : Typ} : A.Closed → B.Closed →
    [xs : A.sig, ys : B.sig] ⊢[Δ] map (λ p . pr2 p) (sample xs ys) = ys ⦂ B.sig := by
  intro hA hB
  eq_calc xs ys ⊢
      map (λ p . pr2 p) (sample xs ys)
    = { unfold sample }
      map (λ p . pr2 p) (map (λ y . (head xs, y)) ys)
    = { map_map_var }
      map ((λ p . pr2 p) ∘ (λ y . (head xs, y))) ys
    = { beta, map_id_var }
      ys

/-- `sample xs (map f ys) = map (λ p . (pr1 p, f (pr2 p))) (sample xs ys)`. -/
theorem sample_map {A B C : Typ} : A.Closed → B.Closed → C.Closed →
    [f : B ⟶ C, xs : A.sig, ys : B.sig] ⊢[Δ]
      sample xs (map f ys) = map (λ p . (pr1 p, f (pr2 p))) (sample xs ys) ⦂ (A ⨂ C).sig := by
  intro hA hB hC
  eq_calc f xs ys ⊢
      sample xs (map f ys)
    = { unfold sample }
      map (λ y . (head xs, y)) (map f ys)
    = { map_map_var }
      map ((λ y . (head xs, y)) ∘ f) ys
    = { beta }
      map ((λ p . (pr1 p, f (pr2 p))) ∘ (λ y . (head xs, y))) ys
    = { map_map_var }
      map (λ p . (pr1 p, f (pr2 p))) (map (λ y . (head xs, y)) ys)
    = { unfold sample }
      map (λ p . (pr1 p, f (pr2 p))) (sample xs ys)

/-- `sample xs (const y) = const (head xs, y)`, by `map_const`. -/
theorem sample_constR {A B : Typ} : A.Closed → B.Closed →
    [xs : A.sig, y : B] ⊢[Δ] sample xs (const y) = const (head xs, y) ⦂ (A ⨂ B).sig := by
  intro hA hB
  eq_calc xs y ⊢
      sample xs (const y)
    = { unfold sample }
      map (λ z . (head xs, z)) (const y)
    = { map_const }
      const ((λ z . (head xs, z)) y)
    = { beta }
      const (head xs, y)

----------------------------------
-- Renewed signals              --
----------------------------------

/-- `sample (renew xs d) = sample xs`, as functions of the sampling signal:
the head read is floated out with the allocation (`arg_letIn`), then `renew_head`. -/
theorem sample_renew {A B C : Typ} : A.Closed → B.Closed → C.Closed →
    [xs : A.sig, d : Ⓔ B] ⊢[Δ] sample (renew xs d) = sample xs ⦂ C.sig ⟶ (A ⨂ C).sig := by
  intro hA hB hC
  eq_calc xs d ⊢
      sample (renew xs d)
    = { unfold sample, arg_letIn }
      (λ h . map (λ z . (h unit, z))) ((λ w . λ u . head w) (renew xs d))
    = { renew_head }
      (λ h . map (λ z . (h unit, z))) (λ _ . head xs)
    = { unfold sample }
      sample xs

/-- `renew xs never = xs`, by uniqueness of fixed points: both sides solve
`h xs = head xs :: ((λ _ . h xs) ▹ tail xs)`. -/
theorem renew_never {A : Typ} : A.Closed →
    [xs : A.sig] ⊢[Δ] renew xs never = xs ⦂ A.sig := by
  intro hA
  fix_unique ih
  eq_calc xs ⊢
      renew xs never
    = { unfold renew }
      head xs :: (delay (λ _ . renew xs never) ⧁ select (tail xs) never)
    = { unfold fmapE, select_neverR_fmapE }
      head xs :: ((λ _ . renew xs never) ▹ ((λ x . left x) ▹ tail xs))
    = { fmapE_comp }
      head xs :: (comp (λ _ . renew xs never) (λ x . left x) ▹ tail xs)
    = { unfold comp fmapE }
      head xs :: (delay (λ _ . renew xs never) ⧁ tail xs)
    = { ih }
      head xs :: (delay (λ _ . xs) ⧁ tail xs)
    = { unfold fmapE atOp }
      head xs :: (xs @ tail xs)
    = { tail_self_atOp }
      head xs :: tail xs
    = { sig_eta }
      xs

----------------------------------
-- Zipped signals               --
----------------------------------

/-- `sample (zip xs ys) = map (λ z . ((head xs, head ys), z))`, as functions of the sampling
signal, by `zip_head`. -/
theorem sample_zip {A B C : Typ} : A.Closed → B.Closed → C.Closed →
    [xs : A.sig, ys : B.sig] ⊢[Δ]
      sample (zip xs ys) = map (λ z . ((head xs, head ys), z)) ⦂ C.sig ⟶ ((A ⨂ B) ⨂ C).sig := by
  intro hA hB hC
  eq_calc xs ys ⊢
      sample (zip xs ys)
    = { unfold sample, arg_letIn }
      (λ h . map (λ z . (h unit, z))) ((λ w . λ _ . head w) (zip xs ys))
    = { zip_head }
      (λ h . map (λ z . (h unit, z))) (λ _ . (head xs, head ys))
    = { beta }
      map (λ z . ((head xs, head ys), z))

/-- `sample xs (sample ys zs) = map r (sample (zip xs ys) zs)` with `r ((x, y), z) = (x, (y, z))`:
both sides read `head xs` and `head ys` at every update of `zs`, the right through the kept
`zip` (`sample_zip`). -/
theorem sample_assoc {A B C : Typ} : A.Closed → B.Closed → C.Closed →
    [xs : A.sig, ys : B.sig, zs : C.sig] ⊢[Δ]
      sample xs (sample ys zs)
        = map (λ p . (pr1 (pr1 p), (pr2 (pr1 p), pr2 p))) (sample (zip xs ys) zs)
        ⦂ (A ⨂ (B ⨂ C)).sig := by
  intro hA hB hC
  eq_calc xs ys zs ⊢
      sample xs (sample ys zs)
    = { unfold sample }
      map (λ y . (head xs, y)) (map (λ z . (head ys, z)) zs)
    = { map_map_var }
      map ((λ y . (head xs, y)) ∘ (λ z . (head ys, z))) zs
    = { beta }
      map (λ z . (head xs, (head ys, z))) zs
    = { beta }
      map ((λ p . (pr1 (pr1 p), (pr2 (pr1 p), pr2 p))) ∘ (λ z . ((head xs, head ys), z))) zs
    = { map_map_var }
      map (λ p . (pr1 (pr1 p), (pr2 (pr1 p), pr2 p))) (map (λ z . ((head xs, head ys), z)) zs)
    = { sample_zip }
      map (λ p . (pr1 (pr1 p), (pr2 (pr1 p), pr2 p))) (sample (zip xs ys) zs)

-----------------------------------
-- Signals that are never updated --
-----------------------------------

/-- `sample (const x) ys = map (λ y . (x, y)) ys`. -/
theorem sample_constL {A B : Typ} : A.Closed → B.Closed →
    [x : A, ys : B.sig] ⊢[Δ] sample (const x) ys = map (λ y . (x, y)) ys ⦂ (A ⨂ B).sig := by
  intro hA hB
  eq_calc x ys ⊢
      sample (const x) ys
    = { unfold const sample }
      map (λ y . (x, y)) ys

end Equality
