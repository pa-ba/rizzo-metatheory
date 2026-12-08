import Examples.Equations.Atoms

/-!
Three definitions of the map that applies `f` at the even positions of a signal and `g` at
the odd ones, equal by uniqueness of fixed points on unfoldings of a common period.
-/

open Term Typ EqCalc RizzoNotation

variable {Γ : Ctx} {Δ : ChanCtx} {H : HeapTy} {A B : Typ}

/-- `mapAlt f g (x :: xs) = f x :: (mapAlt g f ▹ xs)`. -/
termdef Term.mapAlt (B : Typ) : Term :=
  fix r . λ f g (x :: xs) .
    f x ::{B} (delay (λ r' . r' g f) ⊛ r ⧁ xs)

lemma HasType.mapAlt :
    A.Closed → B.Closed →
    Γ ⊢[Δ, H] mapAlt B ⦂ (A ⟶ B) ⟶ (A ⟶ B) ⟶ A.sig ⟶ B.sig := by
  intro hA hB
  type_check [Term.mapAlt]

/-- `mapAlt2 f g (x :: xs) = f x :: ((λ (y :: ys) . g y :: (mapAlt2 f g ▹ ys)) ▹ xs)`. -/
termdef Term.mapAlt2 (B : Typ) : Term :=
  fix r . λ f g (x :: xs) .
    f x ::{B} (delay (λ r' (y :: ys) . g y ::{B} (r' f g ▹ ys)) ⊛ r ⧁ xs)

lemma HasType.mapAlt2 :
    A.Closed → B.Closed →
    Γ ⊢[Δ, H] mapAlt2 B ⦂ (A ⟶ B) ⟶ (A ⟶ B) ⟶ A.sig ⟶ B.sig := by
  intro hA hB
  type_check [Term.mapAlt2] using [HasType.fmapE]

/-- `mapAlt3 f g (x :: xs) = f x :: ((λ (y :: ys) . g y :: ((λ (z :: zs) . f z :: (mapAlt3 g f ▹ zs)) ▹ ys)) ▹ xs)`. -/
termdef Term.mapAlt3 (B : Typ) : Term :=
  fix r . λ f g (x :: xs) .
    f x ::{B} (delay (λ r' (y :: ys) . g y ::{B} ((λ (z :: zs) . f z ::{B} (r' g f ▹ zs)) ▹ ys)) ⊛ r ⧁ xs)

lemma HasType.mapAlt3 :
    A.Closed → B.Closed →
    Γ ⊢[Δ, H] mapAlt3 B ⦂ (A ⟶ B) ⟶ (A ⟶ B) ⟶ A.sig ⟶ B.sig := by
  intro hA hB
  type_check [Term.mapAlt3] using [HasType.fmapE]

eq_atom Term.mapAlt using HasType.mapAlt
eq_atom Term.mapAlt2 using HasType.mapAlt2
eq_atom Term.mapAlt3 using HasType.mapAlt3

namespace Equality

/-- `mapAlt f g = mapAlt2 f g`, by uniqueness of fixed points on the two-step unfolding of
`mapAlt`. -/
theorem mapAlt_mapAlt2 {A B : Typ} : A.Closed → B.Closed →
    [f : A ⟶ B, g : A ⟶ B] ⊢[Δ] mapAlt f g = mapAlt2 f g ⦂ A.sig ⟶ B.sig := by
  intro hA hB
  fix_unique ih
  eq_calc f g ⊢
      mapAlt f g
    = { unfold mapAlt }
      λ s . f (head s) :: (delay (mapAlt g f) ⧁ tail s)
    = { unfold mapAlt }
      λ s . f (head s) :: (delay (λ y . g (head y) :: (delay (mapAlt f g) ⧁ tail y)) ⧁ tail s)
    = { ih }
      λ s . f (head s) :: (delay (λ y . g (head y) :: (delay (mapAlt2 f g) ⧁ tail y)) ⧁ tail s)
    = { unfold mapAlt2 fmapE }
      mapAlt2 f g

/-- `mapAlt2 g f = λ y . g (head y) :: (mapAlt2 f g ▹ tail y)`, by uniqueness of fixed points. -/
theorem mapAlt2_swap {A B : Typ} : A.Closed → B.Closed →
    [f : A ⟶ B, g : A ⟶ B] ⊢[Δ]
      mapAlt2 g f = λ y . g (head y) :: (delay (mapAlt2 f g) ⧁ tail y) ⦂ A.sig ⟶ B.sig := by
  intro hA hB
  fix_unique ih
  eq_calc f g ⊢
      mapAlt2 g f
    = { unfold mapAlt2 fmapE }
      λ y . g (head y) :: (delay (λ z . f (head z) :: (delay (mapAlt2 g f) ⧁ tail z)) ⧁ tail y)
    = { ih }
      λ y . g (head y) :: (delay (λ z . f (head z) ::
        (delay (λ w . g (head w) :: (delay (mapAlt2 f g) ⧁ tail w)) ⧁ tail z)) ⧁ tail y)
    = { unfold mapAlt2 fmapE }
      λ y . g (head y) :: (delay (mapAlt2 f g) ⧁ tail y)

/-- `mapAlt f g = mapAlt2 f g` again, by uniqueness of fixed points with the hypothesis at the
swapped instance, and `mapAlt2_swap`. -/
theorem mapAlt_mapAlt2' {A B : Typ} : A.Closed → B.Closed →
    [f : A ⟶ B, g : A ⟶ B] ⊢[Δ] mapAlt f g = mapAlt2 f g ⦂ A.sig ⟶ B.sig := by
  intro hA hB
  fix_unique ih
  eq_calc f g ⊢
      mapAlt f g
    = { unfold mapAlt }
      λ s . f (head s) :: (delay (mapAlt g f) ⧁ tail s)
    = { ih }
      λ s . f (head s) :: (delay (mapAlt2 g f) ⧁ tail s)
    = { mapAlt2_swap }
      λ s . f (head s) :: (delay (λ y . g (head y) :: (delay (mapAlt2 f g) ⧁ tail y)) ⧁ tail s)
    = { unfold mapAlt2 fmapE }
      mapAlt2 f g

/-- `mapAlt f g = mapAlt3 f g`, by uniqueness of fixed points on the three-step unfolding of
`mapAlt`. -/
theorem mapAlt_mapAlt3 {A B : Typ} : A.Closed → B.Closed →
    [f : A ⟶ B, g : A ⟶ B] ⊢[Δ] mapAlt f g = mapAlt3 f g ⦂ A.sig ⟶ B.sig := by
  intro hA hB
  fix_unique ih
  eq_calc f g ⊢
      mapAlt f g
    = { unfold mapAlt }
      λ s . f (head s) :: (delay (mapAlt g f) ⧁ tail s)
    = { unfold mapAlt }
      λ s . f (head s) :: (delay (λ y . g (head y) :: (delay (mapAlt f g) ⧁ tail y)) ⧁ tail s)
    = { unfold mapAlt }
      λ s . f (head s) :: (delay (λ y . g (head y) ::
        (delay (λ z . f (head z) :: (delay (mapAlt g f) ⧁ tail z)) ⧁ tail y)) ⧁ tail s)
    = { ih }
      λ s . f (head s) :: (delay (λ y . g (head y) ::
        (delay (λ z . f (head z) :: (delay (mapAlt3 g f) ⧁ tail z)) ⧁ tail y)) ⧁ tail s)
    = { unfold mapAlt3 fmapE }
      mapAlt3 f g

/-- `mapAlt2 f g = mapAlt3 f g`, by uniqueness of fixed points on six steps. -/
theorem mapAlt2_mapAlt3 {A B : Typ} : A.Closed → B.Closed →
    [f : A ⟶ B, g : A ⟶ B] ⊢[Δ] mapAlt2 f g = mapAlt3 f g ⦂ A.sig ⟶ B.sig := by
  intro hA hB
  fix_unique ih
  eq_calc f g ⊢
      mapAlt2 f g
    = { unfold mapAlt2 fmapE }
      λ s . f (head s) :: (delay (λ y . g (head y) :: (delay (mapAlt2 f g) ⧁ tail y)) ⧁ tail s)
    = { unfold mapAlt2 fmapE }
      λ s . f (head s) :: (delay (λ y . g (head y) ::
        (delay (λ z . f (head z) :: (delay (λ w . g (head w) ::
          (delay (mapAlt2 f g) ⧁ tail w)) ⧁ tail z)) ⧁ tail y)) ⧁ tail s)
    = { unfold mapAlt2 fmapE }
      λ s . f (head s) :: (delay (λ y . g (head y) ::
        (delay (λ z . f (head z) :: (delay (λ w . g (head w) ::
          (delay (λ u . f (head u) :: (delay (λ v . g (head v) ::
            (delay (mapAlt2 f g) ⧁ tail v)) ⧁ tail u)) ⧁ tail w)) ⧁ tail z)) ⧁ tail y)) ⧁ tail s)
    = { ih }
      λ s . f (head s) :: (delay (λ y . g (head y) ::
        (delay (λ z . f (head z) :: (delay (λ w . g (head w) ::
          (delay (λ u . f (head u) :: (delay (λ v . g (head v) ::
            (delay (mapAlt3 f g) ⧁ tail v)) ⧁ tail u)) ⧁ tail w)) ⧁ tail z)) ⧁ tail y)) ⧁ tail s)
    = { unfold mapAlt3 fmapE }
      λ s . f (head s) :: (delay (λ y . g (head y) ::
        (delay (λ z . f (head z) :: (delay (mapAlt3 g f) ⧁ tail z)) ⧁ tail y)) ⧁ tail s)
    = { unfold mapAlt3 fmapE }
      mapAlt3 f g

/-- `mapAlt2 f g = mapAlt3 f g` again, through `mapAlt f g`, without induction. -/
theorem mapAlt2_mapAlt3' {A B : Typ} : A.Closed → B.Closed →
    [f : A ⟶ B, g : A ⟶ B] ⊢[Δ] mapAlt2 f g = mapAlt3 f g ⦂ A.sig ⟶ B.sig := by
  intro hA hB
  eq_calc f g ⊢
      mapAlt2 f g
    = { mapAlt_mapAlt2 }
      mapAlt f g
    = { mapAlt_mapAlt3 }
      mapAlt3 f g

/-- `map f = mapAlt2 f f`, by uniqueness of fixed points on the two-step unfolding of `map`. -/
theorem map_mapAlt2 {A B : Typ} : A.Closed → B.Closed →
    [f : A ⟶ B] ⊢[Δ] map f = mapAlt2 f f ⦂ A.sig ⟶ B.sig := by
  intro hA hB
  fix_unique ih
  eq_calc f ⊢
      map f
    = { unfold map }
      λ s . f (head s) :: (delay (map f) ⧁ tail s)
    = { unfold map }
      λ s . f (head s) :: (delay (λ y . f (head y) :: (delay (map f) ⧁ tail y)) ⧁ tail s)
    = { ih }
      λ s . f (head s) :: (delay (λ y . f (head y) :: (delay (mapAlt2 f f) ⧁ tail y)) ⧁ tail s)
    = { unfold mapAlt2 fmapE }
      mapAlt2 f f

end Equality
