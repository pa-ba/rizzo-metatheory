import Examples.Equations.Map
import Examples.Equations.Definitions

/-!
Laws for `filter`, `filterMap` and `filterSig`, and the lemmas about `mkSig`
and `watch` they are derived from.

`watch_fmap`, `map_filter` and `filter_map` need `f` to a value type; for an
`f` that allocates a channel they fail. For every `f` they hold where one
signal holds the `Ⓔ`-value: as owned equalities (`≗`) or under `::`.
-/

open Term Typ EqCalc

variable {Δ : ChanCtx}

namespace Equality

open RizzoNotation

-----------------------------------
-- Signals of `Ⓔ`-values         --
-----------------------------------

/-- `map f ▹ mkSig e = mkSig (f ▹ e)`, by uniqueness of fixed points. -/
theorem map_mkSig {A B : Typ} : A.Closed → B.Closed →
    [f : A ⟶ B, e : Ⓔ A] ⊢[Δ] map f ▹ mkSig e = mkSig (f ▹ e) ⦂ Ⓔ B.sig := by
  intro hA hB
  fix_unique ih
  eq_calc f e ⊢
      map f ▹ mkSig e
    = { unfold mkSig fmapE }
      map f ▹ ((λ a . a :: mkSig e) ▹ e)
    = { fmapE_comp }
      comp (map f) (λ a . a :: mkSig e) ▹ e
    = { unfold comp fmapE map, tail_sig }
      delay (λ a . f a :: (delay (map f) ⧁ mkSig e)) ⧁ e
    = { unfold fmapE }
      delay (λ a . f a :: (map f ▹ mkSig e)) ⧁ e
    = { ih }
      delay (λ a . f a :: mkSig (f ▹ e)) ⧁ e
    = { unfold fmapE comp }
      comp (λ b . b :: mkSig (f ▹ e)) f ▹ e
    = { fmapE_comp }
      (λ b . b :: mkSig (f ▹ e)) ▹ (f ▹ e)
    = { unfold fmapE mkSig }
      mkSig (f ▹ e)

/-- `map h xs = h (head xs) :: mkSig ((λ y . h (head y)) ▹ tail xs)`, by uniqueness of fixed points. -/
theorem map_as_mkSig {A B : Typ} : A.Closed → B.Closed →
    [h : A ⟶ B, xs : A.sig] ⊢[Δ]
      map h xs = h (head xs) :: mkSig ((λ y . h (head y)) ▹ tail xs) ⦂ B.sig := by
  intro hA hB
  fix_unique ih
  eq_calc h xs ⊢
      map h xs
    = { unfold map, tail_self_atOp }
      h (head xs) :: (delay (map h) ⧁ (xs @ tail xs))
    = { unfold atOp fmapE }
      h (head xs) :: (map h ▹ ((λ _ . xs) ▹ tail xs))
    = { fmapE_comp }
      h (head xs) :: (comp (map h) (λ _ . xs) ▹ tail xs)
    = { unfold comp fmapE }
      h (head xs) :: (delay (λ _ . map h xs) ⧁ tail xs)
    = { ih }
      h (head xs) :: (delay (λ _ . h (head xs) :: mkSig ((λ y . h (head y)) ▹ tail xs))
        ⧁ tail xs)
    = { unfold fmapE comp }
      h (head xs) :: (comp (λ w . h (head w) :: mkSig ((λ y . h (head y)) ▹ tail xs))
        (λ _ . xs) ▹ tail xs)
    = { fmapE_comp }
      h (head xs) :: ((λ w . h (head w) :: mkSig ((λ y . h (head y)) ▹ tail xs))
        ▹ ((λ _ . xs) ▹ tail xs))
    = { unfold atOp }
      h (head xs) :: ((λ w . h (head w) :: mkSig ((λ y . h (head y)) ▹ tail xs))
        ▹ (xs @ tail xs))
    = { tail_self_atOp, unfold comp }
      h (head xs) :: (comp (λ a . a :: mkSig ((λ y . h (head y)) ▹ tail xs))
        (λ y . h (head y)) ▹ tail xs)
    = { fmapE_comp }
      h (head xs) :: ((λ a . a :: mkSig ((λ y . h (head y)) ▹ tail xs))
        ▹ ((λ y . h (head y)) ▹ tail xs))
    = { unfold fmapE mkSig }
      h (head xs) :: mkSig ((λ y . h (head y)) ▹ tail xs)

/-- `(λ s . head s) ▹ mkSig e = e`, without induction. -/
theorem head_mkSig {A : Typ} : A.Closed → [e : Ⓔ A] ⊢[Δ] (λ s . head s) ▹ mkSig e = e ⦂ Ⓔ A := by
  intro hA
  eq_calc e ⊢
      (λ s . head s) ▹ mkSig e
    = { unfold mkSig fmapE }
      (λ s . head s) ▹ ((λ a . a :: mkSig e) ▹ e)
    = { fmapE_comp }
      comp (λ s . head s) (λ a . a :: mkSig e) ▹ e
    = { unfold comp }
      (λ a . head ((λ b . b :: mkSig e) a)) ▹ e
    = { beta, fmapE_id }
      e

/-- `xs = head xs :: mkSig ((λ s . head s) ▹ tail xs)`: a signal is its head and the heads
of its updates. -/
theorem sig_as_mkSig {A : Typ} : A.Closed →
    [xs : A.sig] ⊢[Δ] xs = head xs :: mkSig ((λ s . head s) ▹ tail xs) ⦂ A.sig := by
  intro hA
  eq_calc xs ⊢
      xs
    = { map_id_var }
      map (λ x . x) xs
    = { map_as_mkSig }
      (λ x . x) (head xs) :: mkSig ((λ y . (λ x . x) (head y)) ▹ tail xs)
    = { beta }
      head xs :: mkSig ((λ s . head s) ▹ tail xs)

/-- `mkSig ((λ s . head s) ▹ tail xs) ≗ tail xs`: the signal of an update's heads, stored,
is the update. -/
theorem mkSig_head_tail {A : Typ} : A.Closed →
    [xs : A.sig] ⊢[Δ] mkSig ((λ s . head s) ▹ tail xs) ≗ tail xs ⦂ Ⓔ A.sig := by
  intro hA
  have h : [xs : A.sig] ⊢[Δ] head xs :: mkSig ((λ s . head s) ▹ tail xs) = head xs :: tail xs ⦂ A.sig := by
    eq_calc xs ⊢
        head xs :: mkSig ((λ s . head s) ▹ tail xs)
      = { sig_as_mkSig }
        xs
      = { sig_eta }
        head xs :: tail xs
  exact EqJ.own_of_sig hA (by eq_tc) (by eq_tc) (by eq_tc) h

/-- `mkSig never = never`. -/
theorem mkSig_never {A : Typ} : A.Closed → ⊢[Δ] [rz| mkSig {A} never] = never ⦂ Ⓔ A.sig := by
  intro hA
  eq_calc ⊢
      mkSig never
    = { unfold mkSig, appE_never }
      never

-----------------------------------
-- `watch` of a mapped signal    --
-----------------------------------

/-- `mkSig (f ▹ watch xs) ≗ mkSig (watch (map (fmap f) xs))`: the rule `watch_map_mkSig`. -/
theorem watch_fmap_mkSig_st {A B : Typ} : A.Closed → B.Closed →
    [f : A ⟶ B, xs : (MaybeT A).sig] ⊢[Δ]
      mkSig (f ▹ watch xs) ≗
        mkSig (watch (map (fmapMaybe f) xs)) ⦂
      Ⓔ B.sig :=
  fun hA hB => .watch_map_mkSig hA hB (.var rfl) (.var rfl)

/-- `f ▹ watch xs = watch (map (fmap f) xs)`, for `f` to a value type: the rule
`watch_map_value`. -/
theorem watch_fmap {A B : Typ} : A.Closed → B.Closed → B.IsValueType →
    [f : A ⟶ B, xs : (MaybeT A).sig] ⊢[Δ]
      f ▹ watch xs = watch (map (fmapMaybe f) xs) ⦂
      Ⓔ B :=
  fun hA hB hD => .watch_map_value hA hB hD (.var rfl) (.var rfl)

/-- `f ▹ watch xs ≗ watch (map (fmap f) xs)`, for every `f`: an `Ⓔ`-value is the
heads of `mkSig` of it (`head_mkSig`). -/
theorem watch_fmap_st {A B : Typ} : A.Closed → B.Closed →
    [f : A ⟶ B, xs : (MaybeT A).sig] ⊢[Δ]
      f ▹ watch xs ≗ watch (map (fmapMaybe f) xs) ⦂
      Ⓔ B := by
  intro hA hB
  eq_calc f xs ⊢
      f ▹ watch xs
    = { head_mkSig }
      (λ s . head s) ▹ mkSig (f ▹ watch xs)
    = { unfold fmapE }
      delay (λ s . head s) ⧁ mkSig (f ▹ watch xs)
    ≗ { watch_fmap_mkSig_st }
      delay (λ s . head s) ⧁
        mkSig (watch (map (fmapMaybe f) xs))
    = { unfold fmapE }
      (λ s . head s) ▹ mkSig (watch (map (fmapMaybe f) xs))
    = { head_mkSig }
      watch (map (fmapMaybe f) xs)

/-- `watch (nothing :: mkSig (watch xs)) = watch (map join xs)`: the rule `watch_join`. -/
theorem watch_watch {B : Typ} : B.Closed →
    [xs : (MaybeT (MaybeT B)).sig] ⊢[Δ]
      watch (nothing :: mkSig (watch xs)) =
        watch (map (λ m . case m of just n . n | nothing . nothing) xs) ⦂ Ⓔ B :=
  fun hB => .watch_join hB (.var rfl)

-----------------------------------
-- The laws                      --
-----------------------------------

/-- `filter p = filterMap (λ x . if p x then just x else nothing)`. -/
theorem filter_as_filterMap {A : Typ} : A.Closed →
    [p : A ⟶ BoolT] ⊢[Δ] filter p = filterMap (λ x . if p x then just x else nothing) ⦂
      Ⓔ A.sig ⟶ Ⓔ A.sig := by
  intro hA
  eq_calc p ⊢
      filter p
    = { unfold filter mapMaybe filterMap }
      filterMap (λ x . if p x then just x else nothing)

/-- `(map f ▹) ∘ filter p = filterMap (λ x . if p x then just (f x) else nothing)`,
for `f` to a value type: `map f ▹ filter p s` applies `f` in every signal
holding the `Ⓔ`-value, `filterMap` only once. -/
theorem map_filter {A B : Typ} : A.Closed → B.Closed → B.IsValueType →
    [f : A ⟶ B, p : A ⟶ BoolT] ⊢[Δ]
      (λ s . map f ▹ filter p s) = filterMap (λ x . if p x then just (f x) else nothing) ⦂
      Ⓔ A.sig ⟶ Ⓔ B.sig := by
  intro hA hB hD
  eq_calc f p ⊢ with g := λ x . if p x then just x else nothing,
      F := λ m . case m of in1 a . just (f a) | in2 z . in2 z
      λ s . map f ▹ filter p s
    = { unfold filter mapMaybe }
      λ s . map f ▹ mkSig (watch (nothing :: (map g ▹ s)))
    = { map_mkSig }
      λ s . mkSig (f ▹ watch (nothing :: (map g ▹ s)))
    = { watch_fmap }
      λ s . mkSig (watch (map (fmapMaybe f) (nothing :: (map g ▹ s))))
    = { unfold fmapMaybe }
      λ s . mkSig (watch (map F (nothing :: (map g ▹ s))))
    = { unfold map, tail_sig }
      λ s . mkSig (watch (nothing :: (delay (map F) ⧁ (map g ▹ s))))
    = { unfold fmapE }
      λ s . mkSig (watch (nothing :: (map F ▹ (map g ▹ s))))
    = { map_map_fmapE }
      λ s . mkSig (watch (nothing :: (map (F ∘ g) ▹ s)))
    = { beta }
      λ s . mkSig (watch (nothing :: (map (λ x . (λ c .
        case (if c then just x else nothing) of in1 a . just (f a) | in2 z . in2 z) (p x)) ▹ s)))
    = { sum_eta }
      λ s . mkSig (watch (nothing :: (map (λ x . (λ c .
        if c then just (f x) else nothing) (p x)) ▹ s)))
    = { unfold filterMap }
      filterMap (λ x . if p x then just (f x) else nothing)

/-- `filter p ∘ (map f ▹) = (map f ▹) ∘ filter (λ x . p (f x))`, for `f` to a
value type (so `f x` has dup `ω` and may be evaluated twice). -/
theorem filter_map {A B : Typ} : A.Closed → B.Closed → B.IsValueType →
    [f : A ⟶ B, p : B ⟶ BoolT] ⊢[Δ]
      (λ s . filter p (map f ▹ s)) = (λ s . map f ▹ filter (λ x . p (f x)) s) ⦂
      Ⓔ A.sig ⟶ Ⓔ B.sig := by
  intro hA hB hD
  eq_calc f p ⊢ with g := λ x . if p x then just x else nothing
      λ s . filter p (map f ▹ s)
    = { unfold filter mapMaybe, map_map_fmapE }
      λ s . mkSig (watch (nothing :: (map (g ∘ f) ▹ s)))
    = { beta, unfold filterMap }
      filterMap (λ x . if (λ y . p (f y)) x then just (f x) else nothing)
    = { map_filter }
      λ s . map f ▹ filter (λ x . p (f x)) s

/-- `filterMap f ∘ filterMap g = filterMap (λ x . g x >>= f)`. -/
theorem filterMap_filterMap {A B C : Typ} : A.Closed → B.Closed → C.Closed →
    [f : B ⟶ MaybeT C, g : A ⟶ MaybeT B] ⊢[Δ]
      (λ s . filterMap f (filterMap g s)) =
        filterMap (λ x . g x >>= f) ⦂ Ⓔ A.sig ⟶ Ⓔ C.sig := by
  intro hA hB hC
  eq_calc f g ⊢ with F := λ m . case m of in1 a . just (f a) | in2 z . in2 z,
      J := λ m . case m of just n . n | nothing . nothing
      λ s . filterMap f (filterMap g s)
    = { unfold filterMap }
      λ s . mkSig (watch (nothing :: (map f ▹ mkSig (watch (nothing :: (map g ▹ s))))))
    = { map_mkSig }
      λ s . mkSig (watch (nothing :: mkSig (f ▹ watch (nothing :: (map g ▹ s)))))
    = { watch_fmap_mkSig_st }
      λ s . mkSig (watch (nothing :: mkSig (watch (map (fmapMaybe f) (nothing :: (map g ▹ s))))))
    = { unfold fmapMaybe }
      λ s . mkSig (watch (nothing :: mkSig (watch (map F (nothing :: (map g ▹ s))))))
    = { unfold map, tail_sig }
      λ s . mkSig (watch (nothing :: mkSig (watch (nothing :: (delay (map F) ⧁ (map g ▹ s))))))
    = { unfold fmapE }
      λ s . mkSig (watch (nothing :: mkSig (watch (nothing ::
        (map F ▹ (map g ▹ s))))))
    = { map_map_fmapE }
      λ s . mkSig (watch (nothing :: mkSig (watch (nothing :: (map (F ∘ g) ▹ s)))))
    = { watch_watch }
      λ s . mkSig (watch (map J (nothing :: (map (F ∘ g) ▹ s))))
    = { unfold map, tail_sig }
      λ s . mkSig (watch (nothing :: (delay (map J) ⧁ (map (F ∘ g) ▹ s))))
    = { unfold fmapE }
      λ s . mkSig (watch (nothing :: (map J ▹ (map (F ∘ g) ▹ s))))
    = { map_map_fmapE }
      λ s . mkSig (watch (nothing :: (map (J ∘ (F ∘ g)) ▹ s)))
    = { unfold filterMap }
      filterMap (λ x . (λ c . case (case c of in1 a . just (f a) | in2 z . in2 z) of
        just n . n | nothing . nothing) (g x))
    = { sum_eta }
      filterMap (λ x . (λ c . c >>= f) (g x))
    = { beta }
      filterMap (λ x . g x >>= f)

/-- `filter p ∘ filter q = filter (λ x . p x && q x)`; the two tests are swapped by `sum_eta`. -/
theorem filter_filter {A : Typ} : A.Closed →
    [p : A ⟶ BoolT, q : A ⟶ BoolT] ⊢[Δ]
      (λ s . filter p (filter q s)) = filter (λ x . p x && q x) ⦂
      Ⓔ A.sig ⟶ Ⓔ A.sig := by
  intro hA
  eq_calc p q ⊢ with gp := λ x . if p x then just x else nothing,
      gq := λ x . if q x then just x else nothing
      λ s . filter p (filter q s)
    = { filter_as_filterMap }
      λ s . filterMap gp (filterMap gq s)
    = { filterMap_filterMap }
      filterMap (λ x . case gq x of just y . gp y | nothing . nothing)
    = { beta }
      filterMap (λ x . (λ c . case (if c then just x else nothing) of
        just y . (if p y then just y else nothing) | nothing . nothing) (q x))
    = { sum_eta }
      filterMap (λ x . (λ b . (λ a . if b then (if a then just x else nothing) else nothing)
        (p x)) (q x))
    = { sum_eta }
      filterMap (λ x . (λ b . (λ a . if a then (if b then just x else nothing)
        else (λ z . if z then nothing else nothing) b) (p x)) (q x))
    = { sum_eta }
      filterMap (λ x . (λ b . (λ a . if a then (if b then just x else nothing)
        else (λ _ . nothing) b) (p x)) (q x))
    = { beta }
      filterMap (λ x . (λ c . if c then (if q x then just x else nothing) else nothing) (p x))
    = { sum_eta }
      filterMap (λ x . (λ c . if c && q x then just x else nothing) (p x))
    = { unfold filter mapMaybe filterMap }
      filter (λ x . p x && q x)

/-- `filter p never = never`. -/
theorem filter_never {A : Typ} : A.Closed →
    [p : A ⟶ BoolT] ⊢[Δ] filter p never = never ⦂ Ⓔ A.sig := by
  intro hA
  eq_calc p ⊢
      filter p never
    = { unfold filter mapMaybe fmapE, appE_never }
      mkSig (watch (nothing :: never))
    = { watch_never }
      mkSig never
    = { mkSig_never }
      never

-----------------------------------
-- The laws as owned equalities  --
-----------------------------------

/-- `map f ▹ filter p d ≗ filterMap (λ x . if p x then just (f x) else nothing) d`,
for every `f`. -/
theorem map_filter_st {A B : Typ} : A.Closed → B.Closed →
    [f : A ⟶ B, p : A ⟶ BoolT, d : Ⓔ A.sig] ⊢[Δ]
      map f ▹ filter p d ≗ filterMap (λ x . if p x then just (f x) else nothing) d ⦂
      Ⓔ B.sig := by
  intro hA hB
  eq_calc f p d ⊢ with g := λ x . if p x then just x else nothing,
      F := λ m . case m of in1 a . just (f a) | in2 z . in2 z
      map f ▹ filter p d
    = { unfold filter mapMaybe }
      map f ▹ mkSig (watch (nothing :: (map g ▹ d)))
    = { map_mkSig }
      mkSig (f ▹ watch (nothing :: (map g ▹ d)))
    ≗ { watch_fmap_mkSig_st }
      mkSig (watch (map (fmapMaybe f) (nothing :: (map g ▹ d))))
    = { unfold fmapMaybe }
      mkSig (watch (map F (nothing :: (map g ▹ d))))
    = { unfold map, tail_sig }
      mkSig (watch (nothing :: (delay (map F) ⧁ (map g ▹ d))))
    = { unfold fmapE }
      mkSig (watch (nothing :: (map F ▹ (map g ▹ d))))
    = { map_map_fmapE }
      mkSig (watch (nothing :: (map (F ∘ g) ▹ d)))
    = { beta }
      mkSig (watch (nothing :: (map (λ x . (λ c .
        case (if c then just x else nothing) of in1 a . just (f a) | in2 z . in2 z) (p x)) ▹ d)))
    = { sum_eta }
      mkSig (watch (nothing :: (map (λ x . (λ c .
        if c then just (f x) else nothing) (p x)) ▹ d)))
    = { unfold filterMap }
      filterMap (λ x . if p x then just (f x) else nothing) d

/-- `filter p (map f ▹ d) ≗ map f ▹ filter (λ x . p (f x)) d`, for every `f`;
evaluating `f x` twice is admitted by `beta_obs` since the test is data. -/
theorem filter_map_st {A B : Typ} : A.Closed → B.Closed →
    [f : A ⟶ B, p : B ⟶ BoolT, d : Ⓔ A.sig] ⊢[Δ]
      filter p (map f ▹ d) ≗ map f ▹ filter (λ x . p (f x)) d ⦂ Ⓔ B.sig := by
  intro hA hB
  eq_calc f p d ⊢
      filter p (map f ▹ d)
    = { unfold filter mapMaybe, map_map_fmapE }
      mkSig (watch (nothing ::
        (map (λ x . (λ y . (λ c . if c then just y else nothing) (p y)) (f x)) ▹ d)))
    = { beta_obs }
      mkSig (watch (nothing ::
        (map (λ x . (λ c . if c then just (f x) else nothing) (p (f x))) ▹ d)))
    = { unfold filterMap }
      filterMap (λ x . if (λ y . p (f y)) x then just (f x) else nothing) d
    ≗ { map_filter_st }
      map f ▹ filter (λ x . p (f x)) d

/-- `map_filter_st` between functions: `λ d . map f ▹ filter p d ≗ filterMap (λ x . …)`. -/
theorem map_filter_own {A B : Typ} : A.Closed → B.Closed →
    [f : A ⟶ B, p : A ⟶ BoolT] ⊢[Δ]
      (λ d . map f ▹ filter p d) ≗ filterMap (λ x . if p x then just (f x) else nothing) ⦂
      Ⓔ A.sig ⟶ Ⓔ B.sig := by
  intro hA hB
  eq_calc f p ⊢
      λ d . map f ▹ filter p d
    ≗ { map_filter_st }
      λ d . filterMap (λ x . if p x then just (f x) else nothing) d
    = { unfold filterMap, beta }
      filterMap (λ x . if p x then just (f x) else nothing)

/-- `filter_map_st` between functions. -/
theorem filter_map_own {A B : Typ} : A.Closed → B.Closed →
    [f : A ⟶ B, p : B ⟶ BoolT] ⊢[Δ]
      (λ d . filter p (map f ▹ d)) ≗ (λ d . map f ▹ filter (λ x . p (f x)) d) ⦂
      Ⓔ A.sig ⟶ Ⓔ B.sig := by
  intro hA hB
  eq_calc f p ⊢
      λ d . filter p (map f ▹ d)
    ≗ { filter_map_st }
      λ d . map f ▹ filter (λ x . p (f x)) d

/-- `watch_fmap_st` between functions. -/
theorem watch_fmap_own {A B : Typ} : A.Closed → B.Closed →
    [f : A ⟶ B] ⊢[Δ]
      (λ xs . f ▹ watch xs) ≗
        (λ xs . watch (map (fmapMaybe f) xs)) ⦂
      (MaybeT A).sig ⟶ Ⓔ B := by
  intro hA hB
  eq_calc f ⊢
      λ xs . f ▹ watch xs
    ≗ { watch_fmap_st }
      λ xs . watch (map (fmapMaybe f) xs)

/-- `map f (q :: filter p d) = f q :: filterMap (λ x . if p x then just (f x) else nothing) d`,
for every `f`. -/
theorem map_filter_cons {A B : Typ} : A.Closed → B.Closed →
    [f : A ⟶ B, p : A ⟶ BoolT, d : Ⓔ A.sig, q : A] ⊢[Δ]
      map f (q :: filter p d) = f q :: filterMap (λ x . if p x then just (f x) else nothing) d ⦂
      B.sig := by
  intro hA hB
  eq_calc f p d q ⊢
      map f (q :: filter p d)
    = { map_sig }
      f q :: (map f ▹ filter p d)
    = { map_filter_st }
      f q :: filterMap (λ x . if p x then just (f x) else nothing) d

-- `map_filter_st` under `▹` and `select`, in the stored tail of a signal.
example {A B C : Typ} (hA : A.Closed) (hB : B.Closed) (hC : C.Closed) :
    [f : A ⟶ B, p : A ⟶ BoolT, d : Ⓔ A.sig, u : Ⓔ C,
        q : (B.sig ⨁ C) ⨁ (B.sig ⨂ C)] ⊢[Δ]
      q :: ((λ w . w :: never) ▹ select (map f ▹ filter p d) u) =
        q :: ((λ w . w :: never) ▹
          select (filterMap (λ x . if p x then just (f x) else nothing) d) u) ⦂
      ((B.sig ⨁ C) ⨁ (B.sig ⨂ C)).sig := by
  eq_calc f p d u q ⊢
      q :: ((λ w . w :: never) ▹ select (map f ▹ filter p d) u)
    = { unfold fmapE }
      q :: (delay (λ w . w :: never) ⧁ select (map f ▹ filter p d) u)
    = { map_filter_st }
      q :: (delay (λ w . w :: never) ⧁
        select (filterMap (λ x . if p x then just (f x) else nothing) d) u)
    = { unfold fmapE }
      q :: ((λ w . w :: never) ▹ select (filterMap (λ x . if p x then just (f x) else nothing) d) u)

/-- `f q :: filter p (map f ▹ d) = map f (q :: filter (λ x . p (f x)) d)`, for every `f`. -/
theorem filter_map_cons {A B : Typ} : A.Closed → B.Closed →
    [f : A ⟶ B, p : B ⟶ BoolT, d : Ⓔ A.sig, q : A] ⊢[Δ]
      f q :: filter p (map f ▹ d) = map f (q :: filter (λ x . p (f x)) d) ⦂ B.sig := by
  intro hA hB
  eq_calc f p d q ⊢
      f q :: filter p (map f ▹ d)
    = { filter_map_st }
      f q :: (map f ▹ filter (λ x . p (f x)) d)
    = { map_filter_st }
      f q :: filterMap (λ x . if (λ y . p (f y)) x then just (f x) else nothing) d
    = { map_filter_cons }
      map f (q :: filter (λ x . p (f x)) d)

-----------------------------------
-- For an `Ⓔ`-value variable     --
-----------------------------------

/-- `filter p (filter q d) = filter (λ x . p x && q x) d`. -/
theorem filter_filter_var {A : Typ} : A.Closed →
    [p : A ⟶ BoolT, q : A ⟶ BoolT, d : Ⓔ A.sig] ⊢[Δ]
      filter p (filter q d) = filter (λ x . p x && q x) d ⦂ Ⓔ A.sig := by
  intro hA
  eq_calc p q d ⊢
      filter p (filter q d)
    = { beta }
      (λ y . filter p (filter q y)) d
    = { filter_filter }
      filter (λ x . p x && q x) d

-----------------------------------
-- `filter` on a signal          --
-----------------------------------

/-- `filterSig p (s :: t) = s :: filter p t`, for every `s` and `t`. -/
theorem filterSig_sig {A : Typ} : A.Closed →
    [p : A ⟶ BoolT, s : A, t : Ⓔ A.sig] ⊢[Δ] filterSig p (s :: t) = s :: filter p t ⦂ A.sig := by
  intro hA
  eq_calc p s t ⊢ with g := λ x . if p x then just x else nothing
      filterSig p (s :: t)
    = { unfold filterSig filter mapMaybe fmapE }
      s :: mkSig (watch (nothing :: (delay (map g) ⧁ tail (s :: t))))
    = { tail_sig }
      s :: mkSig (watch (nothing :: (delay (map g) ⧁ t)))
    = { unfold fmapE filter mapMaybe }
      s :: filter p t

/-- `tail (filterSig p xs) ≗ filter p (tail xs)`: the next update of `filterSig p xs` is the
filtered next update of `xs`. -/
theorem tail_filterSig {A : Typ} : A.Closed →
    [p : A ⟶ BoolT, xs : A.sig] ⊢[Δ] tail (filterSig p xs) ≗ filter p (tail xs) ⦂ Ⓔ A.sig := by
  intro hA
  eq_calc p xs ⊢
      tail (filterSig p xs)
    = { sig_eta }
      tail (filterSig p (head xs :: tail xs))
    = { filterSig_sig }
      tail (head xs :: filter p (tail xs))
    ≗ { tail_sig }
      filter p (tail xs)

/-- `filterSig p ∘ map f = map f ∘ filterSig (λ x . p (f x))`, for every `f`:
the filtered `Ⓔ`-value is held by one signal only. -/
theorem filterSig_map {A B : Typ} : A.Closed → B.Closed →
    [f : A ⟶ B, p : B ⟶ BoolT] ⊢[Δ]
      filterSig p ∘ map f = map f ∘ filterSig (λ x . p (f x)) ⦂ A.sig ⟶ B.sig := by
  intro hA hB
  eq_calc f p ⊢
      filterSig p ∘ map f
    = { unfold map }
      λ xs . filterSig p (f (head xs) :: (delay (map f) ⧁ tail xs))
    = { filterSig_sig }
      λ xs . f (head xs) :: filter p (delay (map f) ⧁ tail xs)
    = { unfold fmapE }
      λ xs . f (head xs) :: filter p (map f ▹ tail xs)
    = { filter_map_cons }
      λ xs . map f (head xs :: filter (λ x . p (f x)) (tail xs))
    = { unfold filterSig }
      map f ∘ filterSig (λ x . p (f x))

/-- `filterSig p ∘ filterSig q = filterSig (λ x . p x && q x)`. -/
theorem filterSig_filterSig {A : Typ} : A.Closed →
    [p : A ⟶ BoolT, q : A ⟶ BoolT] ⊢[Δ]
      filterSig p ∘ filterSig q = filterSig (λ x . p x && q x) ⦂
      A.sig ⟶ A.sig := by
  intro hA
  eq_calc p q ⊢
      filterSig p ∘ filterSig q
    = { unfold filterSig }
      λ xs . filterSig p (head xs :: filter q (tail xs))
    = { filterSig_sig }
      λ xs . head xs :: filter p (filter q (tail xs))
    = { filter_filter_var, unfold filterSig }
      filterSig (λ x . p x && q x)

/-- `filterSig p (const x) = const x`. -/
theorem filterSig_const {A : Typ} : A.Closed →
    [p : A ⟶ BoolT, x : A] ⊢[Δ] filterSig p (const x) = const x ⦂ A.sig := by
  intro hA
  eq_calc p x ⊢
      filterSig p (const x)
    = { unfold const }
      filterSig p (x :: never)
    = { filterSig_sig }
      x :: filter p never
    = { filter_never, unfold const }
      const x

-----------------------------------
-- Unit and zero laws            --
-----------------------------------

/-- `q :: filterMap just d = q :: d`: keeping every payload keeps the `Ⓔ`-value. -/
theorem filterMap_just_cons {A : Typ} : A.Closed →
    [d : Ⓔ A.sig, q : A] ⊢[Δ] q :: filterMap (λ x . just x) d = q :: d ⦂ A.sig := by
  intro hA
  eq_calc d q ⊢
      q :: filterMap (λ x . just x) d
    = { unfold filterMap }
      q :: mkSig (watch (nothing :: (map (λ x . just x) ▹ d)))
    = { watch_head }
      q :: mkSig (watch (just q :: (map (λ x . just x) ▹ d)))
    = { beta }
      q :: mkSig (watch ((λ x . just x) q :: (map (λ x . just x) ▹ d)))
    = { map_sig }
      q :: mkSig (watch (map (λ a . just a) (q :: d)))
    = { watch_just }
      q :: mkSig ((λ s . head s) ▹ tail (q :: d))
    = { mkSig_head_tail }
      q :: tail (q :: d)
    = { tail_sig }
      q :: d

/-- `q :: filter (λ _ . true) d = q :: d`: a filter that keeps everything keeps the `Ⓔ`-value. -/
theorem filter_true_cons {A : Typ} : A.Closed →
    [d : Ⓔ A.sig, q : A] ⊢[Δ] q :: filter (λ _ . true) d = q :: d ⦂ A.sig := by
  intro hA
  eq_calc d q ⊢
      q :: filter (λ _ . true) d
    = { unfold filter mapMaybe filterMap, case_beta }
      q :: filterMap (λ x . just x) d
    = { filterMap_just_cons }
      q :: d

/-- `filter (λ _ . true) d ≗ d`: only owned, since two holders of an allocating `d` would run
it twice (`filter_true_cons` is the equation under `::`). -/
theorem filter_true {A : Typ} : A.Closed →
    [d : Ⓔ A.sig, q : A] ⊢[Δ] filter (λ _ . true) d ≗ d ⦂ Ⓔ A.sig := by
  intro hA
  exact EqJ.own_of_sig hA (by eq_tc) (by eq_tc) (by eq_tc) (filter_true_cons hA)

/-- `filterMap (λ x . just x) d ≗ d`, as `filter_true`. -/
theorem filterMap_just {A : Typ} : A.Closed →
    [d : Ⓔ A.sig, q : A] ⊢[Δ] filterMap (λ x . just x) d ≗ d ⦂ Ⓔ A.sig := by
  intro hA
  exact EqJ.own_of_sig hA (by eq_tc) (by eq_tc) (by eq_tc) (filterMap_just_cons hA)

/-- `filterMap (λ x . just (f x)) d ≗ map f ▹ d`: mapping is filtering that keeps everything. -/
theorem filterMap_just_map {A B : Typ} : A.Closed → B.Closed →
    [f : A ⟶ B, d : Ⓔ A.sig, q : B] ⊢[Δ] filterMap (λ x . just (f x)) d ≗ map f ▹ d ⦂ Ⓔ B.sig := by
  intro hA hB
  have h : [f : A ⟶ B, d : Ⓔ A.sig, q : B] ⊢[Δ]
      q :: filterMap (λ x . just (f x)) d = q :: (map f ▹ d) ⦂ B.sig := by
    eq_calc f d q ⊢
        q :: filterMap (λ x . just (f x)) d
      = { unfold filterMap }
        q :: mkSig (watch (nothing :: (map (λ x . just (f x)) ▹ d)))
      = { unfold comp, beta }
        q :: mkSig (watch (nothing :: (map ((λ x . just x) ∘ f) ▹ d)))
      = { map_map_fmapE }
        q :: mkSig (watch (nothing :: (map (λ x . just x) ▹ (map f ▹ d))))
      = { unfold filterMap }
        q :: filterMap (λ x . just x) (map f ▹ d)
      = { filterMap_just_cons }
        q :: (map f ▹ d)
  exact EqJ.own_of_sig hB (by eq_tc) (by eq_tc) (by eq_tc) h

/-- `filter (λ _ . false) d = never`: a filter that drops everything never fires. -/
theorem filter_false {A : Typ} : A.Closed →
    [d : Ⓔ A.sig] ⊢[Δ] filter (λ _ . false) d = never ⦂ Ⓔ A.sig := by
  intro hA
  eq_calc d ⊢
      filter (λ _ . false) d
    = { unfold filter mapMaybe filterMap, case_beta }
      mkSig (watch (nothing :: (map (λ x . nothing) ▹ d)))
    = { watch_nothing }
      mkSig never
    = { mkSig_never }
      never

/-- `filterMap (λ _ . nothing) d = never`. -/
theorem filterMap_nothing {A B : Typ} : A.Closed → B.Closed →
    [d : Ⓔ A.sig] ⊢[Δ] filterMap (λ _ . nothing) d = never ⦂ Ⓔ B.sig := by
  intro hA hB
  eq_calc d ⊢
      filterMap (λ _ . nothing) d
    = { unfold filterMap, watch_nothing }
      mkSig never
    = { mkSig_never }
      never

/-- `filterSig (λ _ . true) xs = xs`: keeping every update keeps the signal. -/
theorem filterSig_true {A : Typ} : A.Closed →
    [xs : A.sig] ⊢[Δ] filterSig (λ _ . true) xs = xs ⦂ A.sig := by
  intro hA
  eq_calc xs ⊢
      filterSig (λ _ . true) xs
    = { unfold filterSig }
      head xs :: filter (λ _ . true) (tail xs)
    = { filter_true_cons }
      head xs :: tail xs
    = { sig_eta }
      xs

/-- `filterSig (λ _ . false) xs = const (head xs)`: dropping every update leaves the first value. -/
theorem filterSig_false {A : Typ} : A.Closed →
    [xs : A.sig] ⊢[Δ] filterSig (λ _ . false) xs = const (head xs) ⦂ A.sig := by
  intro hA
  eq_calc xs ⊢
      filterSig (λ _ . false) xs
    = { unfold filterSig }
      head xs :: filter (λ _ . false) (tail xs)
    = { filter_false }
      head xs :: never
    = { unfold const }
      const (head xs)

end Equality
