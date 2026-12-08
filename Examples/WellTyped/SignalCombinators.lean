import Rizzo.Util.Combinators

/-!
Well-typed signal combinators; `map` is in `Rizzo.Util.Combinators`.
-/

open Term Typ RizzoNotation

variable {Γ : Ctx} {Δ : ChanCtx} {H : HeapTy} {A B : Typ}

----------------------------------------------------------------------
-- scan : (B → A → B) → B → Sig A → Sig B
----------------------------------------------------------------------

termdef Term.scan (B : Typ) : Term :=
  fix r . λ f b (a :: as) .
    let b' = f b a in
    b' ::{B} (delay (λ r' . r' f b') ⊛ r ⧁ as)

lemma HasType.scan :
    A.Closed → B.Closed →
    Γ ⊢[Δ, H] scan B ⦂ (B ⟶ A ⟶ B) ⟶ B ⟶ A.sig ⟶ B.sig := by
  intro hA hB
  type_check [Term.scan]

----------------------------------------------------------------------
-- scanMap : (B → A → B) → (B → C) → B → Sig A → Sig C
----------------------------------------------------------------------

termdef Term.scanMap (C : Typ) : Term :=
  fix r . λ f p acc (a :: as) .
    let acc' = f acc a in
    p acc' ::{C} (delay (λ r' . r' f p acc') ⊛ r ⧁ as)

lemma HasType.scanMap {C : Typ} :
    A.Closed → B.Closed → C.Closed →
    Γ ⊢[Δ, H] scanMap C ⦂ (B ⟶ A ⟶ B) ⟶ (B ⟶ C) ⟶ B ⟶ A.sig ⟶ C.sig := by
  intro hA hB hC
  type_check [Term.scanMap]

----------------------------------------------------------------------
-- scanAwait : (B → A → B) → B → Ⓔ (Sig A) → Sig B
----------------------------------------------------------------------

termdef Term.scanAwait (B : Typ) : Term :=
  λ f b s . b ::{B} (scan {B} f b ▹ s)

lemma HasType.scanAwait :
    A.Closed → B.Closed →
    Γ ⊢[Δ, H] scanAwait B ⦂ (B ⟶ A ⟶ B) ⟶ B ⟶ Ⓔ (A.sig) ⟶ B.sig := by
  intro hA hB
  type_check [Term.scanAwait] using [HasType.fmapE, HasType.scan]

----------------------------------------------------------------------
-- zip : Sig A → Sig B → Sig (A × B): in Rizzo/Util/Combinators.lean, since
-- the rule `zip_head` names it
----------------------------------------------------------------------

----------------------------------------------------------------------
-- zipWith : (A → B → C) → Sig A → Sig B → Sig C
----------------------------------------------------------------------

termdef Term.zipWith (C : Typ) : Term :=
  fix r . λ f as bs .
    let cont =
      (λ r' x .
        case x of
          left  as'     . r' f as' bs
        | right bs'     . r' f as bs'
        | both  as' bs' . r' f as' bs') in
    f (head as) (head bs) ::{C} (delay cont ⊛ r ⧁ select (tail as) (tail bs))

lemma HasType.zipWith {C : Typ} :
    A.Closed → B.Closed → C.Closed →
    Γ ⊢[Δ, H] zipWith C ⦂ (A ⟶ B ⟶ C) ⟶ A.sig ⟶ B.sig ⟶ C.sig := by
  intro hA hB hC
  type_check [Term.zipWith]

----------------------------------------------------------------------
-- sample : Sig A → Sig B → Sig (A × B)
----------------------------------------------------------------------

termdef Term.sample (A B : Typ) : Term :=
  λ xs . map {A ⨂ B} (λ y . (head xs, y))

lemma HasType.sample :
    A.Closed → B.Closed →
    Γ ⊢[Δ, H] sample A B ⦂ A.sig ⟶ B.sig ⟶ (A ⨂ B).sig := by
  intro hA hB
  type_check [Term.sample] using [HasType.map]

----------------------------------------------------------------------
-- sampleWith : (A → B → C) → Sig A → Sig B → Sig C
----------------------------------------------------------------------

termdef Term.sampleWith (C : Typ) : Term :=
  λ f xs . map {C} (λ y . f (head xs) y)

lemma HasType.sampleWith {C : Typ} :
    A.Closed → B.Closed → C.Closed →
    Γ ⊢[Δ, H] sampleWith C ⦂ (A ⟶ B ⟶ C) ⟶ A.sig ⟶ B.sig ⟶ C.sig := by
  intro hA hB hC
  type_check [Term.sampleWith] using [HasType.map]

----------------------------------------------------------------------
-- sample_beta : Sig A → Sig B → Sig (A × B)
-- (`sample`, β-expanded)
----------------------------------------------------------------------

termdef Term.sample_beta (A B : Typ) : Term :=
  λ xs . map {A ⨂ B} ((λ x y . (x, y)) (head xs))

lemma HasType.sample_beta :
    A.Closed → B.Closed →
    Γ ⊢[Δ, H] sample_beta A B ⦂ A.sig ⟶ B.sig ⟶ (A ⨂ B).sig := by
  intro hA hB
  type_check [Term.sample_beta] using [HasType.map]

----------------------------------------------------------------------
-- interleave : (A → A → A) → Ⓔ (Sig A) → Ⓔ (Sig A) → Ⓔ (Sig A)
----------------------------------------------------------------------

termdef Term.interleave (A : Typ) : Term :=
  fix r . λ f xs ys .
    let cont = (λ r' x .
        case x of
          left  (xhd :: xs') . xhd ::{A} (r' f xs' ys)
        | right (yhd :: ys') . yhd ::{A} (r' f xs ys')
        | both (xhd :: xs') (yhd :: ys') .
            (f xhd yhd) ::{A} (r' f xs' ys'))
    in delay cont ⊛ r ⧁ select xs ys

lemma HasType.interleave :
    A.Closed →
    Γ ⊢[Δ, H] interleave A ⦂
      (A ⟶ A ⟶ A) ⟶ Ⓔ (A.sig) ⟶ Ⓔ (A.sig) ⟶ Ⓔ (A.sig) := by
  intro hA
  type_check [Term.interleave]

----------------------------------------------------------------------
-- switchS : Sig A → Ⓔ (A → Sig A) → Sig A
----------------------------------------------------------------------

termdef Term.switchS (A : Typ) : Term :=
  fix r . λ (x :: xs) d .
    let cont = λ r' y .
      case y of
        left z   . r' z d
      | right f' . f' x
      | both _ f' . f' x
    in x ::{A} (delay cont ⊛ r ⧁ select xs d)

lemma HasType.switchS :
    A.Closed →
    Γ ⊢[Δ, H] switchS A ⦂ A.sig ⟶ Ⓔ (A ⟶ A.sig) ⟶ A.sig := by
  intro hA
  type_check [Term.switchS]

----------------------------------------------------------------------
-- switchR : Sig A → Ⓔ (Sig (A → Sig A)) → Sig A
----------------------------------------------------------------------

termdef Term.switchR (A : Typ) : Term :=
  fix r . λ (x :: xs) d .
    let cont = λ r' y .
      case y of
        left z          . r' z d
      | right (f :: d') . r' (f x) d'
      | both _ (f :: d') . r' (f x) d'
    in x ::{A} delay cont ⊛ r ⧁ select xs d

lemma HasType.switchR :
    A.Closed →
    Γ ⊢[Δ, H] switchR A ⦂ A.sig ⟶ Ⓔ (A ⟶ A.sig).sig ⟶ A.sig := by
  intro hA
  type_check [Term.switchR]

----------------------------------------------------------------------
-- switch : Sig A → Ⓔ (Sig A) → Sig A
----------------------------------------------------------------------

termdef Term.switch (A : Typ) : Term :=
  fix r . λ (x :: xs) d .
    let cont = λ r' y .
      case y of
        left z   . r' z d
      | right d' . d'
      | both _ d' . d'
    in x ::{A} delay cont ⊛ r ⧁ select xs d

lemma HasType.switch :
    A.Closed →
    Γ ⊢[Δ, H] switch A ⦂ A.sig ⟶ Ⓔ (A.sig) ⟶ A.sig := by
  intro hA
  type_check [Term.switch]

----------------------------------------------------------------------
-- switchAt : Sig C → Sig C → Ⓔ 1 → Sig C
----------------------------------------------------------------------

termdef Term.switchAt (C : Typ) : Term :=
  λ xs ys d . switch {C} xs (ys @ d)

lemma HasType.switchAt {C : Typ} :
    C.Closed →
    Γ ⊢[Δ, H] switchAt C ⦂ C.sig ⟶ C.sig ⟶ Ⓔ 𝟭 ⟶ C.sig := by
  intro hC
  type_check [Term.switchAt] using [HasType.switch, HasType.atOp]

----------------------------------------------------------------------
-- joinS : Sig (Sig A) → Sig A
----------------------------------------------------------------------

termdef Term.joinS (A : Typ) : Term :=
  fix r . λ (xs :: xss) . switch {A} xs (r ⧁ xss)

lemma HasType.joinS :
    A.Closed →
    Γ ⊢[Δ, H] joinS A ⦂ A.sig.sig ⟶ A.sig := by
  intro hA
  type_check [Term.joinS] using [HasType.switch]

----------------------------------------------------------------------
-- const : A → Sig A
----------------------------------------------------------------------

termdef Term.const (A : Typ) : Term := λ x . x ::{A} never

lemma HasType.const :
    A.Closed →
    Γ ⊢[Δ, H] const A ⦂ A ⟶ A.sig := by
  intro hA
  type_check [Term.const]

----------------------------------------------------------------------
-- mapMaybe : (A → Bool) → Ⓔ (Sig A) → Ⓔ (Sig (Maybe A))
----------------------------------------------------------------------

termdef Term.mapMaybe (A : Typ) : Term :=
  λ f d . map {MaybeT A} (λ x . if f x then just x else nothing) ▹ d

lemma HasType.mapMaybe :
    A.Closed →
    Γ ⊢[Δ, H] mapMaybe A ⦂ (A ⟶ BoolT) ⟶ Ⓔ A.sig ⟶ Ⓔ (MaybeT A).sig := by
  intro hA
  type_check [Term.mapMaybe] using [HasType.fmapE, HasType.map]

----------------------------------------------------------------------
-- filter : (A → Bool) → Ⓔ (Sig A) → Ⓔ (Sig A)
----------------------------------------------------------------------

termdef Term.filter (A : Typ) : Term :=
  λ p s . mkSig {A} (watch (nothing ::{MaybeT A} (mapMaybe {A} p s)))

lemma HasType.filter :
    A.Closed →
    Γ ⊢[Δ, H] filter A ⦂ (A ⟶ BoolT) ⟶ Ⓔ A.sig ⟶ Ⓔ A.sig := by
  intro hA
  type_check [Term.filter] using [HasType.mkSig, HasType.mapMaybe, HasType.map]

----------------------------------------------------------------------
-- filterMap : (A → Maybe B) → Ⓔ (Sig A) → Ⓔ (Sig B)
----------------------------------------------------------------------

/-- `filter` fused with a map: keeps `y` whenever `f` gives `just y`. -/
termdef Term.filterMap (B : Typ) : Term :=
  λ f s . mkSig {B} (watch (nothing ::{MaybeT B} (map {MaybeT B} f ▹ s)))

lemma HasType.filterMap {B : Typ} :
    A.Closed → B.Closed →
    Γ ⊢[Δ, H] filterMap B ⦂ (A ⟶ MaybeT B) ⟶ Ⓔ A.sig ⟶ Ⓔ B.sig := by
  intro hA hB
  type_check [Term.filterMap] using [HasType.mkSig, HasType.fmapE, HasType.map]

----------------------------------------------------------------------
-- filterSig : (A → Bool) → Sig A → Sig A
----------------------------------------------------------------------

/-- `filter` on a signal: the head is always kept, the updates are filtered. -/
termdef Term.filterSig (A : Typ) : Term :=
  λ p (x :: xs) . x ::{A} filter {A} p xs

lemma HasType.filterSig :
    A.Closed →
    Γ ⊢[Δ, H] filterSig A ⦂ (A ⟶ BoolT) ⟶ A.sig ⟶ A.sig := by
  intro hA
  type_check [Term.filterSig] using [HasType.filter]
