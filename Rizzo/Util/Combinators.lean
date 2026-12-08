import Rizzo.Util.Notation
import Rizzo.Substitution

/-!
Combinators of the equational theory's rules and the example programs.
As functions, `fmapE`/`atOp`/`comp` evaluate their arguments once, now, unlike the
terms they abbreviate (`delay f ⧁ d`, `f ∘ g`), which evaluate them at each use.
-/

open Term Typ RizzoNotation

variable {Γ : Ctx} {Δ : ChanCtx} {H : HeapTy} {A B C : Typ}

----------------------------------------------------------------------
-- (▹) : (A → B) → Ⓔ A → Ⓔ B
----------------------------------------------------------------------

termdef Term.fmapE : Term := λ f a . delay f ⧁ a

lemma Term.fmapE_closed : Term.fmapE.Closed := by simp [Term.fmapE, Term.ClosedAt]

lemma HasType.fmapE :
    A.Closed → B.Closed →
    Γ ⊢[Δ, H] fmapE ⦂ (A ⟶ B) ⟶ Ⓔ A ⟶ Ⓔ B := by
  intro hA hB
  type_check [Term.fmapE]

----------------------------------------------------------------------
-- (@) : B → Ⓔ A → Ⓔ B
----------------------------------------------------------------------

termdef Term.atOp : Term := λ v d . (λ _ . v) ▹ d

lemma Term.atOp_closed : Term.atOp.Closed := by simp [Term.atOp, Term.fmapE, Term.ClosedAt]

lemma HasType.atOp :
    A.Closed → B.Closed →
    Γ ⊢[Δ, H] atOp ⦂ B ⟶ Ⓔ A ⟶ Ⓔ B := by
  intro hA hB
  type_check [Term.atOp] using [HasType.fmapE]

----------------------------------------------------------------------
-- comp : (B → C) → (A → B) → A → C
----------------------------------------------------------------------

termdef Term.comp : Term := λ f g x . f (g x)

lemma Term.comp_closed : Term.comp.Closed := by simp [Term.comp, Term.ClosedAt]

lemma HasType.comp :
    A.Closed → B.Closed → C.Closed →
    Γ ⊢[Δ, H] comp ⦂ (B ⟶ C) ⟶ (A ⟶ B) ⟶ A ⟶ C := by
  intro hA hB hC
  type_check [Term.comp]

----------------------------------------------------------------------
-- mkSig : Ⓔ A → Ⓔ (Sig A), the signal of the values `d` produces
----------------------------------------------------------------------

termdef Term.mkSig (A : Typ) : Term :=
  fix r . λ da . delay (λ r' a . a ::{A} r' da) ⊛ r ⧁ da

lemma Term.mkSig_closed {A : Typ} : (Term.mkSig A).Closed := by
  simp [Term.mkSig, Term.ClosedAt]

lemma HasType.mkSig :
    A.Closed →
    Γ ⊢[Δ, H] mkSig A ⦂ Ⓔ A ⟶ Ⓔ A.sig := by
  intro hA
  type_check [Term.mkSig]

----------------------------------------------------------------------
-- renew : Sig A → Ⓔ B → Sig A, the head of `x`, rebuilt when `x` or `d` ticks
----------------------------------------------------------------------

termdef Term.renew (A : Typ) : Term :=
  fix r . λ x d . head x ::{A} (delay (λ r' u . r' x d) ⊛ r ⧁ select (tail x) d)

lemma Term.renew_closed {A : Typ} : (Term.renew A).Closed := by
  simp [Term.renew, Term.ClosedAt]

lemma HasType.renew :
    A.Closed → B.Closed →
    Γ ⊢[Δ, H] renew A ⦂ A.sig ⟶ Ⓔ B ⟶ A.sig := by
  intro hA hB
  type_check [Term.renew]

----------------------------------------------------------------------
-- zip : Sig A → Sig B → Sig (A × B)
----------------------------------------------------------------------

termdef Term.zip (A B : Typ) : Term :=
  fix r . λ as bs .
    let cont =
      (λ r' x .
        case x of
          left  as'     . r' as' bs
        | right bs'     . r' as bs'
        | both  as' bs' . r' as' bs') in
    (head as, head bs) ::{A ⨂ B} (delay cont ⊛ r ⧁ select (tail as) (tail bs))

lemma Term.zip_closed {A B : Typ} : (Term.zip A B).Closed := by
  simp [Term.zip, Term.letIn, Term.ClosedAt]

lemma HasType.zip :
    A.Closed → B.Closed →
    Γ ⊢[Δ, H] zip A B ⦂ A.sig ⟶ B.sig ⟶ (A ⨂ B).sig := by
  intro hA hB
  type_check [Term.zip]

----------------------------------------------------------------------
-- map : (A → B) → Sig A → Sig B
----------------------------------------------------------------------

termdef Term.map (B : Typ) : Term :=
  fix r . λ f (x :: xs) .
    f x ::{B} (delay (λ r' . r' f) ⊛ r ⧁ xs)

lemma HasType.map :
    A.Closed → B.Closed →
    Γ ⊢[Δ, H] map B ⦂ (A ⟶ B) ⟶ A.sig ⟶ B.sig := by
  intro hA hB
  type_check [Term.map]

lemma Term.map_closed {B} : (Term.map B).Closed := by
  simp [Term.map, Term.letIn, Term.ClosedAt]

----------------------------------------------------------------------
-- fmap on Maybe : (A → B) → Maybe A → Maybe B and joinMb : Maybe (Maybe A) → Maybe A
----------------------------------------------------------------------

/-- `fmap` on `Maybe`: the term `Term.fmap` computes at `α ⨁ 𝟭`, at any types
(`Term.fmapMaybe_eq_fmap`). -/
termdef Term.fmapMaybe : Term :=
  λ f m . case m of in1 a . in1 ((λ g y . g y) f a) | in2 z . in2 ((λ g y . y) f z)

/-- `fmapMaybe` is `fmap` at `α ⨁ 𝟭`. -/
theorem Term.fmapMaybe_eq_fmap {A B : Typ} : Term.fmapMaybe = Term.fmap₁ (.var 0 ⨁ 𝟭) A B := rfl

lemma HasType.fmapMaybe :
    A.Closed → B.Closed → Γ ⊢[Δ, H] fmapMaybe ⦂ (A ⟶ B) ⟶ (A ⨁ 𝟭) ⟶ (B ⨁ 𝟭) := by
  intro hA hB
  type_check [Term.fmapMaybe]

lemma Term.fmapMaybe_closed : Term.fmapMaybe.Closed := by simp [Term.fmapMaybe, Term.ClosedAt]

/-- The paper's `join` on `Maybe`. -/
termdef Term.joinMb : Term := λ m . case m of just n . n | nothing . nothing

lemma HasType.joinMb :
    A.Closed →
    Γ ⊢[Δ, H] joinMb ⦂ ((A ⨁ 𝟭) ⨁ 𝟭) ⟶ (A ⨁ 𝟭) := by
  intro hA
  type_check [Term.joinMb]

lemma Term.joinMb_closed : Term.joinMb.Closed := by simp [Term.joinMb, Term.ClosedAt]
