import Rizzo.Util.Combinators

/-!
Simple well-typed example terms
-/

open Term Typ RizzoNotation

variable {Γ : Ctx} {Δ : ChanCtx} {H : HeapTy} {A : Typ}


----------------------------------------------------------------------
-- List A = μα. 1 + (A × α):  nil : List A  and  cons : A → List A → List A
----------------------------------------------------------------------

abbrev Term.nilL (A : Typ) : Term := cons (𝟭 ⨁ (A ⨂ α₀)) (in1 unit)
termabbrev Term.consL (A : Typ) : Term :=
  λ hd tl . cons {𝟭 ⨁ (A ⨂ α₀)} (in2 (hd, tl))

lemma HasType.nilL : A.Closed → Γ ⊢[Δ, H] nilL A ⦂ ListTy A := by
  intro hA; type_check [Term.nilL]

lemma HasType.consL :
    A.Closed → Γ ⊢[Δ, H] consL A ⦂ A ⟶ ListTy A ⟶ ListTy A := by
  intro hA; type_check [Term.consL]

----------------------------------------------------------------------
-- snoc : List A → A → List A
----------------------------------------------------------------------

termdef Term.snoc (A : Typ) : Term :=
  λ xs y . recur {𝟭 ⨁ (A ⨂ α₀)} {ListTy A} (p .
    case p of
      in1 _ . consL {A} y (nilL A)
    | in2 (x, (_, rec)) . consL {A} x rec) xs

lemma HasType.snoc :
    A.Closed → Γ ⊢[Δ, H] snoc A ⦂ ListTy A ⟶ A ⟶ ListTy A := by
  intro hA; type_check [Term.snoc]

----------------------------------------------------------------------
-- length : List A → Nat
----------------------------------------------------------------------

termdef Term.length (A : Typ) : Term :=
  λ xs . recur {𝟭 ⨁ (A ⨂ α₀)} {NatTy} (p .
    case p of in1 _ . zero | in2 q . succ (pr2 (pr2 q))) xs

lemma HasType.length :
    A.Closed → Γ ⊢[Δ, H] length A ⦂ ListTy A ⟶ NatTy := by
  intro hA; type_check [Term.length]

----------------------------------------------------------------------
-- isEven : Nat → Bool
----------------------------------------------------------------------

termdef Term.isEven : Term :=
  λ n . recNatFn {BoolT} true (λ _ b . if b then false else true) n

lemma HasType.isEven : Γ ⊢[Δ, H] isEven ⦂ NatTy ⟶ BoolT := by
  type_check [Term.isEven] using [HasType.recNatFn]

----------------------------------------------------------------------
-- plus : Nat → Nat → Nat
----------------------------------------------------------------------

termdef Term.plus : Term := λ m n . recNatFn {NatTy} n (λ _ acc . succ acc) m

lemma HasType.plus : Γ ⊢[Δ, H] plus ⦂ NatTy ⟶ NatTy ⟶ NatTy := by
  type_check [Term.plus]

----------------------------------------------------------------------
-- addHead : Sig Nat → Sig Nat  (from section 6.2)
-- addHead xs = map (λ x . x + head xs) xs
----------------------------------------------------------------------

termdef Term.addHead : Term := λ xs . map {NatTy} (λ x . plus x (head xs)) xs

lemma HasType.addHead : Γ ⊢[Δ, H] addHead ⦂ NatTy.sig ⟶ NatTy.sig := by
  type_check [Term.addHead] using [HasType.map, HasType.plus]

----------------------------------------------------------------------
-- sumSnd : List (A × Nat) → Nat, the sum of the second components
----------------------------------------------------------------------

termdef Term.sumSnd (A : Typ) : Term :=
  λ l . recur {𝟭 ⨁ ((A ⨂ NatTy) ⨂ α₀)} {NatTy} (q .
    case q of in1 _ . zero | in2 (x, (_, acc)) . plus (pr2 x) acc) l

lemma HasType.sumSnd : A.Closed → Γ ⊢[Δ, H] sumSnd A ⦂ ListTy (A ⨂ NatTy) ⟶ NatTy := by
  intro hA; type_check [Term.sumSnd] using [HasType.plus]

----------------------------------------------------------------------
-- Rose A = μα. A × List α, a μ-type that is not flat
----------------------------------------------------------------------

abbrev RoseTy (A : Typ) : Typ := μ (A ⨂ ListTy α₁)

termabbrev Term.node (A : Typ) : Term := λ a cs . cons {A ⨂ ListTy α₁} (a, cs)

lemma HasType.node : A.Closed → Γ ⊢[Δ, H] node A ⦂ A ⟶ ListTy (RoseTy A) ⟶ RoseTy A := by
  intro hA; type_check [Term.node]

/-- The recursor for rose trees, `(A × List (Rose A × B) → B) → Rose A → B`. -/
termdef Term.recRose (A B : Typ) : Term := λ s t . recur {A ⨂ ListTy α₁} {B} (p . s p) t

lemma HasType.recRose {B : Typ} :
    A.Closed → B.Closed →
    Γ ⊢[Δ, H] recRose A B ⦂ ((A ⨂ ListTy (RoseTy A ⨂ B)) ⟶ B) ⟶ RoseTy A ⟶ B := by
  intro hA hB; type_check [Term.recRose]

/-- The number of nodes of a rose tree. -/
termdef Term.sizeRose (A : Typ) : Term :=
  λ t . recur {A ⨂ ListTy α₁} {NatTy} (p . succ (sumSnd {RoseTy A} (pr2 p))) t

lemma HasType.sizeRose : A.Closed → Γ ⊢[Δ, H] sizeRose A ⦂ RoseTy A ⟶ NatTy := by
  intro hA; type_check [Term.sizeRose] using [HasType.sumSnd]
