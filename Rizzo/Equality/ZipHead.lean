import Rizzo.Equality.Renew

/-!
Validity of `zip_head`: `(λ w . λ u . head w) (zip x y) = λ u . (head x, head y)`.

The left allocates the zipped signal `ℓ` alone; no island accounts for it.
Its updates are built by the stored tail `zipTail`, which rebuilds itself
(`Heap.BuiltBy`) with the pair of the heads of `x`'s and `y`'s signals; so `ℓ` holds
that pair after each tick, by the machine's own moments.
-/

open Typ Term

--------------------------------------
-- What `zip` evaluates to          --
--------------------------------------

/-- The continuation of `zip` at the signals `l₁`, `l₂`:
`λ r' w . case w of left a . r' a l₂ | right b . r' l₁ b | both a b . r' a b`. -/
def Term.zipCont (l₁ l₂ : Loc) : Term :=
  Term.lam (Term.lam (Term.case (Term.var 0)
    (Term.case (Term.var 0) (Term.app (Term.app (Term.var 3) (Term.var 0)) (Term.loc l₂)) (Term.app (Term.app (Term.var 3) (Term.loc l₁)) (Term.var 0)))
    (Term.app (Term.app (Term.var 2) (Term.pr1 (Term.var 0))) (Term.pr2 (Term.var 0)))))

/-- The body of `zip` (`as` = var 1, `bs` = var 0):
`let cont = … in (head as, head bs) :: (delay cont ⊛ delay zip ⧁ select (tail as) (tail bs))`. -/
def Term.zipBody (A B : Typ) : Term :=
  Term.letIn (Term.lam (Term.lam (Term.case (Term.var 0)
      (Term.case (Term.var 0) (Term.app (Term.app (Term.var 3) (Term.var 0)) (Term.var 4)) (Term.app (Term.app (Term.var 3) (Term.var 5)) (Term.var 0)))
      (Term.app (Term.app (Term.var 2) (Term.pr1 (Term.var 0))) (Term.pr2 (Term.var 0))))))
    (Term.sig (A ⨂ B) (Term.pair (Term.head (Term.var 2)) (Term.head (Term.var 1)))
      (Term.appE (Term.appA (Term.delay (Term.var 0)) (Term.delay (Term.zip A B))) (Term.select (Term.tail (Term.var 2)) (Term.tail (Term.var 1)))))

/-- `zip`'s unfolding, `λ as bs . zipBody`. -/
def Term.zipFun (A B : Typ) : Term := Term.lam (Term.lam (Term.zipBody A B))

/-- The stored tail of `zip l₁ l₂`: on `select (tail l₁) (tail l₂)`, build `zip l₁ l₂` again. -/
def MVal.zipTail (A B : Typ) (l₁ l₂ : Loc) : MVal :=
  (MVal.delay (Term.app (Term.zipCont l₁ l₂) (Term.zip A B))).appE ((MVal.tail l₁).select (MVal.tail l₂))

/-- `zip`'s unfolding is closed. -/
lemma Term.zipFun_closed {A B} : (Term.zipFun A B).Closed := by
  simp [Term.zipFun, Term.zipBody, Term.letIn, Term.zip, Term.Closed, Term.ClosedAt]

/-- `zip` evaluates to its unfolding, which is a `λ`. -/
lemma Eval.zip {A B ε} : (Term.zip A B, ε) ⇓ (MVal.lam (Term.lam (Term.zipBody A B)), ε) :=
  Eval.fix_lam (by simp [Term.zip, Term.zipBody, Term.letIn, Term.sub, Term.subs])

/-- The body of `zip` at `l₁`, `l₂` allocates a signal with the pair of their heads and
stored tail `zipTail l₁ l₂`. -/
lemma Eval.zipBody {A B l₁ l₂} {s₁ s₂ : Sig} {σ : Store} {Δ} : σ.now.lookup l₁ = some s₁ →
    σ.now.lookup l₂ = some s₂ →
    (((Term.zipBody A B).subs [Term.loc l₁] 1).sub (Term.loc l₂), σ ⧸ Δ) ⇓
      (MVal.loc σ.alloc,
        σ.insert σ.alloc ⟨A ⨂ B, MVal.pair s₁.head s₂.head, false, MVal.zipTail A B l₁ l₂⟩
          σ.alloc_fresh ⧸ Δ) := by
  intro hl₁ hl₂
  have h : ((Term.zipBody A B).subs [Term.loc l₁] 1).sub (Term.loc l₂) =
      Term.app (Term.lam (Term.sig (A ⨂ B) (Term.pair (Term.head (Term.loc l₁)) (Term.head (Term.loc l₂)))
        (Term.appE (Term.appA (Term.delay (Term.var 0)) (Term.delay (Term.zip A B)))
          (Term.select (Term.tail (Term.loc l₁)) (Term.tail (Term.loc l₂)))))) (Term.zipCont l₁ l₂) := by
    simp [Term.zipBody, Term.zipCont, Term.letIn, Term.sub, Term.subs, Term.zip_closed.subs]
  have h' : (Term.sig (A ⨂ B) (Term.pair (Term.head (Term.loc l₁)) (Term.head (Term.loc l₂)))
        (Term.appE (Term.appA (Term.delay (Term.var 0)) (Term.delay (Term.zip A B)))
          (Term.select (Term.tail (Term.loc l₁)) (Term.tail (Term.loc l₂))))).sub (Term.zipCont l₁ l₂) =
      Term.sig (A ⨂ B) (Term.pair (Term.head (Term.loc l₁)) (Term.head (Term.loc l₂)))
        (Term.appE (Term.appA (Term.delay (Term.zipCont l₁ l₂)) (Term.delay (Term.zip A B)))
          (Term.select (Term.tail (Term.loc l₁)) (Term.tail (Term.loc l₂)))) := by
    simp [Term.zipCont, Term.sub, Term.subs, Term.zip_closed.subs]
  rw [h]
  refine .app (.value IsMValue.lam) (.value IsMValue.lam) ?_
  show ((Term.sig (A ⨂ B) (Term.pair (Term.head (Term.loc l₁)) (Term.head (Term.loc l₂)))
        (Term.appE (Term.appA (Term.delay (Term.var 0)) (Term.delay (Term.zip A B)))
          (Term.select (Term.tail (Term.loc l₁)) (Term.tail (Term.loc l₂))))).sub
      (Term.zipCont l₁ l₂), σ ⧸ Δ) ⇓ _
  rw [h']
  exact .sig (.pair (.head (.value IsMValue.loc) hl₁) (.head (.value IsMValue.loc) hl₂))
    (.appE (.appA (.value IsMValue.delay) (.value IsMValue.delay))
      (.select (.tail (.value IsMValue.loc)) (.tail (.value IsMValue.loc))))

/-- `zip`'s unfolding, applied to two signals. -/
lemma Eval.zipFun_app {A B l₁ l₂} {s₁ s₂ : Sig} {σ : Store} {Δ} : σ.now.lookup l₁ = some s₁ →
    σ.now.lookup l₂ = some s₂ →
    (Term.app (Term.app (Term.zipFun A B) (Term.loc l₁)) (Term.loc l₂),
        σ ⧸ Δ) ⇓
      (MVal.loc σ.alloc,
        σ.insert σ.alloc ⟨A ⨂ B, MVal.pair s₁.head s₂.head, false, MVal.zipTail A B l₁ l₂⟩
          σ.alloc_fresh ⧸ Δ) :=
  fun hl₁ hl₂ => .app (.app (.value IsMValue.lam) (.value IsMValue.loc) (.value IsMValue.lam))
    (.value IsMValue.loc) (Eval.zipBody hl₁ hl₂)

/-- `zip l₁ l₂` allocates a signal with the pair of their heads and stored tail `zipTail l₁ l₂`. -/
lemma Eval.zip_app {A B l₁ l₂} {s₁ s₂ : Sig} {σ : Store} {Δ} : σ.now.lookup l₁ = some s₁ →
    σ.now.lookup l₂ = some s₂ →
    (Term.app (Term.app (Term.zip A B) (Term.loc l₁)) (Term.loc l₂), σ ⧸ Δ) ⇓
      (MVal.loc σ.alloc,
        σ.insert σ.alloc ⟨A ⨂ B, MVal.pair s₁.head s₂.head, false, MVal.zipTail A B l₁ l₂⟩
          σ.alloc_fresh ⧸ Δ) :=
  fun hl₁ hl₂ => .app (.app Eval.zip (.value IsMValue.loc) (.value IsMValue.lam))
    (.value IsMValue.loc) (Eval.zipBody hl₁ hl₂)

/-- What `select (tail l₁) (tail l₂)` delivers: one of the signals, or both, in place. -/
lemma Adv.selectTails_inv {l₁ l₂ : Loc} {sv : MVal} {ε ε' : Env} {e} :
    ((MVal.tail l₁).select (MVal.tail l₂), ε) [e]⇘ (sv, ε') →
    ε' = ε ∧ (sv = (MVal.loc l₁).in1.in1 ∨ sv = (MVal.loc l₂).in2.in1 ∨
      sv = ((MVal.loc l₁).pair (MVal.loc l₂)).in2) := by
  generalize E : (MVal.tail l₁).select (MVal.tail l₂) = t
  intro R
  cases R <;> try cases E
  case select1 =>
    rename_i R₁
    injections; rw [← Subtype.ext_iff] at *; subst_eqs
    obtain ⟨rfl, rfl⟩ := Adv.tail_inv R₁
    exact ⟨rfl, .inl rfl⟩
  case select2 =>
    rename_i R₂
    injections; rw [← Subtype.ext_iff] at *; subst_eqs
    obtain ⟨rfl, rfl⟩ := Adv.tail_inv R₂
    exact ⟨rfl, .inr (.inl rfl)⟩
  case select3 =>
    rename_i R₁ R₂
    injections; rw [← Subtype.ext_iff] at *; subst_eqs
    obtain ⟨rfl, rfl⟩ := Adv.tail_inv R₁
    obtain ⟨rfl, rfl⟩ := Adv.tail_inv R₂
    exact ⟨rfl, .inr (.inr rfl)⟩

/-- The step of the stored tail evaluates `zip l₁ l₂` again, whichever signal was delivered. -/
lemma Eval.zipStep_app {A B l₁ l₂} {sv : MVal} {s₁ s₂ : Sig} {σ : Store} {Δ} :
    σ.now.lookup l₁ = some s₁ → σ.now.lookup l₂ = some s₂ →
    (sv = (MVal.loc l₁).in1.in1 ∨ sv = (MVal.loc l₂).in2.in1 ∨
      sv = ((MVal.loc l₁).pair (MVal.loc l₂)).in2) →
    (Term.app (Term.app (Term.zipCont l₁ l₂) (Term.zip A B)) sv.val, σ ⧸ Δ) ⇓
      (MVal.loc σ.alloc,
        σ.insert σ.alloc ⟨A ⨂ B, MVal.pair s₁.head s₂.head, false, MVal.zipTail A B l₁ l₂⟩
          σ.alloc_fresh ⧸ Δ) := by
  intro hl₁ hl₂ hsv
  -- the continuation applied to `zip`: the `case` with `r'` instantiated
  have h₁ : (Term.lam (Term.case (Term.var 0)
      (Term.case (Term.var 0) (Term.app (Term.app (Term.var 3) (Term.var 0)) (Term.loc l₂)) (Term.app (Term.app (Term.var 3) (Term.loc l₁)) (Term.var 0)))
      (Term.app (Term.app (Term.var 2) (Term.pr1 (Term.var 0))) (Term.pr2 (Term.var 0))))).sub (Term.zipFun A B) =
      Term.lam (Term.case (Term.var 0)
        (Term.case (Term.var 0) (Term.app (Term.app (Term.zipFun A B) (Term.var 0)) (Term.loc l₂))
          (Term.app (Term.app (Term.zipFun A B) (Term.loc l₁)) (Term.var 0)))
        (Term.app (Term.app (Term.zipFun A B) (Term.pr1 (Term.var 0))) (Term.pr2 (Term.var 0)))) := by
    simp [Term.sub, Term.subs]
  have R₁ : (Term.app (Term.zipCont l₁ l₂) (Term.zip A B), σ ⧸ Δ) ⇓
      (MVal.lam (Term.case (Term.var 0)
        (Term.case (Term.var 0) (Term.app (Term.app (Term.zipFun A B) (Term.var 0)) (Term.loc l₂))
          (Term.app (Term.app (Term.zipFun A B) (Term.loc l₁)) (Term.var 0)))
        (Term.app (Term.app (Term.zipFun A B) (Term.pr1 (Term.var 0))) (Term.pr2 (Term.var 0)))),
        σ ⧸ Δ) :=
    .app (.value IsMValue.lam) Eval.zip (by
      show ((Term.lam (Term.case (Term.var 0)
        (Term.case (Term.var 0) (Term.app (Term.app (Term.var 3) (Term.var 0)) (Term.loc l₂))
          (Term.app (Term.app (Term.var 3) (Term.loc l₁)) (Term.var 0)))
        (Term.app (Term.app (Term.var 2) (Term.pr1 (Term.var 0))) (Term.pr2 (Term.var 0))))).sub
          (Term.zipFun A B), σ ⧸ Δ) ⇓ _
      rw [h₁]; exact .value IsMValue.lam)
  refine .app R₁ (.value sv.property) ?_
  rcases hsv with rfl | rfl | rfl
  · -- `left l₁`
    have h : (Term.case (Term.var 0)
        (Term.case (Term.var 0) (Term.app (Term.app (Term.zipFun A B) (Term.var 0)) (Term.loc l₂))
          (Term.app (Term.app (Term.zipFun A B) (Term.loc l₁)) (Term.var 0)))
        (Term.app (Term.app (Term.zipFun A B) (Term.pr1 (Term.var 0))) (Term.pr2 (Term.var 0)))).sub
          (MVal.loc l₁).in1.in1.val =
        Term.case (Term.in1 (Term.in1 (Term.loc l₁)))
          (Term.case (Term.var 0) (Term.app (Term.app (Term.zipFun A B) (Term.var 0)) (Term.loc l₂))
            (Term.app (Term.app (Term.zipFun A B) (Term.loc l₁)) (Term.var 0)))
          (Term.app (Term.app (Term.zipFun A B) (Term.pr1 (Term.var 0))) (Term.pr2 (Term.var 0))) := by
      simp [MVal.in1, MVal.loc, Term.sub, Term.subs, Term.zipFun_closed.subs]
    rw [h]
    refine Eval.case_in1_val (IsMValue.in1 IsMValue.loc) ?_
    have h' : (Term.case (Term.var 0) (Term.app (Term.app (Term.zipFun A B) (Term.var 0)) (Term.loc l₂))
          (Term.app (Term.app (Term.zipFun A B) (Term.loc l₁)) (Term.var 0))).sub (Term.in1 (Term.loc l₁)) =
        Term.case (Term.in1 (Term.loc l₁))
          (Term.app (Term.app (Term.zipFun A B) (Term.var 0)) (Term.loc l₂))
          (Term.app (Term.app (Term.zipFun A B) (Term.loc l₁)) (Term.var 0)) := by
      simp [Term.sub, Term.subs, Term.zipFun_closed.subs]
    rw [h']
    refine Eval.case_in1_val IsMValue.loc ?_
    have h'' : (Term.app (Term.app (Term.zipFun A B) (Term.var 0)) (Term.loc l₂)).sub (Term.loc l₁) =
        Term.app (Term.app (Term.zipFun A B) (Term.loc l₁)) (Term.loc l₂) := by
      simp [Term.sub, Term.subs, Term.zipFun_closed.subs]
    rw [h'']
    exact Eval.zipFun_app hl₁ hl₂
  · -- `right l₂`
    have h : (Term.case (Term.var 0)
        (Term.case (Term.var 0) (Term.app (Term.app (Term.zipFun A B) (Term.var 0)) (Term.loc l₂))
          (Term.app (Term.app (Term.zipFun A B) (Term.loc l₁)) (Term.var 0)))
        (Term.app (Term.app (Term.zipFun A B) (Term.pr1 (Term.var 0))) (Term.pr2 (Term.var 0)))).sub
          (MVal.loc l₂).in2.in1.val =
        Term.case (Term.in1 (Term.in2 (Term.loc l₂)))
          (Term.case (Term.var 0) (Term.app (Term.app (Term.zipFun A B) (Term.var 0)) (Term.loc l₂))
            (Term.app (Term.app (Term.zipFun A B) (Term.loc l₁)) (Term.var 0)))
          (Term.app (Term.app (Term.zipFun A B) (Term.pr1 (Term.var 0))) (Term.pr2 (Term.var 0))) := by
      simp [MVal.in1, MVal.in2, MVal.loc, Term.sub, Term.subs, Term.zipFun_closed.subs]
    rw [h]
    refine Eval.case_in1_val (IsMValue.in2 IsMValue.loc) ?_
    have h' : (Term.case (Term.var 0) (Term.app (Term.app (Term.zipFun A B) (Term.var 0)) (Term.loc l₂))
          (Term.app (Term.app (Term.zipFun A B) (Term.loc l₁)) (Term.var 0))).sub (Term.in2 (Term.loc l₂)) =
        Term.case (Term.in2 (Term.loc l₂))
          (Term.app (Term.app (Term.zipFun A B) (Term.var 0)) (Term.loc l₂))
          (Term.app (Term.app (Term.zipFun A B) (Term.loc l₁)) (Term.var 0)) := by
      simp [Term.sub, Term.subs, Term.zipFun_closed.subs]
    rw [h']
    refine Eval.case_in2_val IsMValue.loc ?_
    have h'' : (Term.app (Term.app (Term.zipFun A B) (Term.loc l₁)) (Term.var 0)).sub (Term.loc l₂) =
        Term.app (Term.app (Term.zipFun A B) (Term.loc l₁)) (Term.loc l₂) := by
      simp [Term.sub, Term.subs, Term.zipFun_closed.subs]
    rw [h'']
    exact Eval.zipFun_app hl₁ hl₂
  · -- `both l₁ l₂`
    have h : (Term.case (Term.var 0)
        (Term.case (Term.var 0) (Term.app (Term.app (Term.zipFun A B) (Term.var 0)) (Term.loc l₂))
          (Term.app (Term.app (Term.zipFun A B) (Term.loc l₁)) (Term.var 0)))
        (Term.app (Term.app (Term.zipFun A B) (Term.pr1 (Term.var 0))) (Term.pr2 (Term.var 0)))).sub
          ((MVal.loc l₁).pair (MVal.loc l₂)).in2.val =
        Term.case (Term.in2 (Term.pair (Term.loc l₁) (Term.loc l₂)))
          (Term.case (Term.var 0) (Term.app (Term.app (Term.zipFun A B) (Term.var 0)) (Term.loc l₂))
            (Term.app (Term.app (Term.zipFun A B) (Term.loc l₁)) (Term.var 0)))
          (Term.app (Term.app (Term.zipFun A B) (Term.pr1 (Term.var 0))) (Term.pr2 (Term.var 0))) := by
      simp [MVal.in2, MVal.pair, MVal.loc, Term.sub, Term.subs, Term.zipFun_closed.subs]
    rw [h]
    refine Eval.case_in2_val (IsMValue.pair IsMValue.loc IsMValue.loc) ?_
    have h' : (Term.app (Term.app (Term.zipFun A B) (Term.pr1 (Term.var 0))) (Term.pr2 (Term.var 0))).sub
          (Term.pair (Term.loc l₁) (Term.loc l₂)) =
        Term.app (Term.app (Term.zipFun A B) (Term.pr1 (Term.pair (Term.loc l₁) (Term.loc l₂))))
          (Term.pr2 (Term.pair (Term.loc l₁) (Term.loc l₂))) := by
      simp [Term.sub, Term.subs, Term.zipFun_closed.subs]
    rw [h']
    refine .app (.app (.value IsMValue.lam) (Eval.pr1_val IsMValue.loc IsMValue.loc)
      (.value IsMValue.lam)) (Eval.pr2_val IsMValue.loc IsMValue.loc) ?_
    exact Eval.zipBody hl₁ hl₂

/-- Inversion: `zipTail l₁ l₂` advances by `select (tail l₁) (tail l₂)`, which changes
nothing, and then allocates a signal with the pair of the heads and stored tail `zipTail l₁ l₂`. -/
lemma Adv.zipTail_inv {A B l₁ l₂} {w : MVal} {s₁ s₂ : Sig} {σ : Store} {Δ} {ε' : Env} {e} :
    σ.now.lookup l₁ = some s₁ → σ.now.lookup l₂ = some s₂ →
    (MVal.zipTail A B l₁ l₂, σ ⧸ Δ) [e]⇘ (w, ε') →
    w = MVal.loc σ.alloc ∧
      ε' = σ.insert σ.alloc ⟨A ⨂ B, MVal.pair s₁.head s₂.head, false, MVal.zipTail A B l₁ l₂⟩
        σ.alloc_fresh ⧸ Δ := by
  intro hl₁ hl₂ R
  obtain ⟨sv, ε₁, R₁, R₂⟩ :=
    Adv.appE_inv (t := Term.app (Term.zipCont l₁ l₂) (Term.zip A B))
      (v := (MVal.tail l₁).select (MVal.tail l₂)) R
  obtain ⟨rfl, hsv⟩ := Adv.selectTails_inv R₁
  exact Prod.mk.inj (Eval.determ R₂ (Eval.zipStep_app (A := A) (B := B) hl₁ hl₂ hsv))

@[simp] lemma MVal.zipTail_tickedOn {A B l₁ l₂} {η} {o : Option Event} :
    (MVal.zipTail A B l₁ l₂).tickedOn η o =
      ((MVal.tail l₁).tickedOn η o || (MVal.tail l₂).tickedOn η o) := by
  rw [MVal.zipTail, MVal.tickedOn_appE, MVal.tickedOn_select]

lemma MVal.zipTail_ne_tail {A B l₁ l₂ a} : MVal.zipTail A B l₁ l₂ ≠ MVal.tail a := by
  intro h
  have := congrArg Subtype.val h
  simp [MVal.zipTail, MVal.appE, MVal.tail] at this

namespace Equality

/-- The stored tail `zipTail l₁ l₂`, for `l₁`, `l₂` in the heap. -/
def ZipQ (A B : Typ) (l₁ l₂ : Loc) (η : Heap) (t : MVal) : Prop :=
  l₁ ∈ η ∧ l₂ ∈ η ∧ t = MVal.zipTail A B l₁ l₂

/-- The new head is the pair of the heads of `l₁`, `l₂`. -/
def ZipPay (l₁ l₂ : Loc) (ε : Env) (_ : Event) (a : MVal) (_ : Env) : Prop :=
  ∃ s₁ s₂, ε.now.lookup l₁ = some s₁ ∧ ε.now.lookup l₂ = some s₂ ∧
    a = MVal.pair s₁.head s₂.head

lemma ZipQ.mono {A B l₁ l₂} {η η' : Heap} {t} : (∀ x ∈ η, x ∈ η') →
    ZipQ A B l₁ l₂ η t → ZipQ A B l₁ l₂ η' t :=
  fun h ⟨h₁, h₂, ht⟩ => ⟨h l₁ h₁, h l₂ h₂, ht⟩

lemma ZipQ.ne_tail {A B l₁ l₂} {η : Heap} {t} : ZipQ A B l₁ l₂ η t → ∀ a, t ≠ MVal.tail a :=
  fun ⟨_, _, ht⟩ _ => ht ▸ MVal.zipTail_ne_tail

/-- The tails `zip` builds rebuild themselves, with the pair of the heads. -/
lemma Rebuilds.zip {A B l₁ l₂} : Rebuilds (A ⨂ B) (ZipQ A B l₁ l₂) (ZipPay l₁ l₂) := by
  rintro t ⟨σ, Δ⟩ ε' e w - ⟨h₁, h₂, rfl⟩ R
  obtain ⟨s₁, hs₁⟩ := AList.exists_lookup_of_mem h₁
  obtain ⟨s₂, hs₂⟩ := AList.exists_lookup_of_mem h₂
  obtain ⟨rfl, rfl⟩ := Adv.zipTail_inv hs₁ hs₂ R
  exact ⟨_, σ, _, ⟨s₁, s₂, hs₁, hs₂, rfl⟩, ⟨h₁, h₂, rfl⟩, rfl, rfl⟩

-------------------------------------------
-- The head of a zipped signal, any time  --
-------------------------------------------

/-- `ℓ` holds the pair of the heads of `l₁`, `l₂`, and its updates are built by
`zipTail l₁ l₂`, held by a signal newer than both. -/
def _root_.Heap.ZipHead (η : Heap) (A B : Typ) (l₁ l₂ ℓ : Loc) : Prop :=
  ∃ c s s₁ s₂, η.BuiltBy (A ⨂ B) (ZipQ A B l₁ l₂) ℓ c ∧ η.lookup ℓ = some s ∧
    η.lookup l₁ = some s₁ ∧ η.lookup l₂ = some s₂ ∧ s.head = MVal.pair s₁.head s₂.head

/-- **`ZipHead` survives every tick**, by the machine's own moments (`Heap.BuiltBy.tick`). -/
theorem _root_.Heap.ZipHead.tick {i} {W W' : World} {τ A B l₁ l₂ ℓ} : Tick i W τ W' →
    W.ε₁.now.ZipHead A B l₁ l₂ ℓ → W'.ε₁.now.ZipHead A B l₁ l₂ ℓ := by
  rintro T ⟨c, s, s₁, s₂, H, hℓ, hl₁, hl₂, hhd⟩
  obtain ⟨εP, t, ⟨bl₁, bl₂, rfl⟩, blP, leP, out⟩ :=
    H.tick Rebuilds.zip ZipQ.mono ZipQ.ne_tail T.tick₁ T.valid.1 T.wf.env₁ hℓ
  have le := leP.trans Heap.below_le
  rcases out with ⟨nt, ⟨b, lkℓ, -⟩, H'⟩ |
      ⟨-, -, -, -, σ₁, -, ⟨s₁', s₂', hl₁', hl₂', rfl⟩, -, lkℓ, H'⟩
  · rw [MVal.zipTail_tickedOn, Bool.or_eq_false_iff] at nt
    obtain ⟨b₁, lk₁⟩ := MTick.kept T.tick₁ T.valid.1 hl₁ le (blP l₁ bl₁) nt.1
    obtain ⟨b₂, lk₂⟩ := MTick.kept T.tick₁ T.valid.1 hl₂ le (blP l₂ bl₂) nt.2
    exact ⟨c, _, _, _, H', lkℓ, lk₁, lk₂, hhd⟩
  · exact ⟨σ₁.alloc, _, s₁', s₂', H', lkℓ, AList.le.lookup le hl₁', AList.le.lookup le hl₂', rfl⟩

/-- **Reading a zipped signal is reading both signals**: `λ u . head ℓ` and
`λ u . (head l₂, head m₂)` are related when `ℓ` holds the pair of the heads of `l₁`, `m₁`,
related to `l₂`, `m₂`. -/
theorem VRel.zipHead {A B C : Typ} (hC : C.Closed) {l₁ l₂ m₁ m₂ ℓ} :
    ∀ (i : Nat) {W : World},
      VRel i (.sig A) W (MVal.loc l₁) (MVal.loc l₂) → VRel i (.sig B) W (MVal.loc m₁) (MVal.loc m₂) →
      W.ε₁.now.ZipHead A B l₁ m₁ ℓ →
      VRel i (C ⟶ A ⨂ B) W (MVal.lam (Term.head (Term.loc ℓ)))
        (MVal.lam (Term.pair (Term.head (Term.loc l₂)) (Term.head (Term.loc m₂)))) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ n ih =>
  intro W Vx Vy H
  obtain ⟨-, s, sl₁, sl₂, ⟨sℓ, -, hℓ', hty, -⟩, hℓ, hl₁, hl₂, hhd⟩ := id H
  obtain ⟨l₁', l₂', s₁, s₂, q₁, q₂, -, k₂, -, ty₂, -⟩ := VRel.sig_def.mp Vx
  obtain ⟨m₁', m₂', t₁, t₂, q₁', q₂', -, k₂', -, ty₂', -⟩ := VRel.sig_def.mp Vy
  cases q₁; cases q₂; cases q₁'; cases q₂'
  refine VRel.arr_def.mpr ⟨_, _, rfl, rfl,
    .lam hC (.head (.loc (by simp [Heap.type_lookup, hℓ', hty]))),
    .lam hC (.pair (.head (.loc (by simp [Heap.type_lookup, k₂, ty₂])))
      (.head (.loc (by simp [Heap.type_lookup, k₂', ty₂'])))), ?_, ?_⟩
  · -- applied
    intro j hj W' hle hW' u₁ u₂ _
    show TRel j (A ⨂ B) W' (Term.head (Term.loc ℓ))
      (Term.pair (Term.head (Term.loc l₂)) (Term.head (Term.loc m₂)))
    obtain ⟨a₁, a₂, t₁', t₂', q₁, q₂, k₁', k₂', -, -, hh, -⟩ :=
      VRel.sig_def.mp ((Vx.down hj).mono hle)
    cases q₁; cases q₂
    obtain ⟨b₁, b₂, u₁', u₂', q₁', q₂', k₁'', k₂'', -, -, hh', -⟩ :=
      VRel.sig_def.mp ((Vy.down hj).mono hle)
    cases q₁'; cases q₂'
    rw [AList.le.lookup hle.now₁ hl₁, Option.some.injEq] at k₁'
    rw [AList.le.lookup hle.now₁ hl₂, Option.some.injEq] at k₁''
    subst k₁' k₁''
    refine TRel.intro (W' := W') (.head (.value IsMValue.loc) (AList.le.lookup hle.now₁ hℓ))
      (.pair (.head (.value IsMValue.loc) k₂') (.head (.value IsMValue.loc) k₂''))
      (World.ExtW.refl hW') ?_
    rw [hhd]
    exact VRel.prod_def.mpr ⟨_, _, _, _, rfl, rfl, hh, hh'⟩
  · -- across a tick
    intro j hj τ W' T
    exact ih j hj ((Vx.down (Nat.succ_le_of_lt hj)).sig_tick T).1
      ((Vy.down (Nat.succ_le_of_lt hj)).sig_tick T).1 (Heap.ZipHead.tick T H)

/-- **`zip_head` is valid**: `(λ w . λ u . head w) (zip x y) = λ u . (head x, head y)`,
for variables `x` and `y`. -/
theorem LogEq.zip_head {Δ Γ i A B C n k} : A.Closed → B.Closed → C.Closed → Ctx.Closed Γ →
    Γ ⊢[Δ] Term.var n ⦂ .sig A → Γ ⊢[Δ] Term.var k ⦂ .sig B →
    LogEq Δ Γ i
      (Term.app (Term.lam (Term.lam (Term.head (Term.var 1))))
        (Term.app (Term.app (Term.zip A B) (Term.var n)) (Term.var k)))
      (Term.lam (Term.pair (Term.head (Term.var (n + 1))) (Term.head (Term.var (k + 1)))))
      (C ⟶ A ⨂ B) := by
  intro hA hB hC hΓ Tx Ty
  show LogEq Δ Γ i _
    (Term.lam (Term.pair (Term.head ((Term.var n).shift 0)) (Term.head ((Term.var k).shift 0))))
    (C ⟶ A ⨂ B)
  intro j hj W hW hΔ γ₁ γ₂ Cr
  obtain ⟨l₁, l₂, hx₁, hx₂, Vl⟩ := var_rel_sig Tx hΓ hW hΔ Cr
  obtain ⟨m₁, m₂, hy₁, hy₂, Vm⟩ := var_rel_sig Ty hΓ hW hΔ Cr
  have T := Cr.subsL hΓ hΔ (.app (.app (HasType.zip hA hB) Tx) Ty)
  generalize Term.var n = x at Tx hx₁ hx₂ T ⊢
  generalize Term.var k = y at Ty hy₁ hy₂ T ⊢
  obtain ⟨_, _, s₁, _, ex₁, -, lk₁, -, -, -, -, -⟩ := VRel.sig_def.mp Vl
  cases ex₁
  obtain ⟨_, _, t₁, _, ey₁, -, lk₂, -, -, -, -, -⟩ := VRel.sig_def.mp Vm
  cases ey₁
  simp only [Term.subs, hx₁, hy₁, Term.zip_closed.subs, Term.subs_shift Cr.closedR, hx₂, hy₂,
    Term.shift] at T ⊢
  refine TRel.headFn_alloc hW T (Eval.zip_app lk₁ lk₂) fun W' le lkℓ hσ bel =>
    VRel.zipHead hC j (Vl.mono le) (Vm.mono le) ?_
  -- initially `ℓ` is its own holder
  exact ⟨_, _, s₁, t₁, ⟨_, _, lkℓ, rfl, lkℓ, ⟨bel ▸ AList.mem_of_lookup_eq_some lk₁,
    bel ▸ AList.mem_of_lookup_eq_some lk₂, rfl⟩, .inl rfl⟩, lkℓ, AList.le.lookup hσ lk₁,
    AList.le.lookup hσ lk₂, rfl⟩

end Equality
