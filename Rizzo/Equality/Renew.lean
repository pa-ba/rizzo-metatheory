import Rizzo.Equality.Watch
import Rizzo.Equality.TickWorlds

/-!
Validity of `renew_head`: `(λ w . λ u . head w) (renew x d) = λ u . head x`.

The left allocates the renewed signal `ℓ` alone; no island accounts for it.
Its updates are built by the stored tail `renewTail`, which rebuilds itself
(`Heap.BuiltBy`) with the head of `x`'s signal; so `ℓ` holds that head after each
tick, by the machine's own moments, and nothing has to own the holder.
-/

open Typ Term

--------------------------------------
-- What `renew` evaluates to        --
--------------------------------------

/-- `λ r' u . r' x d`, the step the stored tail of `renew x d` applies to `renew`. -/
def Term.renewStep (x d : Term) : Term := lam (lam (app (app (var 1) x) d))

/-- The body of `renew` (`x` = var 1, `d` = var 0):
`head x :: (delay (λ r' u . r' x d) ⊛ delay renew ⧁ select (tail x) d)`. -/
def Term.renewBody (A : Typ) : Term :=
  sig A (head (var 1)) (appE (appA (delay (lam (lam (app (app (var 1) (var 3)) (var 2)))))
    (delay (Term.renew A))) (select (tail (var 1)) (var 0)))

/-- The stored tail of `renew l dv`: on `select (tail l) dv`, build `renew l dv` again. -/
def MVal.renewTail (A : Typ) (l : Loc) (dv : MVal) : MVal :=
  (MVal.delay (app (Term.renewStep (Term.loc l) dv.val) (Term.renew A))).appE
    ((MVal.tail l).select dv)

/-- `renew`'s unfolding is closed. -/
lemma Term.renewFun_closed {A} : (lam (lam (Term.renewBody A))).Closed := by
  simp [Term.renewBody, Term.renew, Term.Closed, Term.ClosedAt]

/-- `renew` evaluates to its unfolding, which is a `λ`. -/
lemma Eval.renew {A ε} : (Term.renew A, ε) ⇓ (MVal.lam (Term.lam (Term.renewBody A)), ε) :=
  Eval.fix_lam (by simp [Term.renew, Term.renewBody, Term.sub, Term.subs])

/-- The body of `renew` allocates a signal with `l`'s head and stored tail `renewTail l dv`. -/
lemma Eval.renewBody {A l} {dv : MVal} {sl : Sig} {σ : Store} {Δ} : σ.now.lookup l = some sl →
    (((Term.renewBody A).subs [Term.loc l] 1).sub dv.val, σ ⧸ Δ) ⇓
      (MVal.loc σ.alloc,
        σ.insert σ.alloc ⟨A, sl.head, false, MVal.renewTail A l dv⟩ σ.alloc_fresh ⧸ Δ) := by
  intro hl
  have h : ((Term.renewBody A).subs [Term.loc l] 1).sub dv.val =
      Term.sig A (Term.head (Term.loc l))
        (Term.appE (Term.appA (Term.delay (Term.renewStep (Term.loc l) dv.val))
        (Term.delay (Term.renew A))) (Term.select (Term.tail (Term.loc l)) dv.val)) := by
    simp [Term.renewBody, Term.renewStep, Term.sub, Term.subs, Term.renew_closed.subs]
  rw [h]
  exact .sig (.head (.value IsMValue.loc) hl)
    (.appE (.appA (.value IsMValue.delay) (.value IsMValue.delay))
      (.select (.tail (.value IsMValue.loc)) (.value dv.property)))

/-- `renew`'s unfolding, applied to a signal and an event value. -/
lemma Eval.renewFun_app {A l} {dv : MVal} {sl : Sig} {σ : Store} {Δ} : σ.now.lookup l = some sl →
    (Term.app (Term.app (Term.lam (Term.lam (Term.renewBody A))) (Term.loc l)) dv.val, σ ⧸ Δ) ⇓
      (MVal.loc σ.alloc,
        σ.insert σ.alloc ⟨A, sl.head, false, MVal.renewTail A l dv⟩ σ.alloc_fresh ⧸ Δ) :=
  fun hl => .app (.app (.value IsMValue.lam) (.value IsMValue.loc) (.value IsMValue.lam))
    (.value dv.property) (Eval.renewBody hl)

/-- `renew l dv` allocates a signal with `l`'s head and stored tail `renewTail l dv`. -/
lemma Eval.renew_app {A l} {dv : MVal} {sl : Sig} {σ : Store} {Δ} : σ.now.lookup l = some sl →
    (Term.app (Term.app (Term.renew A) (Term.loc l)) dv.val, σ ⧸ Δ) ⇓
      (MVal.loc σ.alloc,
        σ.insert σ.alloc ⟨A, sl.head, false, MVal.renewTail A l dv⟩ σ.alloc_fresh ⧸ Δ) :=
  fun hl => .app (.app Eval.renew (.value IsMValue.loc) (.value IsMValue.lam))
    (.value dv.property) (Eval.renewBody hl)

/-- The step of the stored tail evaluates `renew l dv` again. -/
lemma Eval.renewStep_app {A l} {dv sv : MVal} {sl : Sig} {σ : Store} {Δ} : dv.val.Closed →
    σ.now.lookup l = some sl →
    (Term.app (Term.app (Term.renewStep (Term.loc l) dv.val) (Term.renew A)) sv.val, σ ⧸ Δ) ⇓
      (MVal.loc σ.alloc,
        σ.insert σ.alloc ⟨A, sl.head, false, MVal.renewTail A l dv⟩ σ.alloc_fresh ⧸ Δ) := by
  intro hc hl
  have h₁ : (Term.lam (Term.app (Term.app (var 1) (Term.loc l)) dv.val)).sub
      (Term.lam (Term.lam (Term.renewBody A))) =
      Term.lam (Term.app (Term.app (Term.lam (Term.lam (Term.renewBody A))) (Term.loc l))
        dv.val) := by
    simp [Term.sub, Term.subs, hc.subs]
  have h₂ : (Term.app (Term.app (Term.lam (Term.lam (Term.renewBody A))) (Term.loc l))
      dv.val).sub sv.val =
      Term.app (Term.app (Term.lam (Term.lam (Term.renewBody A))) (Term.loc l)) dv.val := by
    have hb : (Term.app (Term.app (Term.lam (Term.lam (Term.renewBody A))) (Term.loc l))
        dv.val).Closed := by
      have h := Term.renewFun_closed (A := A)
      simp only [Term.Closed, Term.ClosedAt] at h hc ⊢
      exact ⟨⟨h, trivial⟩, hc⟩
    exact hb.subs
  have R₁ : (Term.app (Term.renewStep (Term.loc l) dv.val) (Term.renew A), σ ⧸ Δ) ⇓
      (MVal.lam (Term.app (Term.app (Term.lam (Term.lam (Term.renewBody A))) (Term.loc l)) dv.val),
        σ ⧸ Δ) :=
    .app (.value IsMValue.lam) Eval.renew (h₁ ▸ .value IsMValue.lam)
  refine .app R₁ (.value sv.property) ?_
  rw [h₂]
  exact Eval.renewFun_app hl

/-- Inversion: `renewTail l dv` advances by `select (tail l) dv` and then allocates
a signal with `l`'s head and stored tail `renewTail l dv`. -/
lemma Adv.renewTail_inv {A l} {dv w : MVal} {sl : Sig} (hc : dv.val.Closed) {ε ε' : Env} {e} :
    ε.now.lookup l = some sl →
    (MVal.renewTail A l dv, ε) [e]⇘ (w, ε') →
    ∃ sv σ₁, ((MVal.tail l).select dv, ε) [e]⇘ (sv, σ₁ ⧸ ε'.chans) ∧ w = MVal.loc σ₁.alloc ∧
      ε' = σ₁.insert σ₁.alloc ⟨A, sl.head, false, MVal.renewTail A l dv⟩ σ₁.alloc_fresh ⧸
        ε'.chans := by
  intro hl
  intro R
  obtain ⟨sv, ε₁, R₁, R₂⟩ :=
    Adv.appE_inv (t := Term.app (Term.renewStep (Term.loc l) dv.val) (Term.renew A))
      (v := (MVal.tail l).select dv) R
  obtain ⟨σ₁, Δ₁⟩ := ε₁
  have hl₁ : σ₁.now.lookup l = some sl := AList.le.lookup R₁.incr.store.now hl
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Eval.determ R₂ (Eval.renewStep_app (A := A) (sv := sv) (Δ := Δ₁) hc hl₁))
  exact ⟨sv, σ₁, R₁, rfl, rfl⟩

@[simp] lemma MVal.renewTail_tickedOn {A l} {dv : MVal} {η} {o : Option Event} :
    (MVal.renewTail A l dv).tickedOn η o = ((MVal.tail l).tickedOn η o || dv.tickedOn η o) := by
  rw [MVal.renewTail, MVal.tickedOn_appE, MVal.tickedOn_select]

lemma MVal.renewTail_ne_tail {A l a} {dv : MVal} : MVal.renewTail A l dv ≠ MVal.tail a := by
  intro h
  have := congrArg Subtype.val h
  simp [MVal.renewTail, MVal.appE, MVal.tail] at this

namespace Equality

/-- The stored tail `renewTail l dv`, for `l` in the heap. -/
def RenewQ (A : Typ) (l : Loc) (dv : MVal) (η : Heap) (t : MVal) : Prop :=
  l ∈ η ∧ t = MVal.renewTail A l dv

/-- The new head is `l`'s head. -/
def RenewPay (l : Loc) (ε : Env) (_ : Event) (a : MVal) (_ : Env) : Prop :=
  ∃ s, ε.now.lookup l = some s ∧ a = s.head

lemma RenewQ.mono {A l dv} {η η' : Heap} {t} : (∀ x ∈ η, x ∈ η') →
    RenewQ A l dv η t → RenewQ A l dv η' t :=
  fun h ⟨hl, ht⟩ => ⟨h l hl, ht⟩

lemma RenewQ.ne_tail {A l dv} {η : Heap} {t} : RenewQ A l dv η t → ∀ a, t ≠ MVal.tail a :=
  fun ⟨_, ht⟩ _ => ht ▸ MVal.renewTail_ne_tail

/-- The tails `renew` builds rebuild themselves, with `l`'s head. -/
lemma Rebuilds.renew {A l} {dv : MVal} (hd : dv.val.Closed) :
    Rebuilds A (RenewQ A l dv) (RenewPay l) := by
  rintro t ε ε' e w - ⟨hl, rfl⟩ R
  obtain ⟨s, hs⟩ := AList.exists_lookup_of_mem hl
  obtain ⟨_, σ₁, R₁, rfl, hε⟩ := Adv.renewTail_inv hd hs R
  exact ⟨s.head, σ₁, _, ⟨s, hs, rfl⟩, ⟨AList.le.mem R₁.incr.store.now hl, rfl⟩, rfl, hε⟩

-------------------------------------------
-- The head of a renewed signal, any time --
-------------------------------------------

/-- `ℓ` holds the head of `l`, and its updates are built by `renewTail l dv`, held by a
signal newer than `l`. -/
def _root_.Heap.RenewHead (η : Heap) (A : Typ) (l : Loc) (dv : MVal) (ℓ : Loc) : Prop :=
  ∃ c s sl, η.BuiltBy A (RenewQ A l dv) ℓ c ∧ η.lookup ℓ = some s ∧ η.lookup l = some sl ∧
    s.head = sl.head

/-- **`RenewHead` survives every tick**, by the machine's own moments (`Heap.BuiltBy.tick`). -/
theorem _root_.Heap.RenewHead.tick {i} {W W' : World} {τ A l ℓ} {dv : MVal} : Tick i W τ W' →
    dv.val.Closed → W.ε₁.now.RenewHead A l dv ℓ → W'.ε₁.now.RenewHead A l dv ℓ := by
  rintro T hd ⟨c, s, sl, H, hℓ, hl, hhd⟩
  obtain ⟨εP, t, ⟨bl, rfl⟩, blP, leP, out⟩ :=
    H.tick (Rebuilds.renew hd) RenewQ.mono RenewQ.ne_tail T.tick₁ T.valid.1 T.wf.env₁ hℓ
  rcases out with ⟨nt, ⟨b, lkℓ, -⟩, H'⟩ | ⟨-, -, -, -, σ₁, -, ⟨sl', hl', rfl⟩, -, lkℓ, H'⟩
  · rw [MVal.renewTail_tickedOn, Bool.or_eq_false_iff] at nt
    obtain ⟨b', lkl⟩ :=
      MTick.kept T.tick₁ T.valid.1 hl (leP.trans Heap.below_le) (blP l bl) nt.1
    exact ⟨c, _, _, H', lkℓ, lkl, hhd⟩
  · exact ⟨σ₁.alloc, _, sl', H', lkℓ, AList.le.lookup (leP.trans Heap.below_le) hl', rfl⟩

/-- **Reading a renewed signal is reading its signal**: `λ u . head ℓ` and
`λ u . head l₂` are related when `ℓ` holds the head of `l₁`, related to `l₂`. -/
theorem VRel.renewHead {A C : Typ} (hC : C.Closed) {l₁ l₂ ℓ} {dv : MVal} : dv.val.Closed →
    ∀ (i : Nat) {W : World},
      VRel i (.sig A) W (MVal.loc l₁) (MVal.loc l₂) → W.ε₁.now.RenewHead A l₁ dv ℓ →
      VRel i (C ⟶ A) W (MVal.lam (Term.head (Term.loc ℓ)))
        (MVal.lam (Term.head (Term.loc l₂))) := by
  intro hd i
  induction i using Nat.strong_induction_on with
  | _ n ih =>
  intro W Vx H
  obtain ⟨-, s, sl, ⟨sℓ, -, hℓ', hty, -⟩, hℓ, hl, hhd⟩ := id H
  obtain ⟨m₁, m₂, s₁, s₂, q₁, q₂, -, k₂, -, ty₂, -⟩ := VRel.sig_def.mp Vx
  cases q₁; cases q₂
  refine VRel.arr_def.mpr ⟨_, _, rfl, rfl,
    .lam hC (.head (.loc (by simp [Heap.type_lookup, hℓ', hty]))),
    .lam hC (.head (.loc (by simp [Heap.type_lookup, k₂, ty₂]))), ?_, ?_⟩
  · -- applied
    intro j hj W' hle hW' u₁ u₂ _
    show TRel j A W' (Term.head (Term.loc ℓ)) (Term.head (Term.loc l₂))
    obtain ⟨m₁, m₂, t₁, t₂, q₁, q₂, k₁', k₂', -, -, hh, -⟩ :=
      VRel.sig_def.mp ((Vx.down hj).mono hle)
    cases q₁; cases q₂
    rw [AList.le.lookup hle.now₁ hl, Option.some.injEq] at k₁'
    subst k₁'
    exact TRel.intro (W' := W') (.head (.value IsMValue.loc) (AList.le.lookup hle.now₁ hℓ))
      (.head (.value IsMValue.loc) k₂') (World.ExtW.refl hW') (by rw [hhd]; exact hh)
  · -- across a tick
    intro j hj τ W' T
    exact ih j hj ((Vx.down (Nat.succ_le_of_lt hj)).sig_tick T).1 (Heap.RenewHead.tick T hd H)

/-- **`(λ w . λ u . head w) t` against `λ u . r`**, where `t` allocates a signal `ℓ` on
the left alone: related when `λ u . head ℓ` and `λ u . r` are, after the allocation. -/
lemma TRel.headFn_alloc {j C X W} {t r : Term} {sg : Sig} : W.Wf j → ⊢{W.ε₁} t ⦂ .sig X →
    (t, W.ε₁) ⇓ (MVal.loc W.σ₁.alloc, W.σ₁.insert W.σ₁.alloc sg W.σ₁.alloc_fresh ⧸ W.Δ₁) →
    (∀ W', W.le W' → W'.ε₁.now.lookup W.σ₁.alloc = some sg → W.σ₁.now.le W'.ε₁.now →
      W'.ε₁.now.below W.σ₁.alloc = W.σ₁.now →
      VRel j (C ⟶ X) W' (MVal.lam (Term.head (Term.loc W.σ₁.alloc))) (MVal.lam r)) →
    TRel j (C ⟶ X) W (Term.app (Term.lam (Term.lam (Term.head (Term.var 1)))) t) (Term.lam r) := by
  intro hW T R K
  have X := World.Ext.onlyL hW T R
  have fr := Store.alloc_fresh W.σ₁
  refine TRel.intro (W' := W.onlyL _) ?_ (.value IsMValue.lam) X (K _ X.toLe
    (Store.lookup_insert _ _ _ fr) (Store.le.insert _ _ _ fr).now (Store.insert_now_below (p := fr)))
  exact .app (.value IsMValue.lam) R (.value IsMValue.lam)

/-- **`renew_head` is valid**: `(λ w . λ u . head w) (renew x d) = λ u . head x`,
for variables `x` and `d`. -/
theorem LogEq.renew_head {Δ Γ i A B C n k} : A.Closed → B.Closed → C.Closed → Ctx.Closed Γ →
    Γ ⊢[Δ] Term.var n ⦂ .sig A → Γ ⊢[Δ] Term.var k ⦂ Ⓔ B →
    LogEq Δ Γ i
      (Term.app (Term.lam (Term.lam (Term.head (Term.var 1))))
        (Term.app (Term.app (Term.renew A) (Term.var n)) (Term.var k)))
      (Term.lam (Term.head (Term.var (n + 1)))) (C ⟶ A) := by
  intro hA hB hC hΓ Tx Td
  show LogEq Δ Γ i _ (Term.lam (Term.head ((Term.var n).shift 0))) (C ⟶ A)
  intro j hj W hW hΔ γ₁ γ₂ Cr
  obtain ⟨l₁, l₂, hx₁, hx₂, Vl⟩ := var_rel_sig Tx hΓ hW hΔ Cr
  obtain ⟨pd₁, pd₂, Vd⟩ := var_rel Td hΓ hW hΔ Cr
  have T := Cr.subsL hΓ hΔ (.app (.app (HasType.renew hA hB) Tx) Td)
  generalize Term.var n = x at Tx hx₁ hx₂ T ⊢
  generalize Term.var k = d at Td pd₁ pd₂ Vd T ⊢
  obtain ⟨_, _, s₁, _, ex₁, -, lk₁, -, -, -, -, -⟩ := VRel.sig_def.mp Vl
  cases ex₁
  simp only [Term.subs, hx₁, Term.renew_closed.subs, Term.subs_shift Cr.closedR, hx₂,
    Term.shift] at T ⊢
  refine TRel.headFn_alloc hW T (Eval.renew_app (dv := ⟨d.subs γ₁ 0, pd₁⟩) lk₁)
    fun W' le lkℓ hσ bel => VRel.renewHead hC Vd.closedL j (Vl.mono le) ?_
  -- initially `ℓ` is its own holder
  exact ⟨_, _, s₁, ⟨_, _, lkℓ, rfl, lkℓ, ⟨bel ▸ AList.mem_of_lookup_eq_some lk₁, rfl⟩, .inl rfl⟩,
    lkℓ, AList.le.lookup hσ lk₁, rfl⟩

end Equality
