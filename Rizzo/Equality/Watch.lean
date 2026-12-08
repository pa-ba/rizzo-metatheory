import Rizzo.Equality.Laws
import Rizzo.Equality.Moments

/-!
The rules `tail_self` and `watch_head`, the lemma behind the rule `watch_join`, and what the
machine does at `mkSig`.

In `watch_join` each side's signal is its machine's own (allocated by one side, in no
island); the proof follows it through the ticks by what the machine does
(`Heap.BuiltBy.tick`): the holder of `mkSig d` is processed after the watched signal.
-/

open Typ Term

--------------------------------------------------------------
-- The signal of the mapped updates, as the lemmas state it --
--------------------------------------------------------------

/-- `λ y . case head y of just a . just (f a) | nothing . nothing`: the head of a
watched signal mapped by `f`. -/
def Term.fmapHead (f : Term) : Term :=
  lam (case (head x₀) (in1 (app ((f.shift 0).shift 0) x₀)) (in2 unit))

lemma HasType.fmapHead {H Δ Γ A B f} : A.Closed → B.Closed → Γ ⊢[Δ, H] f ⦂ A ⟶ B →
    Γ ⊢[Δ, H] Term.fmapHead f ⦂ (.sig (A ⨁ 𝟭)) ⟶ B ⨁ 𝟭 :=
  fun hA hB Tf => .lam (.sig (.sum hA .unit)) (.case hA .unit (.head (.var rfl))
    (.in1 .unit (.app Tf.shift0.shift0 (.var rfl))) (.in2 hB .unit))

/-- `λ y . case head y of just m . m | nothing . nothing`: the head of a watched signal
flattened. -/
def Term.joinH : Term := lam (case (head x₀) x₀ (in2 unit))

lemma HasType.joinH {H Δ Γ B} : B.Closed →
    Γ ⊢[Δ, H] Term.joinH ⦂ (.sig ((B ⨁ 𝟭) ⨁ 𝟭)) ⟶ B ⨁ 𝟭 :=
  fun hB => .lam (.sig (.sum (.sum hB .unit) .unit)) (.case (.sum hB .unit) .unit (.head (.var rfl))
    (.var rfl) (.in2 hB .unit))

--------------------------------------
-- What `mkSig` evaluates to        --
--------------------------------------

/-- The body of `mkSig`'s unfolding: `delay (λ r' a . a :: r' da) ⊛ delay mkSig ⧁ da`. -/
def Term.mkSigFunBody (A : Typ) : Term :=
  Term.appE (Term.appA (Term.delay (Term.lam (Term.lam (Term.sig A x₀ (Term.app x₁ x₂)))))
    (Term.delay (Term.mkSig A))) x₀

/-- `mkSig`, unfolded once: the `λ` that `mkSig` evaluates to. -/
def Term.mkSigFun (A : Typ) : Term := Term.lam (Term.mkSigFunBody A)

/-- The step `mkSig ev` takes when `ev` fires: `λ r' a . a :: r' ev`. -/
def Term.mkSigStep (A : Typ) (ev : Term) : Term :=
  Term.lam (Term.lam (Term.sig A x₀ (Term.app x₁ ev)))

/-- What `mkSig ev` evaluates to: the stored tail of every signal it builds, rebuilt
identical at each firing. -/
def MVal.mkSig (A : Typ) (ev : MVal) : MVal :=
  (MVal.delay (Term.app (Term.mkSigStep A ev.val) (Term.mkSig A))).appE ev

lemma Term.mkSigFun_closed {A} : (Term.mkSigFun A).Closed := by
  simp [Term.mkSigFun, Term.mkSigFunBody, Term.mkSig, Term.ClosedAt]

lemma Eval.mkSig {A ε} : (Term.mkSig A, ε) ⇓ (MVal.lam (Term.mkSigFunBody A), ε) :=
  Eval.fix_lam (by simp [Term.mkSig, Term.mkSigFunBody, Term.sub, Term.subs])

lemma Eval.mkSigFunBody {A} {ev : MVal} {ε} :
    ((Term.mkSigFunBody A).sub ev.val, ε) ⇓ (MVal.mkSig A ev, ε) := by
  have hs : (Term.mkSigFunBody A).sub ev.val = Term.appE (Term.appA
      (Term.delay (Term.mkSigStep A ev.val)) (Term.delay (Term.mkSig A))) ev.val := by
    simp [Term.mkSigFunBody, Term.sub, Term.subs, Term.mkSigStep, Term.mkSig_closed.subs]
  rw [hs]
  exact .appE (.appA (.value IsMValue.delay) (.value IsMValue.delay)) (.value ev.property)

lemma Eval.mkSig_app {A} {ev : MVal} {ε} :
    (Term.app (Term.mkSig A) ev.val, ε) ⇓ (MVal.mkSig A ev, ε) :=
  .app Eval.mkSig (.value ev.property) Eval.mkSigFunBody

/-- The step of `mkSig ev` builds a signal with stored tail `MVal.mkSig A ev`. -/
lemma Eval.mkSigStep {A} {ev a : MVal} (hc : ev.val.Closed) {σ : Store} {Δ} :
    (Term.app (Term.app (Term.mkSigStep A ev.val) (Term.mkSig A)) a.val, σ ⧸ Δ) ⇓
      (MVal.loc σ.alloc, σ.insert σ.alloc ⟨A, a, false, MVal.mkSig A ev⟩ σ.alloc_fresh ⧸ Δ) := by
  have h₁ : (Term.lam (Term.sig A x₀ (Term.app x₁ ev.val))).sub (Term.mkSigFun A) =
      Term.lam (Term.sig A x₀ (Term.app (Term.mkSigFun A) ev.val)) := by
    simp [Term.sub, Term.subs, hc.subs]
  have h₂ : (Term.sig A x₀ (Term.app (Term.mkSigFun A) ev.val)).sub a.val =
      Term.sig A a.val (Term.app (Term.mkSigFun A) ev.val) := by
    simp [Term.sub, Term.subs, hc.subs, Term.mkSigFun_closed.subs]
  have R₁ : (Term.app (Term.mkSigStep A ev.val) (Term.mkSig A), σ ⧸ Δ) ⇓
      (MVal.lam (Term.sig A x₀ (Term.app (Term.mkSigFun A) ev.val)), σ ⧸ Δ) :=
    .app (.value IsMValue.lam) Eval.mkSig (h₁ ▸ .value IsMValue.lam)
  refine .app R₁ (.value a.property) ?_
  rw [h₂]
  exact .sig (.value a.property) (.app (.value IsMValue.lam) (.value ev.property) Eval.mkSigFunBody)

lemma Adv.mkSig_inv {A} {ev w : MVal} (hc : ev.val.Closed) {ε ε' : Env} {e} :
    (MVal.mkSig A ev, ε) [e]⇘ (w, ε') →
    ∃ a σ₁, (ev, ε) [e]⇘ (a, σ₁ ⧸ ε'.chans) ∧ w = MVal.loc σ₁.alloc ∧
      ε' = σ₁.insert σ₁.alloc ⟨A, a, false, MVal.mkSig A ev⟩ σ₁.alloc_fresh ⧸ ε'.chans := by
  intro R
  obtain ⟨a, ε₁, R₁, R₂⟩ :=
    Adv.appE_inv (t := Term.app (Term.mkSigStep A ev.val) (Term.mkSig A)) (v := ev) R
  obtain ⟨σ₁, Δ₁⟩ := ε₁
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Eval.determ R₂ (Eval.mkSigStep (a := a) hc))
  exact ⟨a, σ₁, R₁, rfl, rfl⟩

@[simp] lemma MVal.mkSig_ticked {A} {ev : MVal} {η κ} :
    (MVal.mkSig A ev).ticked η κ = ev.ticked η κ := by
  simp [MVal.mkSig]

@[simp] lemma MVal.mkSig_tickedOn {A} {ev : MVal} {η} {o : Option Event} :
    (MVal.mkSig A ev).tickedOn η o = ev.tickedOn η o :=
  MVal.tickedOn_appE

lemma MVal.mkSig_ne_tail {A} {ev : MVal} {a} : MVal.mkSig A ev ≠ MVal.tail a := by
  intro h
  have := congrArg Subtype.val h
  simp [MVal.mkSig, MVal.appE, MVal.tail] at this


---------------------------------------------
-- The `Ⓔ`-values of the rules for `watch` --
---------------------------------------------

/-- `delay h ⧁ tail l` fires as `h l`, when `l` is updated. -/
lemma Adv.appE_tail_inv {h l} {v : MVal} {ε ε' e} :
    ((MVal.delay h).appE (MVal.tail l), ε) [e]⇘ (v, ε') →
      (Term.app h (Term.loc l), ε) ⇓ (v, ε') := by
  intro R
  obtain ⟨v', ε₁, R₁, R₂⟩ := Adv.appE_inv R
  obtain ⟨rfl, rfl⟩ := Adv.tail_inv R₁
  exact R₂

lemma MVal.appE_tail_tickedOn {h l} {t : Sig} {η : Heap} (hl : η.lookup l = some t)
    (o : Option Event) : ((MVal.delay h).appE (MVal.tail l)).tickedOn η o = t.tickedOn o := by
  rw [MVal.tickedOn_appE, MVal.tail_tickedOn hl]

/-- `λ y . join (head y)` at a signal whose head is `in1 k`: `k`. -/
lemma Eval.joinH_in1 {l} {t : Sig} {k : MVal} {ε : Env} :
    ε.now.lookup l = some t → t.head = k.in1 →
    (Term.app Term.joinH (Term.loc l), ε) ⇓ (k, ε) := by
  intro hl hh
  refine .app (.value IsMValue.lam) (.value IsMValue.loc) ?_
  have hs : (Term.case (Term.head x₀) x₀ (Term.in2 Term.unit)).sub (Term.loc l) =
      Term.case (Term.head (Term.loc l)) x₀ (Term.in2 Term.unit) := by simp [Term.sub, Term.subs]
  rw [hs]
  refine .case1 (u := k) ?_ (by simpa [Term.sub, Term.subs] using Eval.value k.property)
  have h := Eval.head (ε := ε) (.value IsMValue.loc) hl
  rwa [hh] at h

/-- `λ y . case (head y) t (in2 unit)` at a signal whose head is absent: absent. -/
lemma Eval.caseHead_in2 {t l} {s : Sig} {u : MVal} {ε : Env} :
    ε.now.lookup l = some s → s.head = u.in2 →
    (Term.app (Term.lam (Term.case (Term.head x₀) t (Term.in2 Term.unit))) (Term.loc l), ε) ⇓
      (MVal.in2 MVal.unit, ε) := by
  intro hl hh
  refine Eval.app_lam_val IsMValue.loc ?_
  simp only [Term.sub, Term.subs]
  have h := Eval.head (ε := ε) (.value IsMValue.loc) hl
  rw [hh] at h
  exact .case2 h (by simpa [Term.sub, Term.subs, MVal.in2, MVal.unit] using Eval.value (ε := ε) (IsMValue.in2 IsMValue.unit))

lemma Eval.joinH_in2 {l} {t : Sig} {u : MVal} {ε : Env} :
    ε.now.lookup l = some t → t.head = u.in2 →
    (Term.app Term.joinH (Term.loc l), ε) ⇓ (MVal.in2 MVal.unit, ε) :=
  Eval.caseHead_in2

/-- `delay (λ y . join (head y)) ⧁ tail l`. -/
def MVal.joinTail (l : Loc) : MVal := (MVal.delay Term.joinH).appE (MVal.tail l)

lemma Term.fmapHead_subs {f : Term} {γ : List Term} : (∀ v ∈ γ, v.Closed) →
    (Term.fmapHead f).subs γ 0 = Term.fmapHead (f.subs γ 0) := by
  intro hγ
  have h : ((f.shift 0).shift 0).subs γ 2 = ((f.subs γ 0).shift 0).shift 0 := by
    rw [Term.subs_shift_le hγ (c := 0) (m := 1) (Nat.zero_le _), Term.subs_shift hγ]
  simp [Term.fmapHead, Term.subs, h]

/-- `λ y . fmap f (head y)` at a signal whose head is `in1 a`: `in1 (f a)`. -/
lemma Eval.fmapHead_in1 {f : Term} {l} {t : Sig} {a c : MVal} {ε ε' : Env} : f.Closed →
    ε.now.lookup l = some t → t.head = a.in1 → (Term.app f a.val, ε) ⇓ (c, ε') →
    (Term.app (Term.fmapHead f) (Term.loc l), ε) ⇓ (c.in1, ε') := by
  intro hf
  intro hl hh R
  refine .app (.value IsMValue.lam) (.value IsMValue.loc) ?_
  have hs : (Term.case (Term.head x₀) (Term.in1 (Term.app ((f.shift 0).shift 0) x₀))
      (Term.in2 Term.unit)).sub (Term.loc l) = Term.case (Term.head (Term.loc l))
      (Term.in1 (Term.app ((f.shift 0).shift 0) x₀)) (Term.in2 Term.unit) := by
    simp [Term.sub, Term.subs, hf.shift, hf.subs]
  rw [hs]
  have h := Eval.head (ε := ε) (.value IsMValue.loc) hl
  rw [hh] at h
  refine .case1 h ?_
  have hs' : (Term.in1 (Term.app ((f.shift 0).shift 0) x₀)).sub a.val =
      Term.in1 (Term.app f a.val) := by
    simp [Term.sub, Term.subs, hf.shift, hf.subs]
  rw [hs']
  exact .in1 R

lemma Eval.fmapHead_in2 {f l} {t : Sig} {u : MVal} {ε : Env} :
    ε.now.lookup l = some t → t.head = u.in2 →
    (Term.app (Term.fmapHead f) (Term.loc l), ε) ⇓ (MVal.in2 MVal.unit, ε) :=
  Eval.caseHead_in2

/-- `delay (λ y . fmap f (head y)) ⧁ tail l`. -/
def MVal.fmapTail (f : Term) (l : Loc) : MVal := (MVal.delay (Term.fmapHead f)).appE (MVal.tail l)

lemma Term.fmapHead_closed {f : Term} : f.Closed → (Term.fmapHead f).Closed := by
  intro hf
  simp [Term.fmapHead, Term.ClosedAt, hf.shift, hf.mono (Nat.zero_le 2)]

lemma MVal.fmapTail_closed {f : Term} {l} : f.Closed → (MVal.fmapTail f l).val.Closed := by
  intro hf
  simp [MVal.fmapTail, MVal.delay, MVal.appE, MVal.tail, Term.ClosedAt, Term.fmapHead_closed hf]

lemma Term.joinH_closed : Term.joinH.Closed := by
  simp [Term.joinH, Term.ClosedAt]

----------------------------------------------------------
-- Signals built by a self-rebuilding tail, as `mkSig`  --
----------------------------------------------------------

/-- The updates of `m` are built by a stored tail of the family `Q` (indexed by the heap it
refers into) held by `c`: either `c = m`, or (after an update) `m`'s stored tail is
`tail c`. -/
def Heap.BuiltBy (η : Heap) (A : Typ) (Q : Heap → MVal → Prop) (m c : Loc) : Prop :=
  ∃ s sc, η.lookup m = some s ∧ s.type = A ∧ η.lookup c = some sc ∧ Q (η.below c) sc.tail ∧
    (c = m ∨ s.tail = MVal.tail c)

lemma Heap.BuiltBy.lookup {η : Heap} {A Q m c} :
    η.BuiltBy A Q m c → ∃ s, η.lookup m = some s ∧ s.type = A :=
  fun ⟨s, _, hm, hty, _⟩ => ⟨s, hm, hty⟩

namespace Equality

/-- **A family of stored tails that rebuild themselves**: a tail of the family, fired in a
well-typed environment it refers into, delivers a fresh signal with flag `false` and a stored
tail of the family again, referring into the store before the allocation; `Pay` says how the
new head came about, and in which environment. -/
def Rebuilds (A : Typ) (Q : Heap → MVal → Prop) (Pay : Env → Event → MVal → Env → Prop) :
    Prop :=
  ∀ {t : MVal} {ε ε' : Env} {e : Event} {w : MVal}, (⊢[ε.chans] ε.now ⦂now) → Q ε.now t →
    (t, ε) [e]⇘ (w, ε') →
    ∃ (a : MVal) (σ₁ : Store) (t' : MVal), Pay ε e a (σ₁ ⧸ ε'.chans) ∧ Q σ₁.now t' ∧
      w = MVal.loc σ₁.alloc ∧ ε' = σ₁.insert σ₁.alloc ⟨A, a, false, t'⟩ σ₁.alloc_fresh ⧸ ε'.chans

/-- **A tick at a signal `c` holding a self-rebuilding tail**, for `m` reaching `c`, seen
past `c`: if the tail has not ticked at the moment of `c`, `m` and `c` keep their contents up
to flags; if it has, `c` built a new signal and `m` holds its head, with that signal's tail. -/
theorem Past.builtBy {ε P : Env} {o : Option Event} {mo ad : Loc → Env} {A} {Q} {Pay} {m c}
    {s sc : Sig} (hQ : Rebuilds A Q Pay) (hQt : ∀ {η t}, Q η t → ∀ a, t ≠ MVal.tail a)
    (T : MTick ε o P) (hP : ∀ x ∈ ε.now, x ∈ P.now) (pc : Past ε o mo ad c P)
    (hE : ⊢[(mo c).chans] (mo c).now ⦂now) (hQc : Q (mo c).now sc.tail)
    (hm : ε.now.lookup m = some s) (hc : ε.now.lookup c = some sc)
    (hr : ε.now.Reaches (MVal.tail m) (MVal.tail c)) :
    (sc.tail.tickedOn (mo c).now o = false →
      (∃ b, P.now.lookup m = some { s with ticked := b } ∧
        ({ s with ticked := b } : Sig).tickedOn o = false) ∧
      (∃ b, P.now.lookup c = some { sc with ticked := b }) ∧
      P.now.Reaches (MVal.tail m) (MVal.tail c)) ∧
    (∀ e, o = some e → sc.tail.ticked (mo c).now e.chan = true →
      ∃ a σ t', Pay (mo c) e a (σ ⧸ (ad c).chans) ∧ Q σ.now t' ∧
        σ.alloc ∈ (ad c).now ∧ σ.now.le (ad c).now ∧ σ.now.le (P.now.below σ.alloc) ∧
        P.now.lookup m = some ⟨A, a, true, MVal.tail σ.alloc⟩ ∧
        P.now.lookup σ.alloc = some ⟨A, a, false, t'⟩ ∧
        P.now.Reaches (MVal.tail m) (MVal.tail σ.alloc)) := by
  have flc : (MVal.tail c).tickedOn P.now o = sc.tail.tickedOn (mo c).now o := pc.flag hc
  obtain ⟨rag, rnt, rtk⟩ := MTick.reaches T hP hm (mem_now_of_lookup hc) hr
  refine ⟨fun hf => ?_, fun e he ht => ?_⟩
  · obtain ⟨⟨b, lkm⟩, hr'⟩ := rnt (rag.trans (flc.trans hf))
    obtain ⟨b', lkc⟩ := pc.kept hc hf
    exact ⟨⟨b, lkm, (MVal.tail_tickedOn lkm o).symm.trans (rag.trans (flc.trans hf))⟩,
      ⟨b', lkc⟩, hr'⟩
  · subst he
    obtain ⟨l', s', Ac, Ll', lkc⟩ := pc.upd hc rfl ht
    obtain ⟨a, σ, t', pay, Qt', hl', hA⟩ := hQ hE hQc Ac
    obtain rfl : l' = σ.alloc := by
      have := congrArg Subtype.val hl'
      simpa [MVal.loc] using this
    have hnow : (ad c).now = (σ.insert σ.alloc ⟨A, a, false, t'⟩ σ.alloc_fresh).now :=
      congrArg Env.now hA
    have LA : (ad c).now.lookup σ.alloc = some ⟨A, a, false, t'⟩ := by
      rw [hnow]; exact Store.lookup_insert _ _ _ (Store.alloc_fresh _)
    rw [LA, Option.some.injEq] at Ll'
    subst Ll'
    have hAP : (ad c).now.le P.now := pc.now.trans Heap.below_le
    have lkcP : P.now.lookup c = some ⟨A, a, true, MVal.tail σ.alloc⟩ := by
      rw [lkc]
      simp only [Sig.tickAt]
      rw [Heap.tailOf_of_not_tail LA (fun ⟨_, hx⟩ => hQt Qt' _ hx)]
    obtain ⟨C, lkm, lkcC, -, -⟩ := rtk (rag.trans (flc.trans ht))
    rw [lkcP, Option.some.injEq] at lkcC
    subst lkcC
    have e : (ad c).now.below σ.alloc = σ.now := by
      rw [hnow]; exact Heap.below_cons (p := Store.alloc_not_mem_now _)
    refine ⟨a, σ, t', pay, Qt', AList.mem_of_lookup_eq_some LA,
      by rw [hnow]; exact (Store.le.insert _ _ _ (Store.alloc_fresh _)).now,
      e ▸ Heap.below_mono hAP, lkm, AList.le.lookup hAP LA, .step lkm rfl (.refl _)⟩

/-- **One machine's tick at a signal whose updates a self-rebuilding tail builds**, at the
moment of the holder `c`: either the tail has not ticked and `m` keeps its contents (up to its
flag), or `m` holds the new head, flag set, and `BuiltBy` holds for the new holder. -/
theorem _root_.Heap.BuiltBy.tick {ε ε' : Env} {o : Option Event} {m c A} {s : Sig} {Q} {Pay}
    (hQ : Rebuilds A Q Pay) (hQm : ∀ {η η' : Heap} {t}, (∀ l ∈ η, l ∈ η') → Q η t → Q η' t)
    (hQt : ∀ {η t}, Q η t → ∀ a, t ≠ MVal.tail a) :
    MTick ε o ε' → (∀ l ∈ ε.now, l ∈ ε'.now) → ⊢ ε' ⦂Env → ε.now.BuiltBy A Q m c →
    ε.now.lookup m = some s →
    ∃ (εP : Env) (t : MVal), Q (ε.now.below c) t ∧ (∀ l ∈ ε.now.below c, l ∈ εP.now) ∧
      εP.now.le (ε'.now.below c) ∧
      ((t.tickedOn εP.now o = false ∧
          (∃ b, ε'.now.lookup m = some { s with ticked := b } ∧
            ({ s with ticked := b } : Sig).tickedOn o = false) ∧
          ε'.now.BuiltBy A Q m c) ∨
       (∃ e, o = some e ∧ t.ticked εP.now e.chan = true ∧
          ∃ (a : MVal) (σ₁ : Store) (Δ₁ : ChanCtx), Pay εP e a (σ₁ ⧸ Δ₁) ∧
          σ₁.now.le (ε'.now.below σ₁.alloc) ∧
          ε'.now.lookup m = some ⟨A, a, true, MVal.tail σ₁.alloc⟩ ∧
          ε'.now.BuiltBy A Q m σ₁.alloc)) := by
  intro T hP hF H hs
  obtain ⟨mo, ad, S, F⟩ := MTick.side T hP hF
  obtain ⟨_, sc, hm, hty, hcl, hQc, hcase⟩ := H
  cases hm.symm.trans hs
  have mc : c ∈ ε.now := mem_now_of_lookup hcl
  have pc := F c mc
  have hE : ⊢[(mo c).chans] (mo c).now ⦂now := (S.typed c mc).1
  have older : ∀ l ∈ ε.now.below c, l ∈ (mo c).now := fun l hl => (S.older c mc l hl).mem
  have leP : (mo c).now.le (ε'.now.below c) := (S.grow c mc).1.trans pc.now
  obtain ⟨kept, upd⟩ := pc.builtBy hQ hQt T hP hE (hQm older hQc) hm hcl (by
    rcases hcase with rfl | ht
    · exact .refl _
    · exact .step hm ht (.refl _))
  refine ⟨mo c, sc.tail, hQc, older, leP, ?_⟩
  cases htk : sc.tail.tickedOn (mo c).now o
  · obtain ⟨⟨b, lkm, hb⟩, ⟨b', lkc⟩, -⟩ := kept htk
    exact .inl ⟨rfl, ⟨_, lkm, hb⟩, _, _, lkm, hty, lkc,
      hQm (fun l hl => AList.le.mem leP (older l hl)) hQc, hcase⟩
  · obtain ⟨e, rfl⟩ := MVal.tickedOn_some_of htk
    obtain ⟨a, σ, t', pay, Qt', -, -, hσ, lkm, lkr, -⟩ := upd e rfl htk
    exact .inr ⟨e, rfl, htk, a, σ, _, pay, hσ, lkm, _, _, lkm, rfl, lkr,
      hQm (fun l hl => AList.le.mem hσ hl) Qt', .inr rfl⟩

/-- The stored tail `mkSig ev`, whatever the heap. -/
def MkSigQ (A : Typ) (ev : MVal) (_ : Heap) (t : MVal) : Prop := t = MVal.mkSig A ev

/-- The new head is what `ev` advanced to. -/
def MkSigPay (ev : MVal) (ε : Env) (e : Event) (a : MVal) (ε₁ : Env) : Prop := (ev, ε) [e]⇘ (a, ε₁)

/-- The updates of `m` are built by `mkSig ev`, held as stored tail by `c`. -/
abbrev _root_.Heap.MkSigAt (η : Heap) (A : Typ) (ev : MVal) (m c : Loc) : Prop :=
  η.BuiltBy A (MkSigQ A ev) m c

lemma MkSigQ.ne_tail {A ev} {η : Heap} {t} : MkSigQ A ev η t → ∀ a, t ≠ MVal.tail a :=
  fun h _ => h ▸ MVal.mkSig_ne_tail

lemma Rebuilds.mkSig {A} {ev : MVal} (hc : ev.val.Closed) :
    Rebuilds A (MkSigQ A ev) (MkSigPay ev) := by
  intro t ε ε' e w _ hQ R
  obtain rfl : t = MVal.mkSig A ev := hQ
  obtain ⟨a, σ₁, Aev, rfl, hε⟩ := Adv.mkSig_inv hc R
  exact ⟨a, σ₁, _, Aev, rfl, rfl, hε⟩

/-- **One machine's tick at a signal whose updates `mkSig ev` builds**, at the moment
of the holder `c`: either `ev` has not ticked and `m` is not seen updated, or `m`
holds what `ev` advanced to, flag set, and `MkSigAt` holds for the new holder. -/
theorem _root_.Heap.MkSigAt.tick {ε ε' : Env} {o : Option Event} {m c A} {ev : MVal} :
    MTick ε o ε' → (∀ l ∈ ε.now, l ∈ ε'.now) → ⊢ ε' ⦂Env → ε.now.MkSigAt A ev m c → ev.val.Closed →
    ∃ εP : Env, (∀ l ∈ ε.now.below c, l ∈ εP.now) ∧ εP.now.le (ε'.now.below c) ∧
      ((ev.tickedOn εP.now o = false ∧
          (∃ s : Sig, ε'.now.lookup m = some s ∧ s.tickedOn o = false) ∧
          ε'.now.MkSigAt A ev m c) ∨
       (∃ e, o = some e ∧ ev.ticked εP.now e.chan = true ∧
          ∃ (a : MVal) (σ₁ : Store) (Δ₁ : ChanCtx),
          (ev, εP) [e]⇘ (a, σ₁ ⧸ Δ₁) ∧
          σ₁.now.le (ε'.now.below σ₁.alloc) ∧
          ε'.now.lookup m = some ⟨A, a, true, MVal.tail σ₁.alloc⟩ ∧
          ε'.now.MkSigAt A ev m σ₁.alloc)) := by
  intro T hP hF H hc
  obtain ⟨s, hm, -⟩ := H.lookup
  obtain ⟨εP, t, ht, bl, le, out⟩ :=
    Heap.BuiltBy.tick (Rebuilds.mkSig hc) (fun _ h => h) MkSigQ.ne_tail T hP hF H hm
  obtain rfl : t = MVal.mkSig A ev := ht
  refine ⟨εP, bl, le, ?_⟩
  rcases out with ⟨nt, ⟨b, lkb, hb⟩, H'⟩ | ⟨e, he, tk, a, σ₁, Δ₁, Aev, hσ, lkm, H'⟩
  · exact .inl ⟨by simpa using nt, ⟨_, lkb, hb⟩, H'⟩
  · exact .inr ⟨e, he, by simpa using tk, a, σ₁, Δ₁, Aev, hσ, lkm, H'⟩

---------------------------------
-- `tail v` fires with `v`     --
---------------------------------

/-- `tail l` against `delay (λ _ . l) ⧁ tail l`: both advance to `l` when it is updated. -/
lemma VRel.tail_self {A : Typ} : A.Closed →
    ∀ {j W} {l₁ l₂ : Loc},
    VRel j (.sig A) W (MVal.loc l₁) (MVal.loc l₂) →
    VRel j (Ⓔ (.sig A)) W (MVal.tail l₁)
      ((MVal.delay (Term.lam (Term.loc l₂))).appE (MVal.tail l₂)) := by
  intro hA
  intro j
  induction j using Nat.strong_induction_on with
  | _ n ih =>
      intro W l₁ l₂ V
      obtain ⟨T₁, T₂⟩ := V.sig_typed
      refine VRel.delayE_def.mpr ⟨.tail T₁,
        .appE (.delay (.lam (.sig hA) T₂.weaken_closed)) (.tail T₂), fun j hj τ W' T => ?_⟩
      obtain ⟨V', s₁, s₂, lk₁, lk₂, hflag⟩ := (V.down hj).sig_tick T
      refine ⟨by rw [MVal.tail_tickedOn lk₁, MVal.tickedOn_appE, MVal.tail_tickedOn lk₂, hflag],
        fun _ _ _ _ => ⟨_, _, W', World.ExtW.refl T.wf, .tail,
          .appE .tail (.app (.value IsMValue.lam) (.value IsMValue.loc) ?_), V'⟩, ih j hj V'⟩
      simpa [Term.sub, Term.subs, MVal.loc] using (Eval.value (ε := W'.ε₂) (IsMValue.loc (l := l₂)))

theorem LogEq.tail_self {Δ Γ i A x} : A.Closed → Ctx.Closed Γ → Γ ⊢[Δ] Term.var x ⦂ .sig A →
    LogEq Δ Γ i (Term.tail (Term.var x))
      (Term.appE (Term.delay (Term.lam (Term.var (x + 1)))) (Term.tail (Term.var x)))
      (Ⓔ (.sig A)) := by
  intro hA hΓ Tv
  show LogEq Δ Γ i (Term.tail (Term.var x))
    (Term.appE (Term.delay (Term.lam ((Term.var x).shift 0))) (Term.tail (Term.var x))) _
  intro j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨l₁, l₂, h₁, h₂, V'⟩ := var_rel_sig Tv hΓ hW hΔ C
  generalize Term.var x = v at Tv h₁ h₂ ⊢
  simp only [Term.subs, Term.subs_shift C.closedR, h₁, h₂]
  exact TRel.intro (W' := W) (.tail (.value IsMValue.loc))
    (.appE (.value IsMValue.delay) (.tail (.value IsMValue.loc))) (World.ExtW.refl hW)
    (VRel.tail_self hA V')

----------------------------------
-- The head a `watch` ignores    --
----------------------------------

/-- **`watch (m :: t)` against `watch (m' :: t)`.** The two new signals are the holders of
a new island, whatever their heads (`World.allocO_wf`), and a `watch` of linked signals
never reads the heads they were allocated with (`VRel.watch_of_linked`). -/
theorem LogEq.watch_head {Δ Γ i A m m' t} : Ctx.Closed Γ → Γ ⊢[Δ] Term.var m ⦂ A ⨁ 𝟭 →
    Γ ⊢[Δ] Term.var m' ⦂ A ⨁ 𝟭 → Γ ⊢[Δ] Term.var t ⦂ Ⓔ (.sig (A ⨁ 𝟭)) →
    LogEq Δ Γ i (Term.watch (Term.sig (A ⨁ 𝟭) (Term.var m) (Term.var t)))
      (Term.watch (Term.sig (A ⨁ 𝟭) (Term.var m') (Term.var t))) (Ⓔ A) := by
  intro hΓ Tm Tm' Tt
  intro j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨p₁, -, -⟩ := var_rel Tm hΓ hW hΔ C
  obtain ⟨-, p₂, -⟩ := var_rel Tm' hΓ hW hΔ C
  obtain ⟨q₁, q₂, Vt⟩ := var_rel Tt hΓ hW hΔ C
  have E₁ : ((Term.sig (A ⨁ 𝟭) (Term.var m) (Term.var t)).subs γ₁ 0, W.ε₁) ⇓
      (MVal.loc W.σ₁.alloc, (W.alloc (A ⨁ 𝟭) ⟨_, p₁⟩ ⟨_, p₂⟩ ⟨_, q₁⟩ ⟨_, q₂⟩).ε₁) :=
    .sig (.value p₁) (.value q₁)
  have E₂ : ((Term.sig (A ⨁ 𝟭) (Term.var m') (Term.var t)).subs γ₂ 0, W.ε₂) ⇓
      (MVal.loc W.σ₂.alloc, (W.alloc (A ⨁ 𝟭) ⟨_, p₁⟩ ⟨_, p₂⟩ ⟨_, q₁⟩ ⟨_, q₂⟩).ε₂) :=
    .sig (.value p₂) (.value q₂)
  have T₁ := IsEnv.eval hW.env₁ (C.subsL hΓ hΔ (.sig Tm Tt)) E₁
  have T₂ := IsEnv.eval hW.env₂ (C.subsR hΓ hΔ (.sig Tm' Tt)) E₂
  obtain ⟨-, hι, lk₁, lk₂⟩ := World.allocO_wf hW Vt.once (fun _ h => by simp at h)
    (fun _ h => by simp at h) T₁ T₂
  exact TRel.intro (.watch E₁) (.watch E₂) (World.Ext.alloc hW Vt.once T₁ T₂)
    (VRel.watch_of_linked lk₁ lk₂ rfl rfl
      (World.Linked.of_island hι (mem_now_of_lookup lk₁) (mem_now_of_lookup lk₂)))

----------------------------------
-- `watch` twice                 --
----------------------------------

/-- **`watch` twice against `watch` of the join**: `m₁` built by `mkSig (watch l₁)`,
`m₂` by `mkSig (joinTail l₂)`, with `l₁`, `l₂` related and processed before the holders
`c₁`, `c₂`. On an update to `in1 k` both `m`s get `k`; on `in2 _` only `m₂` is updated,
to an absent value, so the `watch`es fire together. -/
lemma VRel.watch_join {B} :
    ∀ {j W} {l₁ l₂ m₁ m₂ c₁ c₂ : Loc},
    VRel j (.sig ((B ⨁ 𝟭) ⨁ 𝟭)) W (MVal.loc l₁) (MVal.loc l₂) →
    W.ε₁.now.MkSigAt (B ⨁ 𝟭) (MVal.watch l₁) m₁ c₁ →
    W.ε₂.now.MkSigAt (B ⨁ 𝟭) (MVal.joinTail l₂) m₂ c₂ →
    l₁ ∈ W.ε₁.now.below c₁ → l₂ ∈ W.ε₂.now.below c₂ →
    VRel j (Ⓔ B) W (MVal.watch m₁) (MVal.watch m₂) := by
  have typed : ∀ {W : World} {l₁ l₂ m₁ m₂ c₁ c₂ : Loc},
      W.ε₁.now.MkSigAt (B ⨁ 𝟭) (MVal.watch l₁) m₁ c₁ →
      W.ε₂.now.MkSigAt (B ⨁ 𝟭) (MVal.joinTail l₂) m₂ c₂ →
      (⊢[W.Δ₁, W.ε₁.now.type] (MVal.watch m₁).val ⦂ Ⓔ B) ∧
      (⊢[W.Δ₂, W.ε₂.now.type] (MVal.watch m₂).val ⦂ Ⓔ B) := by
    intro W l₁ l₂ m₁ m₂ c₁ c₂ H₁ H₂
    obtain ⟨s₁, h₁, t₁⟩ := H₁.lookup
    obtain ⟨s₂, h₂, t₂⟩ := H₂.lookup
    exact ⟨.watch (.loc (by simp [Heap.type_lookup, h₁, t₁])),
      .watch (.loc (by simp [Heap.type_lookup, h₂, t₂]))⟩
  intro j
  induction j using Nat.strong_induction_on with
  | _ n ih =>
      intro W l₁ l₂ m₁ m₂ c₁ c₂ V H₁ H₂ b₁ b₂
      obtain ⟨T₁, T₂⟩ := typed H₁ H₂
      refine VRel.delayE_def.mpr ⟨T₁, T₂, fun j hj τ W' T => ?_⟩
      obtain ⟨V', t₁, t₂, lk₁, lk₂, hflag⟩ := (V.down hj).sig_tick T
      obtain ⟨n₁, n₂, r₁, r₂, e₁, e₂, hn₁, hn₂, -, -, hhd, -⟩ := VRel.sig_def.mp V'
      cases e₁; cases e₂
      rw [lk₁] at hn₁; rw [lk₂] at hn₂
      cases hn₁; cases hn₂
      obtain ⟨εP₁, bl₁, le₁, out₁⟩ := Heap.MkSigAt.tick T.tick₁ T.valid.1 T.wf.env₁ H₁
        (by simp [MVal.watch, Term.ClosedAt])
      obtain ⟨εP₂, bl₂, le₂, out₂⟩ := Heap.MkSigAt.tick T.tick₂ T.valid.2 T.wf.env₂ H₂
        (by simp [MVal.joinTail, MVal.delay, MVal.appE, MVal.tail, Term.joinH, Term.ClosedAt])
      have bl₁' : l₁ ∈ εP₁.now := bl₁ l₁ b₁
      have bl₂' : l₂ ∈ εP₂.now := bl₂ l₂ b₂
      have lk₁' : εP₁.now.lookup l₁ = some t₁ := by
        rw [← lk₁]; exact (AList.lookup_eq_of_le_mem (le₁.trans Heap.below_le) bl₁').symm
      have lk₂' : εP₂.now.lookup l₂ = some t₂ := by
        rw [← lk₂]; exact (AList.lookup_eq_of_le_mem (le₂.trans Heap.below_le) bl₂').symm
      have pers : ∀ {c₁' c₂' : Loc}, εP₁.now.le (W'.ε₁.now.below c₁') →
          εP₂.now.le (W'.ε₂.now.below c₂') →
          W'.ε₁.now.MkSigAt (B ⨁ 𝟭) (MVal.watch l₁) m₁ c₁' →
          W'.ε₂.now.MkSigAt (B ⨁ 𝟭) (MVal.joinTail l₂) m₂ c₂' →
          VRel j (Ⓔ B) W' (MVal.watch m₁) (MVal.watch m₂) :=
        fun hle₁ hle₂ H₁' H₂' => ih j hj V' H₁' H₂' (AList.le.mem hle₁ bl₁') (AList.le.mem hle₂ bl₂')
      have tkw₁ : ∀ o, (MVal.watch l₁).tickedOn εP₁.now o = (t₁.tickedOn o && t₁.head.isSome) :=
        fun o => MVal.watch_tickedOn lk₁' o
      have tkt₂ : ∀ o, (MVal.joinTail l₂).tickedOn εP₂.now o = t₂.tickedOn o :=
        MVal.appE_tail_tickedOn lk₂'
      have quiet₁ : ∀ {r : Sig}, W'.ε₁.now.lookup m₁ = some r → r.tickedOn τ.ev₁ = false →
          (MVal.watch m₁).tickedOn W'.ε₁.now τ.ev₁ = false := by
        intro r h hr; rw [MVal.watch_tickedOn h, hr]; rfl
      have quiet₂ : ∀ {r : Sig}, W'.ε₂.now.lookup m₂ = some r → r.tickedOn τ.ev₂ = false →
          (MVal.watch m₂).tickedOn W'.ε₂.now τ.ev₂ = false := by
        intro r h hr; rw [MVal.watch_tickedOn h, hr]; rfl
      cases htk : t₁.tickedOn τ.ev₁
      · -- `l` not updated: neither `m` is
        have ht₂ : t₂.tickedOn τ.ev₂ = false := hflag ▸ htk
        rcases out₁ with ⟨-, ⟨r₁', lm₁, hr₁⟩, H₁'⟩ | ⟨e, he, tk, -⟩
        · rcases out₂ with ⟨-, ⟨r₂', lm₂, hr₂⟩, H₂'⟩ | ⟨e', he', tk', -⟩
          · have w₁ := quiet₁ lm₁ hr₁
            refine ⟨w₁.trans (quiet₂ lm₂ hr₂).symm, fun e₁ e₂ hτ h => ?_, pers le₁ le₂ H₁' H₂'⟩
            subst hτ
            exact absurd (w₁.symm.trans h) (by decide)
          · have := tkt₂ τ.ev₂
            rw [he', MVal.tickedOn_some, tk', ← he', ht₂] at this
            cases this
        · have := tkw₁ τ.ev₁
          rw [he, MVal.tickedOn_some, tk, ← he, htk] at this
          cases this
      · -- `l` updated: `m₂` is, and `m₁` if the new head is present
        have ht₂ : t₂.tickedOn τ.ev₂ = true := hflag ▸ htk
        obtain ⟨e₁, he₁⟩ := Sig.tickedOn_some_of htk
        obtain ⟨e₂, he₂, -, a₂, σ₂, Δ₂', A₂, hσ₂, lm₂, H₂'⟩ : ∃ e, τ.ev₂ = some e ∧
            (MVal.joinTail l₂).ticked εP₂.now e.chan = true ∧
            ∃ (a₂ : MVal) (σ₂ : Store) (Δ₂' : ChanCtx),
            (MVal.joinTail l₂, εP₂) [e]⇘ (a₂, σ₂ ⧸ Δ₂') ∧
            σ₂.now.le (W'.ε₂.now.below σ₂.alloc) ∧
            W'.ε₂.now.lookup m₂ = some ⟨B ⨁ 𝟭, a₂, true, MVal.tail σ₂.alloc⟩ ∧
            W'.ε₂.now.MkSigAt (B ⨁ 𝟭) (MVal.joinTail l₂) m₂ σ₂.alloc := by
          rcases out₂ with ⟨nt, -⟩ | h
          · rw [tkt₂, ht₂] at nt; cases nt
          · exact h
        obtain rfl := TickEv.eq_both he₁ he₂
        simp only [TickEv.ev₁, TickEv.ev₂, Sig.tickedOn_some] at htk ht₂
        have hle₂' : εP₂.now.le (W'.ε₂.now.below σ₂.alloc) := A₂.incr.store.now.trans hσ₂
        have R₂ := Adv.appE_tail_inv A₂
        rcases VRel.sum_def.mp hhd with ⟨k₁, k₂, hk₁, hk₂, Vk⟩ | ⟨u₁, u₂, hu₁, hu₂, -⟩
        · -- new head `in1 k`
          obtain ⟨rfl, -⟩ := Prod.mk.inj (Eval.determ R₂ (Eval.joinH_in1 lk₂' hk₂))
          obtain ⟨e₁', he₁', -, a₁, σ₁, Δ₁', A₁, hσ₁, lm₁, H₁'⟩ :
              ∃ e, (some e₁ : Option Event) = some e ∧
              (MVal.watch l₁).ticked εP₁.now e.chan = true ∧
              ∃ (a₁ : MVal) (σ₁ : Store) (Δ₁' : ChanCtx),
              (MVal.watch l₁, εP₁) [e]⇘ (a₁, σ₁ ⧸ Δ₁') ∧
              σ₁.now.le (W'.ε₁.now.below σ₁.alloc) ∧
              W'.ε₁.now.lookup m₁ = some ⟨B ⨁ 𝟭, a₁, true, MVal.tail σ₁.alloc⟩ ∧
              W'.ε₁.now.MkSigAt (B ⨁ 𝟭) (MVal.watch l₁) m₁ σ₁.alloc := by
            rcases out₁ with ⟨nt, -⟩ | h
            · simp only [TickEv.ev₁] at nt
              have := tkw₁ (some e₁)
              rw [nt, Sig.tickedOn_some, htk, hk₁] at this
              simp at this
            · exact h
          obtain rfl := Option.some.inj he₁'
          obtain ⟨r, hr, -, hhr, -⟩ := Adv.watch_inv A₁
          rw [lk₁'] at hr; cases hr
          obtain rfl := MVal.in1_inj (hk₁.symm.trans hhr)
          have pers' := pers (A₁.incr.store.now.trans hσ₁) hle₂' H₁' H₂'
          rcases VRel.sum_def.mp Vk with ⟨b₁, b₂, hb₁, hb₂, Vb⟩ | ⟨c₁', c₂', hc₁, hc₂, -⟩
          · have w₁ : (MVal.watch m₁).tickedOn W'.ε₁.now (some e₁) = true := by
              rw [MVal.watch_tickedOn lm₁]; simp [Sig.tickedOn, hb₁]
            have w₂ : (MVal.watch m₂).tickedOn W'.ε₂.now (some e₂) = true := by
              rw [MVal.watch_tickedOn lm₂]; simp [Sig.tickedOn, hb₂]
            exact ⟨w₁.trans w₂.symm, fun _ _ _ _ => ⟨b₁, b₂, W', World.ExtW.refl T.wf,
              .watch lm₁ rfl hb₁, .watch lm₂ rfl hb₂, Vb⟩, pers'⟩
          · have w₁ : (MVal.watch m₁).tickedOn W'.ε₁.now (some e₁) = false := by
              rw [MVal.watch_tickedOn lm₁]; simp [Sig.tickedOn, hc₁]
            have w₂ : (MVal.watch m₂).tickedOn W'.ε₂.now (some e₂) = false := by
              rw [MVal.watch_tickedOn lm₂]; simp [Sig.tickedOn, hc₂]
            refine ⟨w₁.trans w₂.symm, fun e₁' e₂' hτ h => ?_, pers'⟩
            obtain ⟨rfl, rfl⟩ := TickEv.both.inj hτ
            exact absurd (w₁.symm.trans h) (by decide)
        · -- new head absent
          obtain ⟨rfl, -⟩ := Prod.mk.inj (Eval.determ R₂ (Eval.joinH_in2 lk₂' hu₂))
          obtain ⟨⟨r₁', lm₁, hr₁⟩, H₁'⟩ : (∃ r : Sig, W'.ε₁.now.lookup m₁ = some r ∧
                r.tickedOn (some e₁) = false) ∧
              W'.ε₁.now.MkSigAt (B ⨁ 𝟭) (MVal.watch l₁) m₁ c₁ := by
            rcases out₁ with ⟨-, h, H⟩ | ⟨e, he, tk, -⟩
            · exact ⟨h, H⟩
            · obtain rfl := Option.some.inj he
              have := tkw₁ (some e₁)
              rw [MVal.tickedOn_some, tk, Sig.tickedOn_some, htk, hu₁] at this
              simp at this
          have w₁ := quiet₁ lm₁ hr₁
          have w₂ : (MVal.watch m₂).tickedOn W'.ε₂.now (some e₂) = false := by
            rw [MVal.watch_tickedOn lm₂]; simp [Sig.tickedOn]
          refine ⟨w₁.trans w₂.symm, fun e₁' e₂' hτ h => ?_, pers le₁ hle₂' H₁' H₂'⟩
          obtain ⟨rfl, rfl⟩ := TickEv.both.inj hτ
          exact absurd (w₁.symm.trans h) (by decide)

/-- **`watch` twice is `watch` of the join.** -/
theorem LogEq.watch_join {Δ Γ i B x s s'} : B.Closed → Ctx.Closed Γ →
    Γ ⊢[Δ] Term.var x ⦂ .sig ((B ⨁ 𝟭) ⨁ 𝟭) → Γ ⊢[Δ] s ⦂ B ⨁ 𝟭 → Γ ⊢[Δ] s' ⦂ B ⨁ 𝟭 →
    LogEq Δ Γ i (Term.watch (Term.sig (B ⨁ 𝟭) s (Term.app (Term.mkSig (B ⨁ 𝟭))
        (Term.watch (Term.var x)))))
      (Term.watch (Term.sig (B ⨁ 𝟭) s' (Term.app (Term.mkSig (B ⨁ 𝟭))
        (Term.appE (Term.delay Term.joinH) (Term.tail (Term.var x)))))) (Ⓔ B) := by
  intro hB hΓ Tv Ts Ts'
  intro j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨l₁, l₂, h₁, h₂, V'⟩ := var_rel_sig Tv hΓ hW hΔ C
  generalize Term.var x = v at Tv h₁ h₂ ⊢
  obtain ⟨_, _, _, _, e₁, e₂, hl₁, hl₂, -⟩ := VRel.sig_def.mp V'
  cases e₁; cases e₂
  obtain ⟨u₁, _, Wa, Rs, -, -, -⟩ := run_refl Ts hΓ hW hΔ C
  obtain ⟨_, u₂, Wb, -, Rs', -, -⟩ := run_refl Ts' hΓ hW hΔ C
  have TL := C.subsL hΓ hΔ (.watch (.sig Ts (.app (HasType.mkSig (.sum hB .unit)) (.watch Tv))))
  have TR := C.subsR hΓ hΔ (.watch (.sig Ts' (.app (HasType.mkSig (.sum hB .unit))
    (.appE (.delay (HasType.joinH hB)) (.tail Tv)))))
  have hs₁ : (Term.watch (Term.sig (B ⨁ 𝟭) s (Term.app (Term.mkSig (B ⨁ 𝟭)) (Term.watch v)))).subs
      γ₁ 0 = Term.watch (Term.sig (B ⨁ 𝟭) (s.subs γ₁ 0)
        (Term.app (Term.mkSig (B ⨁ 𝟭)) (MVal.watch l₁).val)) := by
    simp only [Term.subs, h₁, Term.mkSig_closed.subs]; rfl
  have hs₂ : (Term.watch (Term.sig (B ⨁ 𝟭) s' (Term.app (Term.mkSig (B ⨁ 𝟭))
      (Term.appE (Term.delay Term.joinH) (Term.tail v))))).subs γ₂ 0 =
      Term.watch (Term.sig (B ⨁ 𝟭) (s'.subs γ₂ 0)
        (Term.app (Term.mkSig (B ⨁ 𝟭)) (MVal.joinTail l₂).val)) := by
    simp only [Term.subs, h₂, Term.mkSig_closed.subs, Term.joinH_closed.subs]; rfl
  rw [hs₁, hs₂]
  rw [hs₁] at TL
  rw [hs₂] at TR
  have R₁ : (Term.watch (Term.sig (B ⨁ 𝟭) (s.subs γ₁ 0)
      (Term.app (Term.mkSig (B ⨁ 𝟭)) (MVal.watch l₁).val)), W.ε₁) ⇓
      (MVal.watch Wa.σ₁.alloc, Wa.σ₁.insert Wa.σ₁.alloc
        ⟨B ⨁ 𝟭, u₁, false, MVal.mkSig (B ⨁ 𝟭) (MVal.watch l₁)⟩ Wa.σ₁.alloc_fresh ⧸ Wa.Δ₁) :=
    .watch (.sig Rs Eval.mkSig_app)
  have R₂ : (Term.watch (Term.sig (B ⨁ 𝟭) (s'.subs γ₂ 0)
      (Term.app (Term.mkSig (B ⨁ 𝟭)) (MVal.joinTail l₂).val)), W.ε₂) ⇓
      (MVal.watch Wb.σ₂.alloc, Wb.σ₂.insert Wb.σ₂.alloc
        ⟨B ⨁ 𝟭, u₂, false, MVal.mkSig (B ⨁ 𝟭) (MVal.joinTail l₂)⟩ Wb.σ₂.alloc_fresh ⧸ Wb.Δ₂) :=
    .watch (.sig Rs' Eval.mkSig_app)
  have X := World.Ext.only₂ hW TL TR R₁ R₂
  have lk₁ := Store.lookup_insert Wa.σ₁.alloc
    (⟨B ⨁ 𝟭, u₁, false, MVal.mkSig (B ⨁ 𝟭) (MVal.watch l₁)⟩ : Sig) Wa.σ₁ Wa.σ₁.alloc_fresh
  have lk₂ := Store.lookup_insert Wb.σ₂.alloc
    (⟨B ⨁ 𝟭, u₂, false, MVal.mkSig (B ⨁ 𝟭) (MVal.joinTail l₂)⟩ : Sig) Wb.σ₂ Wb.σ₂.alloc_fresh
  have b₁ : l₁ ∈ (Wa.σ₁.insert Wa.σ₁.alloc
      ⟨B ⨁ 𝟭, u₁, false, MVal.mkSig (B ⨁ 𝟭) (MVal.watch l₁)⟩ Wa.σ₁.alloc_fresh).now.below
      Wa.σ₁.alloc := by
    rw [Store.insert_now_below]; exact AList.le.mem Rs.incr.store.now (mem_now_of_lookup hl₁)
  have b₂ : l₂ ∈ (Wb.σ₂.insert Wb.σ₂.alloc
      ⟨B ⨁ 𝟭, u₂, false, MVal.mkSig (B ⨁ 𝟭) (MVal.joinTail l₂)⟩ Wb.σ₂.alloc_fresh).now.below
      Wb.σ₂.alloc := by
    rw [Store.insert_now_below]; exact AList.le.mem Rs'.incr.store.now (mem_now_of_lookup hl₂)
  exact TRel.intro R₁ R₂ X
    (VRel.watch_join (V'.mono X.toLe) ⟨_, _, lk₁, rfl, lk₁, rfl, .inl rfl⟩
      ⟨_, _, lk₂, rfl, lk₂, rfl, .inl rfl⟩ b₁ b₂)

end Equality
