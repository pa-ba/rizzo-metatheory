import Rizzo.Equality.Watch

/-!
The rule `watch_just`, `watch (map just x) = head ▹ tail x` at a signal variable `x`, an
equation at every type since neither side refers to anything allocated in the tick, and the
zero `watch (m :: (map (λ _ . nothing) ▹ d)) = never`. The signals `map` builds are followed
through the ticks by a stored tail that rebuilds itself (`Heap.BuiltBy`).
-/

open Typ Term

--------------------------------------------
-- What `map` evaluates to, on the machine --
--------------------------------------------

/-- `map`, unfolded once, under its `λ f s`: `let x = head s in let xs = tail s in
f x :: (delay (λ r' . r' f) ⊛ delay map ⧁ xs)`. -/
def Term.mapFunBody (B : Typ) : Term :=
  Term.app (Term.lam (Term.app (Term.lam (Term.sig B (Term.app (Term.var 3) (Term.var 1))
    (Term.appE (Term.appA (Term.delay (Term.lam (Term.app x₀ (Term.var 4))))
      (Term.delay (Term.map B))) x₀))) (Term.tail (Term.var 1)))) (Term.head x₀)

/-- The body of `map F` for a closed `F`: `λ s . let x = head s in let xs = tail s in
F x :: (delay (λ r' . r' F) ⊛ delay map ⧁ xs)`. -/
def Term.mapBodyF (B : Typ) (F : Term) : Term :=
  Term.app (Term.lam (Term.app (Term.lam (Term.sig B (Term.app F (Term.var 1))
    (Term.appE (Term.appA (Term.delay (Term.lam (Term.app x₀ F))) (Term.delay (Term.map B)))
      x₀))) (Term.tail (Term.var 1)))) (Term.head x₀)

/-- The stored tail of a signal that `map F` builds from `l`:
`delay (λ r' . r' F) ⊛ delay map ⧁ tail l`, evaluated. -/
def MVal.mapTail (B : Typ) (F : Term) (l : Loc) : MVal :=
  (MVal.delay (Term.app (Term.lam (Term.app x₀ F)) (Term.map B))).appE (MVal.tail l)

lemma Eval.map {B ε} : (Term.map B, ε) ⇓ (MVal.lam (Term.lam (Term.mapFunBody B)), ε) :=
  Eval.fix_lam (by simp [Term.map, Term.mapFunBody, Term.letIn, Term.sub, Term.subs])

lemma Term.mapFunBody_sub {B : Typ} {F : Term} :
    (Term.lam (Term.mapFunBody B)).sub F = Term.lam (Term.mapBodyF B F) := by
  simp [Term.mapFunBody, Term.mapBodyF, Term.sub, Term.subs, Term.map_closed.subs]

/-- `map F`, for a closed value `F`, is the function with body `Term.mapBodyF`. -/
lemma Eval.map_app {B F ε} (hFv : IsMValue F) :
    (Term.app (Term.map B) F, ε) ⇓ (MVal.lam (Term.mapBodyF B F), ε) :=
  .app Eval.map (.value hFv) (by rw [Term.mapFunBody_sub]; exact .value IsMValue.lam)

/-- The step of the stored tail, `(λ r' . r' F) map`, is that function again. -/
lemma Eval.mapStep_app {B F ε} (hF : F.Closed) (hFv : IsMValue F) :
    (Term.app (Term.lam (Term.app x₀ F)) (Term.map B), ε) ⇓
      (MVal.lam (Term.mapBodyF B F), ε) := by
  refine .app (.value IsMValue.lam) Eval.map ?_
  have h : (Term.app x₀ F).sub (Term.lam (Term.lam (Term.mapFunBody B))) =
      Term.app (Term.lam (Term.lam (Term.mapFunBody B))) F := by
    simp [Term.sub, Term.subs, hF.subs]
  show ((Term.app x₀ F).sub (Term.lam (Term.lam (Term.mapFunBody B))), ε) ⇓ _
  rw [h]
  exact .app (.value IsMValue.lam) (.value hFv)
    (by rw [Term.mapFunBody_sub]; exact .value IsMValue.lam)

/-- The body of `map F` at a signal `l` with head `h`: `F h` evaluates, then a signal with
that head and the stored tail `MVal.mapTail B F l` is allocated. -/
lemma Eval.mapBodyF_loc {B F l} {s : Sig} {a : MVal} {ε : Env} {σ₁ : Store} {Δ₁ : ChanCtx}
    (hF : F.Closed) (hl : ε.now.lookup l = some s) (hs : s.head.val.Closed)
    (R : (Term.app F s.head.val, ε) ⇓ (a, σ₁ ⧸ Δ₁)) :
    ((Term.mapBodyF B F).sub (Term.loc l), ε) ⇓
      (MVal.loc σ₁.alloc,
        σ₁.insert σ₁.alloc ⟨B, a, false, MVal.mapTail B F l⟩ σ₁.alloc_fresh ⧸ Δ₁) := by
  have h₁ : (Term.mapBodyF B F).sub (Term.loc l) =
      Term.app (Term.lam (Term.app (Term.lam (Term.sig B (Term.app F (Term.var 1))
        (Term.appE (Term.appA (Term.delay (Term.lam (Term.app x₀ F))) (Term.delay (Term.map B)))
          x₀))) (Term.tail (Term.loc l)))) (Term.head (Term.loc l)) := by
    simp [Term.mapBodyF, Term.sub, Term.subs, hF.subs, Term.map_closed.subs]
  rw [h₁]
  refine .app (.value IsMValue.lam) (Eval.head (.value IsMValue.loc) hl) ?_
  have h₂ : (Term.app (Term.lam (Term.sig B (Term.app F (Term.var 1))
        (Term.appE (Term.appA (Term.delay (Term.lam (Term.app x₀ F))) (Term.delay (Term.map B)))
          x₀))) (Term.tail (Term.loc l))).sub s.head.val =
      Term.app (Term.lam (Term.sig B (Term.app F s.head.val)
        (Term.appE (Term.appA (Term.delay (Term.lam (Term.app x₀ F))) (Term.delay (Term.map B)))
          x₀))) (Term.tail (Term.loc l)) := by
    simp [Term.sub, Term.subs, hF.subs, Term.map_closed.subs]
  rw [h₂]
  refine .app (.value IsMValue.lam) (.tail (.value IsMValue.loc)) ?_
  have h₃ : (Term.sig B (Term.app F s.head.val)
        (Term.appE (Term.appA (Term.delay (Term.lam (Term.app x₀ F))) (Term.delay (Term.map B)))
          x₀)).sub (Term.tail (Term.loc l)) =
      Term.sig B (Term.app F s.head.val)
        (Term.appE (Term.appA (Term.delay (Term.lam (Term.app x₀ F))) (Term.delay (Term.map B)))
          (Term.tail (Term.loc l))) := by
    simp [Term.sub, Term.subs, hF.subs, hs.subs, Term.map_closed.subs]
  show ((Term.sig B (Term.app F s.head.val)
    (Term.appE (Term.appA (Term.delay (Term.lam (Term.app x₀ F))) (Term.delay (Term.map B)))
      x₀)).sub (Term.tail (Term.loc l)), ε) ⇓ _
  rw [h₃]
  exact .sig R (.appE (.appA (.value IsMValue.delay) (.value IsMValue.delay))
    (.value IsMValue.tail))

/-- `map F l` allocates a signal with head `F (head l)` and stored tail `MVal.mapTail B F l`. -/
lemma Eval.map_loc {B F l} {s : Sig} {a : MVal} {ε : Env} {σ₁ : Store} {Δ₁ : ChanCtx}
    (hF : F.Closed) (hFv : IsMValue F) (hl : ε.now.lookup l = some s) (hs : s.head.val.Closed)
    (R : (Term.app F s.head.val, ε) ⇓ (a, σ₁ ⧸ Δ₁)) :
    (Term.app (Term.app (Term.map B) F) (Term.loc l), ε) ⇓
      (MVal.loc σ₁.alloc,
        σ₁.insert σ₁.alloc ⟨B, a, false, MVal.mapTail B F l⟩ σ₁.alloc_fresh ⧸ Δ₁) :=
  .app (Eval.map_app hFv) (.value IsMValue.loc) (Eval.mapBodyF_loc hF hl hs R)

/-- The step of `MVal.mapTail B F l` at the delivered `l`: the same allocation. -/
lemma Eval.mapStep_loc {B F l} {s : Sig} {a : MVal} {ε : Env} {σ₁ : Store} {Δ₁ : ChanCtx}
    (hF : F.Closed) (hFv : IsMValue F) (hl : ε.now.lookup l = some s) (hs : s.head.val.Closed)
    (R : (Term.app F s.head.val, ε) ⇓ (a, σ₁ ⧸ Δ₁)) :
    (Term.app (Term.app (Term.lam (Term.app x₀ F)) (Term.map B)) (Term.loc l), ε) ⇓
      (MVal.loc σ₁.alloc,
        σ₁.insert σ₁.alloc ⟨B, a, false, MVal.mapTail B F l⟩ σ₁.alloc_fresh ⧸ Δ₁) :=
  .app (Eval.mapStep_app hF hFv) (.value IsMValue.loc) (Eval.mapBodyF_loc hF hl hs R)

/-- `MVal.mapTail B F l` fires when `l` is updated, for a pure `F` (one that evaluates
in place at every value): it delivers a fresh signal with head `F (head l)`, flag `false`
and the same stored tail, allocating nothing else. -/
lemma Adv.mapTail_inv {B F l} {s : Sig} {w : MVal} {ε ε' : Env} {e : Event} (hF : F.Closed)
    (hFv : IsMValue F) (hpure : ∀ (ε : Env) (h : MVal), ∃ a, (Term.app F h.val, ε) ⇓ (a, ε))
    (hl : ε.now.lookup l = some s) (hs : s.head.val.Closed) :
    (MVal.mapTail B F l, ε) [e]⇘ (w, ε') →
    ∃ a, (Term.app F s.head.val, ε) ⇓ (a, ε) ∧ w = MVal.loc ε.store.alloc ∧
      ε' = ε.store.insert ε.store.alloc ⟨B, a, false, MVal.mapTail B F l⟩ ε.store.alloc_fresh ⧸
        ε.chans := by
  intro R
  have R₂ := Adv.appE_tail_inv R
  obtain ⟨a, Ra⟩ := hpure ε s.head
  obtain ⟨σ, Δ⟩ := ε
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Eval.determ R₂ (Eval.mapStep_loc hF hFv hl hs Ra))
  exact ⟨a, Ra, rfl, rfl⟩

lemma MVal.mapTail_ne_tail {B F l a} : MVal.mapTail B F l ≠ MVal.tail a := by
  intro h
  have := congrArg Subtype.val h
  simp [MVal.mapTail, MVal.appE, MVal.delay, MVal.tail] at this

/-- `λ a . just a`. -/
abbrev Term.justFn : Term := Term.lam (Term.in1 x₀)

lemma Term.justFn_closed : Term.justFn.Closed := by simp [Term.ClosedAt]

lemma HasType.justFn {H Δ Γ A} : A.Closed → Γ ⊢[Δ, H] Term.justFn ⦂ A ⟶ A ⨁ 𝟭 :=
  fun hA => .lam hA (.in1 .unit (.var rfl))

/-- `just` evaluates in place. -/
lemma Eval.justFn_app {ε : Env} (h : MVal) :
    (Term.app Term.justFn h.val, ε) ⇓ (MVal.in1 h, ε) :=
  Eval.app_lam_val h.property
    (by simpa [Term.sub, Term.subs] using Eval.in1 (Eval.value (ε := ε) h.property))

namespace Equality

---------------------------------------
-- The signals `map F l` builds      --
---------------------------------------

/-- The stored tails of the signals `map F` builds from `l`, for `l` in the heap. -/
def MapTailQ (B : Typ) (F : Term) (l : Loc) (η : Heap) (t : MVal) : Prop :=
  l ∈ η ∧ t = MVal.mapTail B F l

/-- The new head is `F` of `l`'s head, evaluated in place. -/
def MapTailPay (F : Term) (l : Loc) (ε : Env) (_ : Event) (a : MVal) (ε₁ : Env) : Prop :=
  ε₁ = ε ∧ ∃ s, ε.now.lookup l = some s ∧ (Term.app F s.head.val, ε) ⇓ (a, ε)

lemma MapTailQ.mono {B F l} {η η' : Heap} {t} : (∀ l ∈ η, l ∈ η') →
    MapTailQ B F l η t → MapTailQ B F l η' t :=
  fun h ⟨hl, ht⟩ => ⟨h l hl, ht⟩

lemma MapTailQ.ne_tail {B F l} {η : Heap} {t} : MapTailQ B F l η t → ∀ a, t ≠ MVal.tail a :=
  fun ⟨_, ht⟩ _ => ht ▸ MVal.mapTail_ne_tail

/-- The tails `map F` builds rebuild themselves, for a pure `F`. -/
lemma Rebuilds.mapTail {B F l} (hF : F.Closed) (hFv : IsMValue F)
    (hpure : ∀ (ε : Env) (h : MVal), ∃ a, (Term.app F h.val, ε) ⇓ (a, ε)) :
    Rebuilds B (MapTailQ B F l) (MapTailPay F l) := by
  intro t ε ε' e w hE hQ R
  obtain ⟨hl, rfl⟩ := hQ
  obtain ⟨s, hs⟩ := AList.exists_lookup_of_mem hl
  have hcl : s.head.val.Closed := (hE.below_head l s (Option.mem_def.mpr hs)).closedAt
  obtain ⟨a, Ra, rfl, rfl⟩ := Adv.mapTail_inv hF hFv hpure hs hcl R
  exact ⟨a, ε.store, _, ⟨rfl, s, hs, Ra⟩, ⟨hl, rfl⟩, rfl, rfl⟩

----------------------------------
-- `watch (map just x)`         --
----------------------------------

/-- **`watch` of the private signal `map just l₁` against `head ▹ tail l₂`**, for related
`l₁`, `l₂`: both fire exactly when the signals are updated, with related new heads. -/
lemma VRel.watch_just {A : Typ} (hA : A.Closed) :
    ∀ {j W} {l₁ l₂ m₁ c₁ : Loc},
    VRel j (.sig A) W (MVal.loc l₁) (MVal.loc l₂) →
    W.ε₁.now.BuiltBy (A ⨁ 𝟭) (MapTailQ (A ⨁ 𝟭) Term.justFn l₁) m₁ c₁ →
    VRel j (Ⓔ A) W (MVal.watch m₁)
      ((MVal.delay (Term.lam (Term.head x₀))).appE (MVal.tail l₂)) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ n ih =>
  intro W l₁ l₂ m₁ c₁ V H
  obtain ⟨-, T₂⟩ := V.sig_typed
  obtain ⟨s, hm, hty⟩ := H.lookup
  have Tw : ⊢[W.Δ₁, W.ε₁.now.type] (MVal.watch m₁).val ⦂ Ⓔ A :=
    .watch (.loc (by simp [Heap.type_lookup, hm, hty]))
  have Th : ⊢[W.Δ₂, W.ε₂.now.type]
      ((MVal.delay (Term.lam (Term.head x₀))).appE (MVal.tail l₂)).val ⦂ Ⓔ A :=
    .appE (.delay (.lam (.sig hA) (.head (.var rfl)))) (.tail T₂)
  refine VRel.delayE_def.mpr ⟨Tw, Th, fun j hj τ P T => ?_⟩
  obtain ⟨V', t₁, t₂, lk₁, lk₂, hflag⟩ := (V.down hj).sig_tick T
  obtain ⟨n₁, n₂, r₁, r₂, e₁, e₂, hn₁, hn₂, -, -, hhd, -⟩ := VRel.sig_def.mp V'
  cases e₁; cases e₂
  rw [lk₁] at hn₁; rw [lk₂] at hn₂
  cases hn₁; cases hn₂
  -- the moment of `c₁`, where `l₁` holds its new contents already
  obtain ⟨εP, t, ⟨bl, rfl⟩, blP, leP, out⟩ :=
    H.tick (Rebuilds.mapTail Term.justFn_closed IsMValue.lam (fun ε h => ⟨_, Eval.justFn_app h⟩))
      MapTailQ.mono MapTailQ.ne_tail T.tick₁ T.valid.1 T.wf.env₁ hm
  have lk₁' : εP.now.lookup l₁ = some t₁ := by
    rw [← lk₁]; exact (AList.lookup_eq_of_le_mem (leP.trans Heap.below_le) (blP l₁ bl)).symm
  have tkt : ∀ o, (MVal.mapTail (A ⨁ 𝟭) Term.justFn l₁).tickedOn εP.now o = t₁.tickedOn o :=
    MVal.appE_tail_tickedOn lk₁'
  have tkR : ∀ o, ((MVal.delay (Term.lam (Term.head x₀))).appE (MVal.tail l₂)).tickedOn
      P.ε₂.now o = t₂.tickedOn o :=
    MVal.appE_tail_tickedOn lk₂
  have quiet : ∀ {r : Sig}, P.ε₁.now.lookup m₁ = some r → r.tickedOn τ.ev₁ = false →
      (MVal.watch m₁).tickedOn P.ε₁.now τ.ev₁ = false := by
    intro r h hr; rw [MVal.watch_tickedOn h, hr]; rfl
  cases htk : t₁.tickedOn τ.ev₁
  · -- `l` not updated: `m₁` is kept, neither side fires
    have ht₂ : t₂.tickedOn τ.ev₂ = false := hflag ▸ htk
    rcases out with ⟨-, ⟨_, lm, hr⟩, H'⟩ | ⟨e, he, tk, -⟩
    · have w₁ := quiet lm hr
      refine ⟨w₁.trans (by rw [tkR, ht₂]), fun e₁ e₂ hτ h => ?_, ih j hj V' H'⟩
      subst hτ
      exact absurd (w₁.symm.trans h) (by decide)
    · have := tkt τ.ev₁
      rw [he, MVal.tickedOn_some, tk, ← he, htk] at this
      cases this
  · -- `l` updated: `m₁` holds `just` of the new head of `l₁`; both fire with the new heads
    have ht₂ : t₂.tickedOn τ.ev₂ = true := hflag ▸ htk
    obtain ⟨e₁, he₁⟩ := Sig.tickedOn_some_of htk
    obtain ⟨e₂, he₂⟩ := Sig.tickedOn_some_of ht₂
    obtain rfl := TickEv.eq_both he₁ he₂
    simp only [TickEv.ev₁, TickEv.ev₂, Sig.tickedOn_some] at htk ht₂
    obtain ⟨a, σ₁, _, ⟨-, s', hs', Ra⟩, -, lm, H'⟩ : ∃ (a : MVal) (σ₁ : Store) (Δ₁ : ChanCtx),
        MapTailPay Term.justFn l₁ εP e₁ a (σ₁ ⧸ Δ₁) ∧ σ₁.now.le (P.ε₁.now.below σ₁.alloc) ∧
        P.ε₁.now.lookup m₁ = some ⟨A ⨁ 𝟭, a, true, MVal.tail σ₁.alloc⟩ ∧
        P.ε₁.now.BuiltBy (A ⨁ 𝟭) (MapTailQ (A ⨁ 𝟭) Term.justFn l₁) m₁ σ₁.alloc := by
      rcases out with ⟨nt, -⟩ | ⟨e, he, -, h⟩
      · simp only [TickEv.ev₁] at nt
        rw [tkt, Sig.tickedOn_some, htk] at nt
        cases nt
      · simp only [TickEv.ev₁, Option.some.injEq] at he
        subst he
        exact h
    rw [lk₁'] at hs'
    cases hs'
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Eval.determ Ra (Eval.justFn_app t₁.head))
    have w₁ : (MVal.watch m₁).tickedOn P.ε₁.now (some e₁) = true := by
      rw [MVal.watch_tickedOn lm]; simp [Sig.tickedOn]
    have w₂ : ((MVal.delay (Term.lam (Term.head x₀))).appE (MVal.tail l₂)).tickedOn
        P.ε₂.now (some e₂) = true := by
      rw [tkR, Sig.tickedOn_some]; exact ht₂
    refine ⟨w₁.trans w₂.symm, fun _ _ _ _ => ⟨t₁.head, t₂.head, P, World.ExtW.refl T.wf,
      .watch lm rfl rfl, .appE .tail (Eval.app_lam_val IsMValue.loc ?_), hhd⟩, ih j hj V' H'⟩
    simpa [Term.sub, Term.subs, MVal.loc] using Eval.head (ε := P.ε₂) (.value IsMValue.loc) lk₂

/-- **`watch (map just x) = head ▹ tail x`.** The left alone allocates the signal
`map just l₁`. -/
theorem LogEq.watch_just {Δ Γ i A x} : A.Closed → Ctx.Closed Γ → Γ ⊢[Δ] Term.var x ⦂ .sig A →
    LogEq Δ Γ i (Term.watch (Term.app (Term.app (Term.map (A ⨁ 𝟭)) Term.justFn) (Term.var x)))
      (Term.app (Term.app Term.fmapE (Term.lam (Term.head x₀))) (Term.tail (Term.var x)))
      (Ⓔ A) := by
  intro hA hΓ Tv
  intro j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨l₁, l₂, h₁, h₂, V⟩ := var_rel_sig Tv hΓ hW hΔ C
  obtain ⟨_, _, s₁, _, e₁, -, hl₁, -, -, -, -, -⟩ := VRel.sig_def.mp V
  cases e₁
  have TL := C.subsL hΓ hΔ (.watch (.app (.app (HasType.map hA (.sum hA .unit))
    (HasType.justFn hA)) Tv))
  generalize Term.var x = v at Tv h₁ h₂ TL ⊢
  have hs₁ : (Term.watch (Term.app (Term.app (Term.map (A ⨁ 𝟭)) Term.justFn) v)).subs γ₁ 0 =
      Term.watch (Term.app (Term.app (Term.map (A ⨁ 𝟭)) Term.justFn) (Term.loc l₁)) := by
    simp [Term.subs, h₁, Term.map_closed.subs]
  have hs₂ : (Term.app (Term.app Term.fmapE (Term.lam (Term.head x₀))) (Term.tail v)).subs γ₂ 0 =
      Term.app (Term.app Term.fmapE (Term.lam (Term.head x₀))) (Term.tail (Term.loc l₂)) := by
    simp [Term.subs, h₂, Term.fmapE_closed.subs]
  rw [hs₁, hs₂]
  rw [hs₁] at TL
  have hcl : s₁.head.val.Closed := (hW.nowL.below_head l₁ s₁ (Option.mem_def.mpr hl₁)).closedAt
  have R₁ := Eval.watch (Eval.map_loc (B := A ⨁ 𝟭) Term.justFn_closed IsMValue.lam hl₁ hcl
    (Eval.justFn_app (ε := W.ε₁) s₁.head))
  have R₂ : (Term.app (Term.app Term.fmapE (Term.lam (Term.head x₀))) (Term.tail (Term.loc l₂)),
      W.ε₂) ⇓ ((MVal.delay (Term.lam (Term.head x₀))).appE (MVal.tail l₂), W.ε₂) := by
    refine .app (.app (.value IsMValue.lam) (.value IsMValue.lam) (.value IsMValue.lam))
      (.tail (.value IsMValue.loc)) ?_
    show (Term.appE (Term.delay ((Term.lam (Term.head x₀)).subs [(MVal.tail l₂).val] 0))
      ((Term.var 0).subs [(MVal.tail l₂).val] 0), W.ε₂) ⇓ _
    simp only [Term.subs, MVal.tail]
    exact .value (IsMValue.appE IsMValue.delay IsMValue.tail)
  have X := World.Ext.onlyL hW TL R₁
  refine TRel.intro (W' := W.onlyL _) R₁ R₂ X
    (VRel.watch_just hA (c₁ := W.σ₁.alloc) (V.mono X.toLe) ?_)
  have lk := Store.lookup_insert W.σ₁.alloc
    (⟨A ⨁ 𝟭, MVal.in1 s₁.head, false, MVal.mapTail (A ⨁ 𝟭) Term.justFn l₁⟩ : Sig) W.σ₁
    W.σ₁.alloc_fresh
  refine ⟨_, _, lk, rfl, lk, ⟨?_, rfl⟩, .inl rfl⟩
  show l₁ ∈ (W.σ₁.insert W.σ₁.alloc _ W.σ₁.alloc_fresh).now.below W.σ₁.alloc
  rw [Store.insert_now_below]
  exact mem_now_of_lookup hl₁

end Equality

------------------------------------------------
-- What `map (λ _ . nothing)` evaluates to    --
------------------------------------------------

/-- `λ _ . nothing`. -/
abbrev Term.nothingFn : Term := Term.lam (Term.in2 Term.unit)

lemma Term.nothingFn_closed : Term.nothingFn.Closed := by simp [Term.ClosedAt]

lemma HasType.nothingFn {H Δ Γ A B} : A.Closed → B.Closed →
    Γ ⊢[Δ, H] Term.nothingFn ⦂ B ⟶ A ⨁ 𝟭 :=
  fun hA hB => .lam hB (.in2 hA .unit)

lemma Term.mapBodyF_closed {B F} (hF : F.Closed) : (Term.lam (Term.mapBodyF B F)).Closed := by
  simp [Term.mapBodyF, Term.ClosedAt, hF.mono, Term.map_closed.mono]

lemma IsMValue.subs {t : Term} (h : IsMValue t) (s : Subs) (m : Nat) : IsMValue (t.subs s m) := by
  induction h <;> simp only [Term.subs] <;> constructor <;> assumption

/-- The body of `map (λ _ . nothing)` at a value `v`, inverted: `v` is a signal `l`, and the
evaluation allocates a signal with head `nothing` and stored tail `MVal.mapTail`, nothing
else. No typing is needed: the head of `l` is read, but `λ _ . nothing` ignores it. -/
lemma Eval.mapBodyNothing_inv {B} {v w : MVal} {ε ε' : Env} :
    ((Term.mapBodyF B Term.nothingFn).sub v.val, ε) ⇓ (w, ε') →
    ∃ l s, v = MVal.loc l ∧ ε.now.lookup l = some s ∧ w = MVal.loc ε.store.alloc ∧
      ε' = ε.store.insert ε.store.alloc
        ⟨B, MVal.in2 MVal.unit, false, MVal.mapTail B Term.nothingFn l⟩ ε.store.alloc_fresh ⧸
          ε.chans := by
  intro R
  simp only [Term.mapBodyF, Term.sub, Term.subs, Term.map_closed.subs] at R
  obtain ⟨a₁, ε₁, Rh, R⟩ := Eval.app_lam_inv R
  obtain ⟨l, s, rfl, hε, hs, rfl⟩ : ∃ l s, v = MVal.loc l ∧ ε = ε₁ ∧ ε.now.lookup l = some s ∧
      a₁ = s.head := by
    cases Rh with
    | value V => cases V
    | head Rt hs =>
        obtain ⟨rfl, rfl⟩ := Eval.value_inv (v := v) Rt
        exact ⟨_, _, rfl, rfl, hs, rfl⟩
  subst hε
  simp only [Term.sub, Term.subs, MVal.loc, Term.map_closed.subs] at R
  obtain ⟨a₂, ε₂, Rt, R⟩ := Eval.app_lam_inv R
  obtain ⟨rfl, rfl⟩ := Eval.value_inv (v := MVal.tail l) Rt
  simp only [Term.sub, Term.subs, MVal.tail, Term.map_closed.subs] at R
  obtain ⟨σ₀, Δ₀⟩ := ε
  cases R with
  | value V => cases V
  | sig Rh Rk =>
      obtain ⟨b, ε₄, Rb, Ra⟩ := Eval.app_lam_inv Rh
      obtain ⟨-, rfl⟩ := Eval.value_inv (v := ⟨_, IsMValue.subs s.head.property _ _⟩) Rb
      obtain ⟨rfl, rfl⟩ := Eval.value_inv (v := MVal.in2 MVal.unit) Ra
      have Rk' : (Term.appE (Term.appA (Term.delay (Term.lam (Term.app x₀ Term.nothingFn)))
          (Term.delay (Term.map B))) (Term.tail (Term.loc l)), σ₀ ⧸ Δ₀) ⇓
          (MVal.mapTail B Term.nothingFn l, σ₀ ⧸ Δ₀) :=
        .appE (.appA (.value IsMValue.delay) (.value IsMValue.delay)) (.value IsMValue.tail)
      obtain ⟨rfl, h⟩ := Prod.mk.inj (Eval.determ Rk Rk')
      cases h
      exact ⟨l, s, rfl, hs, rfl, rfl⟩

namespace Equality

---------------------------------------------------------
-- The signals `map (λ _ . nothing)` builds            --
---------------------------------------------------------

/-- The stored tails of the signals `map (λ _ . nothing)` builds: `map (λ _ . nothing) ▹ e`,
evaluated, before the first update, `MVal.mapTail` after it. -/
def NothingQ (B : Typ) (_ : Heap) (t : MVal) : Prop :=
  (∃ e, t = (MVal.delay (Term.lam (Term.mapBodyF B Term.nothingFn))).appE e) ∨
    ∃ l, t = MVal.mapTail B Term.nothingFn l

/-- Every new head is `nothing`. -/
def NothingPay (_ : Env) (_ : Event) (a : MVal) (_ : Env) : Prop := a = MVal.in2 MVal.unit

lemma NothingQ.ne_tail {B} {η : Heap} {t} : NothingQ B η t → ∀ a, t ≠ MVal.tail a := by
  rintro (⟨e, rfl⟩ | ⟨l, rfl⟩) a h
  · have := congrArg Subtype.val h
    simp [MVal.appE, MVal.delay, MVal.tail] at this
  · exact MVal.mapTail_ne_tail h

/-- The tails `map (λ _ . nothing)` builds rebuild themselves, with head `nothing`. -/
lemma Rebuilds.nothing {B} : Rebuilds B (NothingQ B) NothingPay := by
  intro t ε ε' e w _ hQ R
  rcases hQ with ⟨d, rfl⟩ | ⟨l, rfl⟩
  · obtain ⟨v', ε₁, -, R₂⟩ := Adv.appE_inv R
    obtain ⟨a, ε₂, Rv, Rb⟩ := Eval.app_lam_inv R₂
    obtain ⟨rfl, rfl⟩ := Eval.value_inv Rv
    obtain ⟨l, -, rfl, -, rfl, rfl⟩ := Eval.mapBodyNothing_inv Rb
    exact ⟨_, _, _, rfl, .inr ⟨l, rfl⟩, rfl, rfl⟩
  · obtain ⟨v', ε₁, R₁, R₂⟩ := Adv.appE_inv R
    obtain ⟨rfl, rfl⟩ := Adv.tail_inv R₁
    obtain ⟨f', ε₂, Rf, Rb⟩ := Eval.app_val_inv (a := MVal.loc l) R₂
    obtain ⟨hf, rfl⟩ := Prod.mk.inj
      (Eval.determ Rf (Eval.mapStep_app (B := B) Term.nothingFn_closed IsMValue.lam))
    cases MVal.lam_inj hf
    obtain ⟨l', -, hl, -, rfl, rfl⟩ := Eval.mapBodyNothing_inv (v := MVal.loc l) Rb
    exact ⟨_, _, _, rfl, .inr ⟨l', rfl⟩, rfl, rfl⟩

----------------------------------------------
-- `watch (m :: (map (λ _ . nothing) ▹ d))` --
----------------------------------------------

/-- **`watch` of a signal built by `map (λ _ . nothing)` against `never`**: every update of
the signal has head `nothing`, so its `watch` never fires. -/
lemma VRel.watch_nothing {A : Typ} (hA : A.Closed) :
    ∀ {j W} {m c : Loc}, W.ε₁.now.BuiltBy (A ⨁ 𝟭) (NothingQ (A ⨁ 𝟭)) m c →
    VRel j (Ⓔ A) W (MVal.watch m) MVal.never := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ n ih =>
  intro W m c H
  obtain ⟨s, hm, hty⟩ := H.lookup
  refine VRel.delayE_def.mpr ⟨.watch (.loc (by simp [Heap.type_lookup, hm, hty])), .never hA,
    fun j hj τ P T => ?_⟩
  obtain ⟨_, _, -, -, -, out⟩ := H.tick Rebuilds.nothing (fun _ h => h) NothingQ.ne_tail
    T.tick₁ T.valid.1 T.wf.env₁ hm
  obtain ⟨quiet, H'⟩ : (MVal.watch m).tickedOn P.ε₁.now τ.ev₁ = false ∧
      ∃ c', P.ε₁.now.BuiltBy (A ⨁ 𝟭) (NothingQ (A ⨁ 𝟭)) m c' := by
    rcases out with ⟨-, ⟨_, lm, hr⟩, H'⟩ | ⟨e, -, -, a, σ₁, _, rfl, -, lm, H'⟩
    · exact ⟨by rw [MVal.watch_tickedOn lm, hr]; rfl, _, H'⟩
    · exact ⟨by rw [MVal.watch_tickedOn lm]; simp, _, H'⟩
  obtain ⟨c', H'⟩ := H'
  refine ⟨by rw [quiet, MVal.tickedOn_never], fun e₁ e₂ hτ h => ?_, ih j hj H'⟩
  subst hτ
  exact absurd (quiet.symm.trans h) (by decide)

/-- **`watch (m :: (map (λ _ . nothing) ▹ d)) = never`.** The left alone allocates the
signal. -/
theorem LogEq.watch_nothing {Δ Γ i A B m d} : A.Closed → B.Closed → Ctx.Closed Γ →
    Γ ⊢[Δ] Term.var m ⦂ A ⨁ 𝟭 → Γ ⊢[Δ] Term.var d ⦂ Ⓔ (.sig B) →
    LogEq Δ Γ i (Term.watch (Term.sig (A ⨁ 𝟭) (Term.var m)
        (Term.app (Term.app Term.fmapE (Term.app (Term.map (A ⨁ 𝟭)) Term.nothingFn))
          (Term.var d))))
      Term.never (Ⓔ A) := by
  intro hA hB hΓ Tm Td
  intro j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨p₁, -, -⟩ := var_rel Tm hΓ hW hΔ C
  obtain ⟨q₁, -, -⟩ := var_rel Td hΓ hW hΔ C
  have TL := C.subsL hΓ hΔ (.watch (.sig Tm (.app (.app (HasType.fmapE (.sig hB)
    (.sig (.sum hA .unit))) (.app (HasType.map hB (.sum hA .unit)) (HasType.nothingFn hA hB)))
    Td)))
  generalize Term.var m = vm at p₁ TL ⊢
  generalize Term.var d = vd at q₁ TL ⊢
  have hs₁ : (Term.watch (Term.sig (A ⨁ 𝟭) vm (Term.app (Term.app Term.fmapE
      (Term.app (Term.map (A ⨁ 𝟭)) Term.nothingFn)) vd))).subs γ₁ 0 =
      Term.watch (Term.sig (A ⨁ 𝟭) (vm.subs γ₁ 0) (Term.app (Term.app Term.fmapE
        (Term.app (Term.map (A ⨁ 𝟭)) Term.nothingFn)) (vd.subs γ₁ 0))) := by
    simp [Term.subs, Term.map_closed.subs, Term.fmapE_closed.subs]
  rw [hs₁] at TL ⊢
  have Rf : (Term.app (Term.app Term.fmapE (Term.app (Term.map (A ⨁ 𝟭)) Term.nothingFn))
      (vd.subs γ₁ 0), W.ε₁) ⇓
      ((MVal.delay (Term.lam (Term.mapBodyF (A ⨁ 𝟭) Term.nothingFn))).appE ⟨_, q₁⟩, W.ε₁) := by
    refine .app (.app (.value IsMValue.lam) (Eval.map_app IsMValue.lam) (.value IsMValue.lam))
      (.value q₁) ?_
    show (Term.appE (Term.delay ((Term.lam (Term.mapBodyF (A ⨁ 𝟭) Term.nothingFn)).subs
      [vd.subs γ₁ 0] 0)) ((Term.var 0).subs [vd.subs γ₁ 0] 0), W.ε₁) ⇓ _
    rw [(Term.mapBodyF_closed Term.nothingFn_closed).subs]
    exact .value (IsMValue.appE IsMValue.delay q₁)
  have R := Eval.watch (Eval.sig (A := A ⨁ 𝟭) (.value p₁) Rf)
  have X := World.Ext.onlyL hW TL R
  refine TRel.intro (W' := W.onlyL _) R (.value IsMValue.never) X
    (VRel.watch_nothing hA (c := W.σ₁.alloc) ?_)
  have lk := Store.lookup_insert W.σ₁.alloc
    (⟨A ⨁ 𝟭, ⟨_, p₁⟩, false,
      (MVal.delay (Term.lam (Term.mapBodyF (A ⨁ 𝟭) Term.nothingFn))).appE ⟨_, q₁⟩⟩ : Sig) W.σ₁
    W.σ₁.alloc_fresh
  exact ⟨_, _, lk, rfl, lk, .inl ⟨_, rfl⟩, .inl rfl⟩

end Equality
