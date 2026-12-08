import Rizzo.Equality.StoredTails
import Rizzo.Equality.Beta

/-!
Validity of the owned-equality rule `keepS`, through its body at `x :: z`, which
allocates the kept signal again; `tail_sig` under `▹` and `select` gives the right-hand
side. The signals `ℓ` and `l₀` the two sides allocate are owned by the pair, not by an
island (`OwnRel.keepG`). When only `u` fires, `ℓ` is handed to a new island
(`keep_handover`); as it can go to one island only, the continuation uses `y` once.
-/

open Typ Term

namespace Equality

-----------------------------------
-- The body of `keepS`           --
-----------------------------------

/-- The body of `keepS` at `x :: z`: `mapLeft (λ a . f a (x :: z)) ▹ select u (tail (x :: z))`. -/
def keepSMid (A : Typ) (f u x z : Nat) : Term :=
  app (app fmapE (app mapLeft
      (lam (app (app (var (f + 1)) x₀) (sig A (var (x + 1)) (var (z + 1)))))))
    (select (var u) (tail (sig A (var x) (var z))))

-----------------------------------
-- Running the continuation      --
-----------------------------------

private lemma closed_loc {l} : (Term.loc l).Closed := by
  simp [Term.Closed, Term.ClosedAt]

/-- `λ a . g a y`, for closed `g` and `y`. -/
def keepFn (g y : Term) : Term := lam (app (app g x₀) y)

lemma _root_.HasType.keepFn {H Δ B Y C g y} : B.Closed → (⊢[Δ, H] g ⦂ B ⟶ Y ⟶ C) →
    (⊢[Δ, H] y ⦂ Y) → ⊢[Δ, H] keepFn g y ⦂ B ⟶ C :=
  fun hB Tg Ty => .lam hB (.app (.app (HasType.weaken (Γ' := [B]) Tg) (.var rfl))
    (HasType.weaken (Γ' := [B]) Ty))

lemma keepFn_closed {g y : Term} : g.Closed → y.Closed → (keepFn g y).Closed := by
  intro hg hy
  exact ⟨⟨hg.mono (Nat.zero_le _), Nat.zero_lt_one⟩, hy.mono (Nat.zero_le _)⟩

/-- Applied to `b`, it runs `g b y`. -/
lemma keepFn_app {g y : Term} {b w : MVal} {ε ε'} : g.Closed → y.Closed →
    (app (app g b.val) y, ε) ⇓ (w, ε') → (app (keepFn g y) b.val, ε) ⇓ (w, ε') := by
  intro hg hy R
  refine Eval.app_lam_val b.property ?_
  show (Term.app (Term.app (g.subs [b.val] 0) ((Term.var 0).subs [b.val] 0)) (y.subs [b.val] 0),
    ε) ⇓ _
  rw [Term.Closed.subs hg, Term.Closed.subs hy]
  exact R

/-- The value of `mapLeft s`, for a value `s`. -/
def mapLeftK (s : Term) : Term :=
  (lam (case x₀ (case x₀ (in1 (in1 (app (var 3) x₀))) (in1 (in2 x₀))) (in2 x₀))).subs [s] 0

lemma mapLeftK_closed {s : Term} : s.Closed → (mapLeftK s).Closed :=
  fun hs => Term.ClosedAt.subs (i := 0) (γ := [s]) (by simpa using hs)
    (by simp [Term.ClosedAt])

lemma _root_.Eval.mapLeft {s ε} (hs : IsMValue s) :
    (app Term.mapLeft s, ε) ⇓ (⟨mapLeftK s, IsMValue.lam⟩, ε) :=
  .app (.value IsMValue.lam) (.value hs) (.value IsMValue.lam)

lemma _root_.HasType.mapLeftK {H Δ A B C s} : A.Closed → B.Closed → C.Closed →
    (⊢[Δ, H] s ⦂ A ⟶ C) → ⊢[Δ, H] mapLeftK s ⦂ ((A ⨁ B) ⨁ (A ⨂ B)) ⟶ ((C ⨁ B) ⨁ (A ⨂ B)) := by
  intro hA hB hC Ts
  have T := HasType.mapLeft (H := H) (Δ := Δ) (Γ := []) hA hB hC
  rw [Term.mapLeft] at T
  cases T with
  | lam _ T => exact HasType.subs_top (.cons Ts .nil) T

/-- `mapLeftK s` applied to `left b` runs `left (s b)`. -/
lemma mapLeftK_left {s : Term} {b w : MVal} {ε ε'} : s.Closed → b.val.Closed →
    (Term.app s b.val, ε) ⇓ (w, ε') →
    (Term.app (mapLeftK s) (Term.in1 (Term.in1 b.val)), ε) ⇓ (MVal.in1 (MVal.in1 w), ε') := by
  intro hs hb R
  have hδ : ∀ v ∈ [s], v.Closed := by simpa using hs
  have h1 : (Term.in1 b.val).Closed := by simpa [Term.Closed, Term.ClosedAt] using hb
  have h2 : (Term.in1 (Term.in1 b.val)).Closed := by simpa [Term.Closed, Term.ClosedAt] using h1
  refine Eval.lam_val hδ (IsMValue.in1 (IsMValue.in1 b.property)) ?_
  refine Eval.case_lam_in1 hδ (IsMValue.in1 b.property) h1 ?_
  refine Eval.case_lam_in1 (List.forall_mem_cons.2 ⟨h2, hδ⟩) b.property hb ?_
  exact .in1 (.in1 R)

/-- Applied to `right z`, it returns `right z`. -/
lemma mapLeftK_right {s : Term} {z : MVal} {ε} : s.Closed → z.val.Closed →
    (Term.app (mapLeftK s) (Term.in1 (Term.in2 z.val)), ε) ⇓ (MVal.in1 (MVal.in2 z), ε) := by
  intro hs hz
  have hδ : ∀ v ∈ [s], v.Closed := by simpa using hs
  have h1 : (Term.in2 z.val).Closed := by simpa [Term.Closed, Term.ClosedAt] using hz
  have h2 : (Term.in1 (Term.in2 z.val)).Closed := by simpa [Term.Closed, Term.ClosedAt] using h1
  refine Eval.lam_val hδ (IsMValue.in1 (IsMValue.in2 z.property)) ?_
  refine Eval.case_lam_in1 hδ (IsMValue.in2 z.property) h1 ?_
  refine Eval.case_lam_in2 (List.forall_mem_cons.2 ⟨h2, hδ⟩) z.property hz ?_
  exact Eval.value (MVal.in1 (MVal.in2 z)).property

/-- Applied to `both p`, it returns `both p`. -/
lemma mapLeftK_both {s : Term} {p : MVal} {ε} : s.Closed → p.val.Closed →
    (Term.app (mapLeftK s) (Term.in2 p.val), ε) ⇓ (MVal.in2 p, ε) := by
  intro hs hp
  have hδ : ∀ v ∈ [s], v.Closed := by simpa using hs
  refine Eval.lam_val hδ (IsMValue.in2 p.property) (Eval.case_lam_in2 hδ p.property hp ?_)
  exact Eval.value (MVal.in2 p).property

-----------------------------------
-- Evaluating the sides          --
-----------------------------------

/-- The variable `n` of the context, below `k` binders and the substituted `w`. -/
private lemma subs_var_cons {γ : List Term} {w : Term} {m n k : Nat} (h : n < γ.length)
    (e : m = k + (n + 1)) : (Term.var m).subs (w :: γ) k = (Term.var n).subs γ 0 := by
  subst e
  rw [Term.subs_var_add (u := γ[n]) (by simp [h]), Term.subs_var_zero (t := γ[n]) (by simp [h])]

/-- The variable `n` of the context, below `k` binders. -/
private lemma subs_var_under {γ : List Term} {m n k : Nat} (h : n < γ.length)
    (e : m = k + n) : (Term.var m).subs γ k = (Term.var n).subs γ 0 := by
  subst e
  rw [Term.subs_var_add (u := γ[n]) (by simp [h]), Term.subs_var_zero (t := γ[n]) (by simp [h])]

/-- Evaluating the left-hand side: `delay K ⧁ select u' (tail l)`, with `l` for `y` in `K`. -/
lemma _root_.Eval.keepSL {A f u x z} {γ : List Term} {ε ε' l} (hγ : ∀ v ∈ γ, v.Closed)
    (hf : f < γ.length) (hu : u < γ.length) (pu : IsMValue ((Term.var u).subs γ 0))
    (hfc : ((Term.var f).subs γ 0).Closed) :
    (Term.sig A ((Term.var x).subs γ 0) ((Term.var z).subs γ 0), ε) ⇓ (MVal.loc l, ε') →
    ((keepSL A (.var f) (.var u) x z).subs γ 0, ε) ⇓
      ((MVal.delay (mapLeftK (keepFn ((Term.var f).subs γ 0) (loc l)))).appE
        (MVal.select ⟨(Term.var u).subs γ 0, pu⟩ (MVal.tail l)), ε') := by
  intro Rsig
  refine .app (.value IsMValue.lam) Rsig ?_
  rw [Term.sub, Term.subs_subs_closed hγ]
  show (Term.app (Term.app fmapE (Term.app mapLeft (Term.lam (Term.app (Term.app
      ((Term.var (f + 2)).subs (Term.loc l :: γ) 1) x₀) (Term.loc l)))))
    (Term.select ((Term.var (u + 1)).subs (Term.loc l :: γ) 0) (Term.tail (Term.loc l))), ε') ⇓ _
  rw [subs_var_cons (m := f + 2) (k := 1) hf (by omega),
    subs_var_cons (m := u + 1) (k := 0) hu (by omega)]
  exact Eval.fmapE_app (mapLeftK_closed (keepFn_closed hfc closed_loc)) (Eval.mapLeft IsMValue.lam)
    (.select (.value pu) (.value IsMValue.tail))

/-- Evaluating the body at `x :: z`: `delay K ⧁ select u' (tail l)`, with the term `x :: z`
for `y` in `K`. -/
lemma _root_.Eval.keepSMid {A f u x z} {γ : List Term} {ε ε' l} (hf : f < γ.length)
    (hx : x < γ.length) (hz : z < γ.length) (pu : IsMValue ((Term.var u).subs γ 0))
    (hfc : ((Term.var f).subs γ 0).Closed)
    (hy : (Term.sig A ((Term.var x).subs γ 0) ((Term.var z).subs γ 0)).Closed) :
    (Term.tail (Term.sig A ((Term.var x).subs γ 0) ((Term.var z).subs γ 0)), ε) ⇓
      (MVal.tail l, ε') →
    ((keepSMid A f u x z).subs γ 0, ε) ⇓
      ((MVal.delay (mapLeftK (keepFn ((Term.var f).subs γ 0)
          (Term.sig A ((Term.var x).subs γ 0) ((Term.var z).subs γ 0))))).appE
        (MVal.select ⟨(Term.var u).subs γ 0, pu⟩ (MVal.tail l)), ε') := by
  intro Rtl
  show (Term.app (Term.app fmapE (Term.app mapLeft (Term.lam (Term.app (Term.app
      ((Term.var (f + 1)).subs γ 1) x₀) (Term.sig A ((Term.var (x + 1)).subs γ 1)
        ((Term.var (z + 1)).subs γ 1))))))
    (Term.select ((Term.var u).subs γ 0)
      (Term.tail (Term.sig A ((Term.var x).subs γ 0) ((Term.var z).subs γ 0)))), ε) ⇓ _
  rw [subs_var_under (m := f + 1) (k := 1) hf (by omega),
    subs_var_under (m := x + 1) (k := 1) hx (by omega),
    subs_var_under (m := z + 1) (k := 1) hz (by omega)]
  exact Eval.fmapE_app (mapLeftK_closed (keepFn_closed hfc hy)) (Eval.mapLeft IsMValue.lam)
    (.select (.value pu) Rtl)

-----------------------------------------
-- The two owned signals, at a tick    --
-----------------------------------------

/-- **The two owned signals were updated**: their advances (from the once-relation of
their stored tails) are the machines' own, and their result joins the tick world
(`World.merge`), where the two signals are related. -/
theorem keep_fired {A j k} {W X P M : World} {A₁ A₂ ℓ l₀} {e₁ e₂ : Event} {h₁ h₂ τ₁ τ₂ : MVal}
    {b₁ b₂} (hk : k < j) (hX : X.Wf j) (hXW : X.le W) (bel₁ : X.ε₁.now.le (W.ε₁.now.below ℓ))
    (bel₂ : X.ε₂.now.le (W.ε₂.now.below l₀)) (O : OnceRel j (.sig A) X τ₁ τ₂)
    (hℓ : W.ε₁.now.lookup ℓ = some ⟨A, h₁, b₁, τ₁⟩)
    (hl₀ : W.ε₂.now.lookup l₀ = some ⟨A, h₂, b₂, τ₂⟩) (hP : P.Wf k)
    (S : Seen (Tick k) W (some ℓ) (some l₀) (.both e₁ e₂) P M A₁ A₂)
    (htk : τ₁.ticked M.ε₁.now e₁.chan = true) :
    ∃ J : World, J.ε₁ = P.ε₁ ∧ J.ε₂ = P.ε₂ ∧
      World.ExtK (World.Wf k) M A₁ A₂ (some ℓ) (some l₀) P J ∧
      VRel k (.sig A) J (MVal.loc ℓ) (MVal.loc l₀) := by
  obtain ⟨pℓ, -, -⟩ := S.own₁
  obtain ⟨pl, -, -⟩ := S.own₂
  have TM : Tick k X (.both e₁ e₂) M := by
    exact S.tick X hXW (by simpa using bel₁) (by simpa using bel₂) hX.mem
  obtain ⟨ag, adv, -⟩ := (OnceRel_def.mp O).2.2 k hk _ M TM
  obtain ⟨z₁, z₂, Y, XY, R₁, R₂, Vz⟩ := adv e₁ e₂ rfl htk
  have htk₂ : τ₂.ticked M.ε₂.now e₂.chan = true := by
    have h : τ₁.ticked M.ε₁.now e₁.chan = τ₂.ticked M.ε₂.now e₂.chan := ag
    rw [← h]; exact htk
  obtain ⟨l₁', s₁', B₁, L₁, lk₁⟩ := pℓ.upd hℓ rfl htk
  obtain ⟨l₂', s₂', B₂, L₂, lk₂⟩ := pl.upd hl₀ rfl htk₂
  have B₁' : (τ₁, M.ε₁) [e₁]⇘ (MVal.loc l₁', A₁) := B₁
  have B₂' : (τ₂, M.ε₂) [e₂]⇘ (MVal.loc l₂', A₂) := B₂
  have d₁ := Adv.determ R₁ B₁'
  have d₂ := Adv.determ R₂ B₂'
  simp only [Prod.mk.injEq] at d₁ d₂
  obtain ⟨rfl, hY₁⟩ := d₁
  obtain ⟨rfl, hY₂⟩ := d₂
  have L₁' : Y.ε₁.now.lookup l₁' = some s₁' := by rw [hY₁]; exact L₁
  have L₂' : Y.ε₂.now.lookup l₂' = some s₂' := by rw [hY₂]; exact L₂
  have hYn₁ : Y.ε₁.now.le P.ε₁.now := by rw [hY₁]; exact pℓ.now.trans Heap.below_le
  have hYn₂ : Y.ε₂.now.le P.ε₂.now := by rw [hY₂]; exact pl.now.trans Heap.below_le
  have hYc₁ : Y.ε₁.chans.le P.ε₁.chans := by rw [hY₁]; exact pℓ.chans
  have hYc₂ : Y.ε₂.chans.le P.ε₂.chans := by rw [hY₂]; exact pl.chans
  obtain ⟨J, eJ₁, eJ₂, hPJ, hYJ, hJ, hJρ, hJi⟩ := World.merge (E₁ := P.ε₁) (E₂ := P.ε₂) hP S.le XY
    (AList.refl _) (AList.refl _) (AList.refl _) (AList.refl _) hYn₁ hYn₂ hYc₁ hYc₂ hP.env₁
    hP.env₂
    (fun c₁ c₂ hb hc => S.chan₁ hb (by
      have h : c₁ ∈ Y.ε₁.chans := hc
      rwa [hY₁] at h))
    (fun c₁ c₂ hb hc => S.chan₂ hb (by
      have h : c₂ ∈ Y.ε₂.chans := hc
      rwa [hY₂] at h))
    (fun ι hι x hx hY => (S.isl₁ ι hι x hx).2 (by
      have h : x ∈ Y.ε₁.now := hY
      rwa [hY₁] at h))
    (fun ι hι x hx hY => (S.isl₂ ι hι x hx).2 (by
      have h : x ∈ Y.ε₂.now := hY
      rwa [hY₂] at h))
  refine ⟨J, eJ₁, eJ₂, ⟨hPJ, ⟨fun c₁ c₂ hb => ?_, fun ι hι => ?_⟩, hJ⟩, ?_⟩
  · rcases (hJρ c₁ c₂).mp hb with hb | hb
    · exact .inl hb
    · rcases XY.fresh.chan hb with hm | ⟨n₁, n₂⟩
      · exact .inl (S.bij hm)
      · obtain ⟨_, t₁, t₂⟩ := XY.wf.ch.typed hb
        have c₁m : c₁ ∈ Y.ε₁.chans := AList.lookup_isSome.mp (by rw [World.ε₁_chans, t₁]; rfl)
        have c₂m : c₂ ∈ Y.ε₂.chans := AList.lookup_isSome.mp (by rw [World.ε₂_chans, t₂]; rfl)
        rw [hY₁] at c₁m
        rw [hY₂] at c₂m
        exact .inr ⟨.inr ⟨c₁m, n₁⟩, .inr ⟨c₂m, n₂⟩⟩
  · rcases (hJi ι).mp hι with hι | hι
    · exact .inl hι
    · rcases XY.fresh.isl ι hι with hm | ⟨n₁, n₂⟩
      · exact .inl (S.isl ι hm)
      · refine .inr ⟨fun x hx => .inr (.inr ⟨?_, n₁ x hx⟩), fun x hx => .inr (.inr ⟨?_, n₂ x hx⟩)⟩
        · have h := XY.wf.mem_locs₁ ι hι x hx
          rwa [hY₁] at h
        · have h := XY.wf.mem_locs₂ ι hι x hx
          rwa [hY₂] at h
  · -- the two signals
    obtain ⟨k₁, k₂, r₁, r₂, q₁, q₂, hr₁, hr₂, ty₁, ty₂, hhd, hlk⟩ := VRel.sig_def.mp Vz
    cases q₁
    cases q₂
    rw [L₁', Option.some.injEq] at hr₁
    rw [L₂', Option.some.injEq] at hr₂
    subst hr₁
    subst hr₂
    have lkJ₁ : J.ε₁.now.lookup ℓ = some (s₁'.tickAt Y.ε₁.now l₁') := by
      rw [eJ₁, hY₁]; exact lk₁
    have lkJ₂ : J.ε₂.now.lookup l₀ = some (s₂'.tickAt Y.ε₂.now l₂') := by
      rw [eJ₂, hY₂]; exact lk₂
    obtain ⟨q₁, hq₁⟩ := Heap.tailOf_eq_tail Y.ε₁.now l₁'
    obtain ⟨q₂, hq₂⟩ := Heap.tailOf_eq_tail Y.ε₂.now l₂'
    have g₁ := World.Linked.tailOfL XY.wf.nowL (mem_now_of_lookup L₁') hlk
    rw [hq₁] at g₁
    have g₂ := World.Linked.tailOfR XY.wf.nowR (mem_now_of_lookup L₂') g₁
    rw [hq₂] at g₂
    exact VRel.sig_def.mpr ⟨ℓ, l₀, _, _, rfl, rfl, lkJ₁, lkJ₂, ty₁, ty₂, hhd.mono hYJ,
      World.Linked.stepL lkJ₁ (by show Y.ε₁.now.tailOf l₁' = _; exact hq₁)
        (World.Linked.stepR lkJ₂ (by show Y.ε₂.now.tailOf l₂' = _; exact hq₂) (g₂.mono hYJ))⟩

/-- **The left's owned signal is handed over to an island**: the right allocates a
signal with stored tail `τ₂` again, and `ℓ` and it become the holders of a new island,
so their `tail`s are linked. -/
theorem keep_handover {A k} {W P P₁ M : World} {A₁ A₂ ℓ l₀ τ} {s₁ : Sig} {h' τ₂ : MVal} {σ' : Store}
    {Δ'} (S : Seen (Tick k) W (some ℓ) (some l₀) τ P M A₁ A₂) (hM : M.Wf k) (X₁ : World.Ext k P P₁)
    (lkℓ : P.ε₁.now.lookup ℓ = some s₁) (hty : s₁.type = A) (O : OnceRel k (.sig A) M s₁.tail τ₂)
    (hn : P₁.ε₂.now.le σ'.now) (hc : P₁.Δ₂.le Δ')
    (hε : ⊢ (σ'.insert σ'.alloc ⟨A, h', false, τ₂⟩ σ'.alloc_fresh ⧸ Δ') ⦂Env) :
    ∃ J : World, J.ε₁ = P₁.ε₁ ∧
      J.ε₂ = (σ'.insert σ'.alloc ⟨A, h', false, τ₂⟩ σ'.alloc_fresh ⧸ Δ') ∧ P₁.le J ∧
      World.ExtK (World.Wf k) M A₁ A₂ (some ℓ) (some l₀) P J ∧
      J.Linked A (MVal.tail ℓ) (MVal.tail σ'.alloc) := by
  obtain ⟨pℓ, gn, -⟩ := S.own₁
  have fr : σ'.alloc ∉ σ'.now := Store.alloc_not_mem_now _
  have lk' : (σ'.insert σ'.alloc ⟨A, h', false, τ₂⟩ σ'.alloc_fresh).now.lookup σ'.alloc =
      some ⟨A, h', false, τ₂⟩ := Store.lookup_insert _ _ _ (Store.alloc_fresh _)
  have hins : σ'.now.le (σ'.insert σ'.alloc ⟨A, h', false, τ₂⟩ σ'.alloc_fresh).now :=
    (Store.le.insert _ _ _ (Store.alloc_fresh _)).now
  have XQ : World.Ext k P₁
      (P₁.onlyR (σ'.insert σ'.alloc ⟨A, h', false, τ₂⟩ σ'.alloc_fresh ⧸ Δ')) :=
    World.Ext.onlyR_of' X₁.wf (hn.trans hins) hc hε
  let ι : Island := ⟨ℓ, σ'.alloc, A, M, none, none⟩
  let J : World := ⟨P₁.σ₁, σ'.insert σ'.alloc ⟨A, h', false, τ₂⟩ σ'.alloc_fresh,
    ⟨P₁.Δ₁, Δ', P₁.ρ⟩, ι :: P₁.isl⟩
  have hQJ : (P₁.onlyR (σ'.insert σ'.alloc ⟨A, h', false, τ₂⟩ σ'.alloc_fresh ⧸ Δ')).le J :=
    ⟨AList.refl _, AList.refl _, AList.refl _, AList.refl _, ChanRen.Le.refl _,
      fun _ h => List.mem_cons_of_mem _ h⟩
  have hP₁J : P₁.le J := XQ.toLe.trans hQJ
  have hPJ : P.le J := X₁.toLe.trans hP₁J
  have lkJ : J.ε₁.now.lookup ℓ = some s₁ := AList.le.lookup hPJ.now₁ lkℓ
  have hj : ι.Justified (OwnRel k) J :=
    { le := S.le.trans hPJ
      below₁ := (gn.trans pℓ.now).trans (Heap.below_mono hPJ.now₁)
      below₂ := by
        have e : J.ε₂.now.below σ'.alloc = σ'.now := Heap.below_cons (p := fr)
        show M.ε₂.now.le (J.ε₂.now.below σ'.alloc)
        rw [e]
        exact (S.le.now₂.trans X₁.now₂).trans hn
      own₁ := fun _ h => by simp [ι] at h
      own₂ := fun _ h => by simp [ι] at h
      tails := ⟨s₁, _, lkJ, lk', hty, rfl, O⟩ }
  have hι₁ : ∀ x ∈ ι.locs₁, x = ℓ := fun x hx => by simpa [ι, IslandOf.locs₁] using hx
  have hι₂ : ∀ x ∈ ι.locs₂, x = σ'.alloc := fun x hx => by simpa [ι, IslandOf.locs₂] using hx
  have hJ : J.Wf k :=
    World.WfAt.cons_island (ι := ι) XQ.wf hQJ X₁.wf.env₁ hε XQ.wf.ch
      (fun κ hκ => by
        rcases List.mem_cons.mp hκ with rfl | h
        · exact .inl rfl
        · exact .inr h) hj hM
      (fun x hx κ hκ hx' => by
        obtain rfl := hι₁ x hx
        rcases X₁.fresh.isl κ hκ with h | ⟨n, -⟩
        · exact (S.isl₁ κ h x hx').1 rfl
        · exact n x hx' pℓ.mem)
      (fun x hx κ hκ hx' => by
        obtain rfl := hι₂ x hx
        exact fr (AList.le.mem hn (X₁.wf.mem_locs₂ κ hκ _ hx')))
  refine ⟨J, rfl, rfl, hP₁J, ⟨hPJ, ⟨fun κ₁ κ₂ hb => ?_, fun κ hκ => ?_⟩, hJ⟩,
    World.Linked.of_island (ι := ι) List.mem_cons_self (mem_now_of_lookup lkJ)
      (mem_now_of_lookup lk')⟩
  · rcases X₁.fresh.chan hb with hb' | ⟨n₁, n₂⟩
    · exact .inl hb'
    · exact .inr ⟨.inl n₁, .inl n₂⟩
  · rcases List.mem_cons.mp hκ with rfl | h
    · refine .inr ⟨fun x hx => .inr (.inl ?_), fun x hx => .inl fun m => ?_⟩
      · obtain rfl := hι₁ x hx
        rfl
      · obtain rfl := hι₂ x hx
        exact fr (AList.le.mem (X₁.now₂.trans hn) m)
    · rcases X₁.fresh.isl κ h with h' | ⟨n₁, n₂⟩
      · exact .inl h'
      · exact .inr ⟨fun x hx => .inl (n₁ x hx), fun x hx => .inl (n₂ x hx)⟩


-----------------------------------------
-- The invariant, across ticks         --
-----------------------------------------

/-- **The `Ⓔ`-values of `keepS`**: `delay K ⧁ select a₁ (tail ℓ)` and
`delay K ⧁ select a₂ (tail l₀)`, `K` the value of `mapLeft (λ a . g a y)`, are related
stored tails owning `ℓ` and `l₀`, given related `g`, `a` and stored tails of `ℓ`, `l₀`
related once in a world `X` below both. The left holds the value `y₁` for `y`, the right
the term `y₂`; `hand` relates them once `y₂` has allocated a signal linked to `ℓ`. -/
theorem OwnRel.keepG {Δ Γ} {A B C Y : Typ} {γ₁ γ₂ : List Term} {ℓ l₀}
    {h₁ h₂ τ₁ τ₂ a₁ a₂ g₁ g₂ y₁ : MVal} {y₂} (hA : A.Closed) (hB : B.Closed) (hC : C.Closed)
    (hY : Y.Closed) (Inv : Nat → World → Prop) :
    (∀ {j k : Nat} {X M : World} {τ : TickEv}, k < j → Inv j X → Tick k X τ M →
      Inv k M) →
    (∀ {W : World} {b : Bool}, W.ε₁.now.lookup ℓ = some ⟨A, h₁, b, τ₁⟩ →
      ⊢[W.Δ₁, W.ε₁.now.type] y₁.val ⦂ Y) →
    (∀ {j : Nat} {W : World}, W.Over Δ → CRel j Γ W γ₁ γ₂ →
      ⊢[W.Δ₂, W.ε₂.now.type] y₂ ⦂ Y) →
    (∀ {k : Nat} {P₁ M : World}, P₁.Wf k → P₁.Over Δ → CRel k Γ P₁ γ₁ γ₂ → M.le P₁ →
      Inv k M → ∃ (y₂' h' : MVal) (σ' : Store) (Δ' : ChanCtx),
        (y₂, P₁.ε₂) ⇓ (y₂', σ'.insert σ'.alloc ⟨A, h', false, τ₂⟩ σ'.alloc_fresh ⧸ Δ') ∧
        P₁.ε₂.now.le σ'.now ∧ P₁.Δ₂.le Δ' ∧
        ∀ (J : World) (b : Bool), P₁.le J →
          J.ε₂ = (σ'.insert σ'.alloc ⟨A, h', false, τ₂⟩ σ'.alloc_fresh ⧸ Δ') →
          J.ε₁.now.lookup ℓ = some ⟨A, h₁, b, τ₁⟩ →
          J.Linked A (MVal.tail ℓ) (MVal.tail σ'.alloc) → VRel k Y J y₁ y₂') →
    ∀ (j : Nat) {W X : World} {b₁ b₂ : Bool}, W.Over Δ → CRel j Γ W γ₁ γ₂ →
      VRel j (B ⟶ Y ⟶ C) W g₁ g₂ →
      VRel j (Ⓔ B) W a₁ a₂ → W.ε₁.now.lookup ℓ = some ⟨A, h₁, b₁, τ₁⟩ →
      W.ε₂.now.lookup l₀ = some ⟨A, h₂, b₂, τ₂⟩ → X.Wf j → X.le W →
      X.ε₁.now.le (W.ε₁.now.below ℓ) → X.ε₂.now.le (W.ε₂.now.below l₀) →
      OnceRel j (.sig A) X τ₁ τ₂ → Inv j X →
      OwnRel j ((C ⨁ .sig A) ⨁ (B ⨂ .sig A)) W (some ℓ) (some l₀)
        ((MVal.delay (mapLeftK (keepFn g₁.val y₁.val))).appE (a₁.select (MVal.tail ℓ)))
        ((MVal.delay (mapLeftK (keepFn g₂.val y₂))).appE (a₂.select (MVal.tail l₀))) := by
  intro inv_tick typ₁ typ₂ hand
  have tkO : ∀ {c : Term} {a : MVal} {l : Loc} {η o},
      ((MVal.delay c).appE (a.select (MVal.tail l))).tickedOn η o =
        (a.tickedOn η o || (MVal.tail l).tickedOn η o) := by
    intro c a l η o; rw [MVal.tickedOn_appE, MVal.tickedOn_select]
  have tk : ∀ {c : Term} {a : MVal} {l : Loc} {η κ},
      ((MVal.delay c).appE (a.select (MVal.tail l))).ticked η κ =
        (a.val.ticked η κ || (MVal.tail l).val.ticked η κ) := by
    intro c a l η κ; simp
  have hSA : (Typ.sig A).Closed := .sig hA
  intro j
  induction j using Nat.strong_induction_on with
  | _ n ih =>
  intro W X b₁ b₂ hΔ Cr Vg Va hℓ hl₀ hX hXW bel₁ bel₂ O hI
  have Tℓ : ⊢[W.Δ₁, W.ε₁.now.type] (MVal.tail ℓ).val ⦂ Ⓔ (.sig A) :=
    .tail (.loc (by simp [Heap.type_lookup, hℓ]))
  have Tl₀ : ⊢[W.Δ₂, W.ε₂.now.type] (MVal.tail l₀).val ⦂ Ⓔ (.sig A) :=
    .tail (.loc (by simp [Heap.type_lookup, hl₀]))
  obtain ⟨Ta₁, Ta₂⟩ := Va.typed (.delayE hB)
  obtain ⟨Tg₁, Tg₂⟩ := Vg.typed (.arr hB (.arr hY hC))
  have Ty₁ := typ₁ hℓ
  have Ty₂ := typ₂ hΔ Cr
  have TK₁ := HasType.mapLeftK hB hSA hC (HasType.keepFn hB Tg₁ Ty₁)
  have TK₂ := HasType.mapLeftK hB hSA hC (HasType.keepFn hB Tg₂ Ty₂)
  have hs₁ : (keepFn g₁.val y₁.val).Closed := keepFn_closed Tg₁.closedAt Ty₁.closedAt
  have hs₂ : (keepFn g₂.val y₂).Closed := keepFn_closed Tg₂.closedAt Ty₂.closedAt
  refine OwnRel_def.mpr
    ⟨.appE (.delay TK₁) (.select hB (.sig hA) Ta₁ Tℓ),
      .appE (.delay TK₂) (.select hB (.sig hA) Ta₂ Tl₀), fun k hk τ P M A₁ A₂ T S => ?_⟩
  obtain ⟨pℓ, gn₁, -⟩ := S.own₁
  obtain ⟨pl, gn₂, -⟩ := S.own₂
  obtain ⟨aga, adva, persa⟩ := Va.delayE_obl hk τ P T
  have Vg' : VRel k (B ⟶ Y ⟶ C) P g₁ g₂ := by
    obtain ⟨-, -, -, -, -, -, -, tick⟩ := VRel.arr_def.mp Vg
    exact tick k hk τ P T
  have TM : Tick k X τ M := by
    exact S.tick X hXW (by simpa using bel₁) (by simpa using bel₂) hX.mem
  obtain ⟨agO, -, persO⟩ := (OnceRel_def.mp O).2.2 k hk τ M TM
  have fl₁ : (MVal.tail ℓ).tickedOn P.ε₁.now τ.ev₁ = τ₁.tickedOn M.ε₁.now τ.ev₁ := pℓ.flag hℓ
  have fl₂ : (MVal.tail l₀).tickedOn P.ε₂.now τ.ev₂ = τ₂.tickedOn M.ε₂.now τ.ev₂ := pl.flag hl₀
  have agy : (MVal.tail ℓ).tickedOn P.ε₁.now τ.ev₁ = (MVal.tail l₀).tickedOn P.ε₂.now τ.ev₂ := by
    rw [fl₁, fl₂]; exact agO
  have hΔ' : P.Over Δ := T.over hΔ
  have Cr' : CRel k Γ P γ₁ γ₂ := (Cr.down hk).tick T
  refine ⟨by rw [tkO, tkO, aga, agy], fun e₁ e₂ hτ htk => ?_, fun hnt => ?_⟩
  · subst hτ
    have aga' : a₁.val.ticked P.ε₁.now e₁.chan = a₂.val.ticked P.ε₂.now e₂.chan := aga
    have agy' : (MVal.tail ℓ).val.ticked P.ε₁.now e₁.chan =
        (MVal.tail l₀).val.ticked P.ε₂.now e₂.chan := agy
    have fl₁' : (MVal.tail ℓ).val.ticked P.ε₁.now e₁.chan = τ₁.ticked M.ε₁.now e₁.chan := fl₁
    rw [tk] at htk
    cases hta : a₁.val.ticked P.ε₁.now e₁.chan <;>
      cases hty : (MVal.tail ℓ).val.ticked P.ε₁.now e₁.chan
    · simp [hta, hty] at htk
    · -- only `tail ℓ` fired
      obtain ⟨J, eJ₁, eJ₂, XK, V⟩ :=
        keep_fired hk hX hXW bel₁ bel₂ O hℓ hl₀ T.wf S (fl₁'.symm.trans hty)
      refine ⟨_, _, J, XK, ?_, ?_, VRel.in1 (VRel.in2 V)⟩
      · rw [eJ₁]
        exact .appE (.select2 (by simpa using hty) (by simp [hta]) .tail)
          (mapLeftK_right hs₁ V.closedL)
      · rw [eJ₂]
        exact .appE (.select2 (by simpa [← agy'] using hty) (by simp [← aga', hta]) .tail)
          (mapLeftK_right hs₂ V.closedR)
    · -- only `a` fired: `g c` runs, then `ℓ` is handed over and `g c` applied to `y`
      have hf₁ : τ₁.tickedOn M.ε₁.now (TickEv.both e₁ e₂).ev₁ = false := fl₁.symm.trans hty
      obtain ⟨b, lkℓ⟩ := pℓ.kept hℓ hf₁
      obtain ⟨c₁, c₂, P₁, X₁, Aa₁, Aa₂, Vc⟩ := adva e₁ e₂ rfl hta
      obtain ⟨t₁, t₂, eg₁, eg₂, -, -, happ, -⟩ := VRel.arr_def.mp (Vg'.mono X₁.toLe)
      obtain ⟨k₁, k₂, P₂, E₁, E₂, X₂, Vk⟩ :=
        (happ k le_rfl P₁ (World.le.refl _) X₁.wf c₁ c₂ Vc).elim
      have X₁₂ := X₁.trans X₂
      have Cr₂ : CRel k Γ P₂ γ₁ γ₂ := Cr'.mono X₁₂.toLe
      have hΔ₂ : P₂.Over Δ := hΔ'.mono X₁₂.toLe
      obtain ⟨y₂', h', σ', Δ', Ry₂, hn, hc, hV⟩ :=
        hand X₂.wf hΔ₂ Cr₂ (S.le.trans X₁₂.toLe) (inv_tick hk hI TM)
      have hε := IsEnv.eval X₂.wf.env₂ (typ₂ hΔ₂ Cr₂) Ry₂
      obtain ⟨J, eJ₁, eJ₂, hP₂J, XK, hlk⟩ :=
        keep_handover S TM.wf X₁₂ lkℓ rfl (persO hf₁) hn hc hε
      have Vy : VRel k Y J y₁ y₂' :=
        hV J b hP₂J eJ₂ (by rw [eJ₁]; exact AList.le.lookup X₁₂.now₁ lkℓ) hlk
      obtain ⟨s₁, s₂, ek₁, ek₂, -, -, happ', -⟩ := VRel.arr_def.mp (Vk.mono hP₂J)
      obtain ⟨r₁, r₂, J', F₁, F₂, XJ, Vr⟩ :=
        (happ' k le_rfl J (World.le.refl _) XK.wf y₁ y₂' Vy).elim
      refine ⟨_, _, J', XK.trans_extW XJ, ?_, ?_, VRel.in1 (VRel.in1 Vr)⟩
      · refine .appE (.select1 (by simpa using hta) (by simp [hty]) Aa₁)
          (mapLeftK_left hs₁ Vc.closedL (keepFn_app Tg₁.closedAt Ty₁.closedAt ?_))
        rw [eg₁] at Tg₁ ⊢
        rw [ek₁] at E₁
        exact .app (.app (.value IsMValue.lam) (.value c₁.property) E₁) (.value y₁.property)
          (by rw [← eJ₁]; exact F₁)
      · refine .appE (.select1 (by simpa [← aga'] using hta) (by simp [← agy', hty]) Aa₂)
          (mapLeftK_left hs₂ Vc.closedR (keepFn_app Tg₂.closedAt Ty₂.closedAt ?_))
        rw [eg₂] at Tg₂ ⊢
        rw [ek₂] at E₂
        rw [eJ₂] at F₂
        exact .app (.app (.value IsMValue.lam) (.value c₂.property) E₂) Ry₂ F₂
    · -- both fired
      obtain ⟨c₁, c₂, P₁, X₁, Aa₁, Aa₂, Vc⟩ := adva e₁ e₂ rfl hta
      have S₁ := S.ext X₁.toLe X₁.fresh Aa₁.extend Aa₂.extend
      obtain ⟨J, eJ₁, eJ₂, XK, V⟩ :=
        keep_fired hk hX hXW bel₁ bel₂ O hℓ hl₀ X₁.wf S₁ (fl₁'.symm.trans hty)
      have Vp := VRel.pair (Vc.mono XK.toLe) V
      refine ⟨_, _, J, World.ExtK.extW_trans X₁ XK, ?_, ?_, VRel.in2 Vp⟩
      · rw [eJ₁]
        exact .appE (.select3 (by simpa using hta) (by simpa using hty) Aa₁ .tail)
          (mapLeftK_both hs₁ Vp.closedL)
      · rw [eJ₂]
        exact .appE (.select3 (by simpa [← aga'] using hta) (by simpa [← agy'] using hty) Aa₂ .tail)
          (mapLeftK_both hs₂ Vp.closedR)
  · -- neither fired: the invariant carries over
    rw [tkO, Bool.or_eq_false_iff] at hnt
    have hf₁ : τ₁.tickedOn M.ε₁.now τ.ev₁ = false := fl₁.symm.trans hnt.2
    have hf₂ : τ₂.tickedOn M.ε₂.now τ.ev₂ = false := agO.symm.trans hf₁
    obtain ⟨c₁, lk₁⟩ := pℓ.kept hℓ hf₁
    obtain ⟨c₂, lk₂⟩ := pl.kept hl₀ hf₂
    exact ⟨_, _, Pass.refl, ih k hk hΔ' Cr' Vg' persa lk₁ lk₂ TM.wf S.le (gn₁.trans pℓ.now)
      (gn₂.trans pl.now) (persO hf₁) (inv_tick hk hI TM)⟩


-----------------------------------
-- The rules                     --
-----------------------------------

/-- The signals `ℓ` (left, allocated first) and `l₀` (right, allocated last) are
owned by the pair of `Ⓔ`-values (`Owned`). -/
lemma keep_start {j A} {W W₂ : World} {σ₁ σ₂ : Store} {Δ₁ Δ₂} {u₁ u₂ τ₁ τ₂ : MVal} : W.Wf j →
    W.ε₁.now.le σ₁.now →
    World.Ext j (W.onlyL (σ₁.insert σ₁.alloc ⟨A, u₁, false, τ₁⟩ σ₁.alloc_fresh ⧸ Δ₁)) W₂ →
    W₂.ε₂.now.le σ₂.now →
    Owned W (W₂.onlyR (σ₂.insert σ₂.alloc ⟨A, u₂, false, τ₂⟩ σ₂.alloc_fresh ⧸ Δ₂))
        [σ₁.alloc] [σ₂.alloc] ∧
      W₂.ε₁.now.lookup σ₁.alloc = some ⟨A, u₁, false, τ₁⟩ ∧
      (σ₂.insert σ₂.alloc ⟨A, u₂, false, τ₂⟩ σ₂.alloc_fresh).now.lookup σ₂.alloc =
        some ⟨A, u₂, false, τ₂⟩ ∧
      W.ε₁.now.le (W₂.ε₁.now.below σ₁.alloc) ∧
      W.ε₂.now.le ((σ₂.insert σ₂.alloc ⟨A, u₂, false, τ₂⟩ σ₂.alloc_fresh).now.below σ₂.alloc) := by
  intro hW n₁ X₂ n₂
  have f₁ : σ₁.alloc ∉ σ₁.now := Store.alloc_not_mem_now _
  have f₂ : σ₂.alloc ∉ σ₂.now := Store.alloc_not_mem_now _
  have lk₁ : (σ₁.insert σ₁.alloc ⟨A, u₁, false, τ₁⟩ σ₁.alloc_fresh).now.lookup σ₁.alloc =
      some ⟨A, u₁, false, τ₁⟩ := Store.lookup_insert _ _ _ (Store.alloc_fresh _)
  have lk₂ : (σ₂.insert σ₂.alloc ⟨A, u₂, false, τ₂⟩ σ₂.alloc_fresh).now.lookup σ₂.alloc =
      some ⟨A, u₂, false, τ₂⟩ := Store.lookup_insert _ _ _ (Store.alloc_fresh _)
  have e₁ : (σ₁.insert σ₁.alloc ⟨A, u₁, false, τ₁⟩ σ₁.alloc_fresh).now.below σ₁.alloc = σ₁.now :=
    Store.insert_now_below
  have e₂ : (σ₂.insert σ₂.alloc ⟨A, u₂, false, τ₂⟩ σ₂.alloc_fresh).now.below σ₂.alloc = σ₂.now :=
    Store.insert_now_below
  have hn₁ : (σ₁.insert σ₁.alloc ⟨A, u₁, false, τ₁⟩ σ₁.alloc_fresh).now.le W₂.ε₁.now := X₂.now₁
  have hn₂ : W.ε₂.now.le W₂.ε₂.now := X₂.now₂
  have i₁ : σ₁.alloc ∈ (σ₁.insert σ₁.alloc ⟨A, u₁, false, τ₁⟩ σ₁.alloc_fresh).now :=
    AList.mem_of_lookup_eq_some lk₁
  have i₂ : σ₂.alloc ∈ (σ₂.insert σ₂.alloc ⟨A, u₂, false, τ₂⟩ σ₂.alloc_fresh).now :=
    AList.mem_of_lookup_eq_some lk₂
  refine ⟨.cons (AList.le.mem hn₁ i₁) i₂ (fun m => f₁ (AList.le.mem n₁ m))
    (fun m => f₂ (AList.le.mem (hn₂.trans n₂) m)) (fun κ hκ hx => ?_)
    (fun κ hκ hx => f₂ (AList.le.mem n₂ (X₂.wf.mem_locs₂ κ hκ _ hx))) .nil,
    AList.le.lookup hn₁ lk₁, lk₂, ?_, ?_⟩
  · rcases X₂.fresh.isl κ hκ with h | ⟨n, -⟩
    · exact f₁ (AList.le.mem n₁ (hW.mem_locs₁ κ h _ hx))
    · exact n _ hx i₁
  · have h := Heap.below_mono (l := σ₁.alloc) hn₁
    rw [e₁] at h
    exact n₁.trans h
  · rw [e₂]
    exact hn₂.trans n₂


/-- **The left-hand side of `keepS` is owned-equal to its body at `x :: z`**. `x` and `z` are
variables, so the heads and stored tails are related in the starting world. -/
theorem LogEqO.keepS_mid {Δ Γ i A B C f u x z} (hA : A.Closed) (hB : B.Closed) (hC : C.Closed)
    (hΓ : Ctx.Closed Γ) (Tf : Γ ⊢[Δ] Term.var f ⦂ B ⟶ .sig A ⟶ C)
    (Tu : Γ ⊢[Δ] Term.var u ⦂ Ⓔ B) (Tx : Γ ⊢[Δ] Term.var x ⦂ A)
    (Tz : Γ ⊢[Δ] Term.var z ⦂ Ⓔ (.sig A)) :
    LogEqO Δ Γ i (keepSL A (.var f) (.var u) x z) (keepSMid A f u x z)
      (Ⓔ ((C ⨁ .sig A) ⨁ (B ⨂ .sig A))) := by
  have hSA : (Typ.sig A).Closed := .sig hA
  intro j hj W hW hΔ γ₁ γ₂ Cr
  have hlen₁ : γ₁.length = Γ.length := Cr.length
  have hlen₂ : γ₂.length = Γ.length := Cr.lengthR
  have hf : f < Γ.length := Tf.closedAt
  have hu : u < Γ.length := Tu.closedAt
  have hx : x < Γ.length := Tx.closedAt
  have hz : z < Γ.length := Tz.closedAt
  obtain ⟨pf₁, pf₂, Vf⟩ := var_rel Tf hΓ hW hΔ Cr
  obtain ⟨pu₁, pu₂, Vu⟩ := var_rel Tu hΓ hW hΔ Cr
  obtain ⟨ps₁, ps₂, Vs⟩ := var_rel Tx hΓ hW hΔ Cr
  obtain ⟨pt₁, pt₂, Vt⟩ := var_rel Tz hΓ hW hΔ Cr
  have Rsig₁ : (Term.sig A ((Term.var x).subs γ₁ 0) ((Term.var z).subs γ₁ 0), W.ε₁) ⇓
      (MVal.loc W.σ₁.alloc,
        W.σ₁.insert W.σ₁.alloc ⟨A, ⟨(Term.var x).subs γ₁ 0, ps₁⟩, false, ⟨(Term.var z).subs γ₁ 0, pt₁⟩⟩
          W.σ₁.alloc_fresh ⧸ W.Δ₁) :=
    .sig (.value ps₁) (.value pt₁)
  have X₁ := World.Ext.onlyL hW (Cr.subsL hΓ hΔ (.sig Tx Tz)) Rsig₁
  have hΔ₁ := hΔ.mono X₁.toLe
  have Cr₁ := Cr.mono X₁.toLe
  have Rtl₂ : (Term.tail (Term.sig A ((Term.var x).subs γ₂ 0) ((Term.var z).subs γ₂ 0)), W.ε₂) ⇓
      (MVal.tail W.σ₂.alloc,
        W.σ₂.insert W.σ₂.alloc ⟨A, ⟨(Term.var x).subs γ₂ 0, ps₂⟩, false, ⟨(Term.var z).subs γ₂ 0, pt₂⟩⟩
          W.σ₂.alloc_fresh ⧸ W.Δ₂) :=
    .tail (.sig (.value ps₂) (.value pt₂))
  have X₃ := World.Ext.onlyR X₁.wf (Cr₁.subsR hΓ hΔ₁ (.tail (.sig Tx Tz))) Rtl₂
  obtain ⟨Ow, lk₁, lk₂, bel₁, bel₂⟩ := keep_start (σ₂ := W.σ₂) (Δ₂ := W.Δ₂)
    (u₂ := ⟨(Term.var x).subs γ₂ 0, ps₂⟩) (τ₂ := ⟨(Term.var z).subs γ₂ 0, pt₂⟩) hW (AList.refl _)
    (World.ExtW.refl X₁.wf) (AList.refl _)
  have he₂ : (Term.sig A ((Term.var x).subs γ₂ 0) ((Term.var z).subs γ₂ 0)).Closed :=
    (Cr.subsR hΓ hΔ (.sig Tx Tz)).closedAt
  refine ⟨_, _, _, [W.σ₁.alloc], [W.σ₂.alloc],
    Eval.keepSL Cr.closedL (by omega) (by omega) pu₁ Vf.closedL Rsig₁,
    Eval.keepSMid (by omega) (by omega) (by omega) pu₂ Vf.closedR he₂ Rtl₂,
    X₁.trans X₃, Ow, ?_⟩
  refine .delayE (OwnRel.keepG (ℓ := W.σ₁.alloc) (l₀ := W.σ₂.alloc)
    (a₁ := ⟨(Term.var u).subs γ₁ 0, pu₁⟩) (a₂ := ⟨(Term.var u).subs γ₂ 0, pu₂⟩)
    (g₁ := ⟨(Term.var f).subs γ₁ 0, pf₁⟩) (g₂ := ⟨(Term.var f).subs γ₂ 0, pf₂⟩)
    (y₁ := MVal.loc W.σ₁.alloc) hA hB hC hSA
    (fun k X => VRel k A X ⟨(Term.var x).subs γ₁ 0, ps₁⟩ ⟨(Term.var x).subs γ₂ 0, ps₂⟩)
    (fun hk V T => (V.down hk).tick T) (fun h => .loc (by simp [Heap.type_lookup, h]))
    (fun hΔ' C => C.subsR hΓ hΔ' (.sig Tx Tz)) ?_ j (hΔ₁.mono X₃.toLe)
    (Cr₁.mono X₃.toLe) (Vf.mono (X₁.trans X₃).toLe) (Vu.mono (X₁.trans X₃).toLe) lk₁ lk₂ hW
    (X₁.trans X₃).toLe bel₁ bel₂ Vt.once Vs)
  -- where the continuation uses `y`, the right evaluates `x :: z` again
  intro k P₁ M hP₁ hΔ₁ Cr₁ hM hV
  refine ⟨MVal.loc P₁.σ₂.alloc, ⟨(Term.var x).subs γ₂ 0, ps₂⟩, P₁.σ₂, P₁.Δ₂,
    .sig (.value ps₂) (.value pt₂), AList.refl _, AList.refl _, fun J b hle eJ lkJ hlk => ?_⟩
  exact VRel.sig_def.mpr ⟨_, _, _, _, rfl, rfl, lkJ,
    by rw [eJ]; exact Store.lookup_insert _ _ _ (Store.alloc_fresh _), rfl, rfl,
    hV.mono (hM.trans hle), hlk⟩

/-- **`keepS` is valid at a variable `f`**, under ownership. -/
theorem LogEqO.keepS_var {Δ Γ i A B C f u x z} (hA : A.Closed) (hB : B.Closed) (hC : C.Closed)
    (hΓ : Ctx.Closed Γ) (Tf : Γ ⊢[Δ] Term.var f ⦂ B ⟶ .sig A ⟶ C)
    (Tu : Γ ⊢[Δ] Term.var u ⦂ Ⓔ B) (Tx : Γ ⊢[Δ] Term.var x ⦂ A)
    (Tz : Γ ⊢[Δ] Term.var z ⦂ Ⓔ (.sig A)) :
    LogEqO.Plus Δ Γ i (keepSL A (.var f) (.var u) x z) (keepSR A (.var f) (.var u) x z)
      (Ⓔ ((C ⨁ .sig A) ⨁ (B ⨂ .sig A))) := by
  have hSA : (Typ.sig A).Closed := .sig hA
  have Tc : Γ ⊢[Δ] Term.app Term.mapLeft (Term.lam (Term.app (Term.app (Term.var (f + 1)) x₀)
      (Term.sig A (Term.var (x + 1)) (Term.var (z + 1))))) ⦂
      ((B ⨁ .sig A) ⨁ (B ⨂ .sig A)) ⟶ ((C ⨁ .sig A) ⨁ (B ⨂ .sig A)) :=
    .app (HasType.mapLeft hB hSA hC)
      (.lam hB (.app (.app Tf.shift0 (.var rfl)) (.sig Tx.shift0 Tz.shift0)))
  exact .step (LogEqO.keepS_mid hA hB hC hΓ Tf Tu Tx Tz)
    (.app (.app (HasType.fmapE (.sum (.sum hB hSA) (.prod hB hSA)) (.sum (.sum hC hSA) (.prod hB hSA)))
      Tc) (.select hB hSA Tu (.tail (.sig Tx Tz))))
    (.single (LogEqO.fmapE (.sum (.sum hB hSA) (.prod hB hSA)) (.sum (.sum hC hSA) (.prod hB hSA))
      hΓ Tc (LogEqO.selectR hB hSA hΓ Tu (LogEqO.tail_sig hΓ Tx Tz))))

-----------------------------------------
-- At any function term                --
-----------------------------------------

lemma Term.mapLeft_closed : Term.mapLeft.Closed := by simp [Term.mapLeft, Term.ClosedAt]

/-- `λ a y . f a y`: a stable function that applies `f` when it is applied. -/
def Term.eta2 (f : Term) : Term :=
  Term.lam (Term.lam (Term.app (Term.app ((f.shift 0).shift 0) (Term.var 1)) x₀))

lemma Term.eta2_shift {f : Term} {c} : (Term.eta2 f).shift c = Term.eta2 (f.shift c) := by
  simp only [Term.eta2, Term.shift, ite_true, show (0 : Nat) < c + 1 + 1 by omega,
    show (1 : Nat) < c + 1 + 1 by omega]
  rw [Term.shift_shift (c := 0) (d := c + 1) (by omega),
    Term.shift_shift (c := 0) (d := c) (by omega)]

/-- `(λ a y . f a y) a t = f a t`, for a variable `a` and any `t`. -/
theorem LogEq.Plus.eta2_beta {Δ Γ i B S C} {f t : Term} {a : Nat} : B.Closed → S.Closed →
    Ctx.Closed Γ → (Γ ⊢[Δ] f ⦂ B ⟶ S ⟶ C) → (Γ ⊢[Δ] Term.var a ⦂ B) → (Γ ⊢[Δ] t ⦂ S) →
    LogEq.Plus Δ Γ i (Term.app (Term.app (Term.eta2 f) (Term.var a)) t)
      (Term.app (Term.app f (Term.var a)) t) C := by
  intro hB hS hΓ Tf Ta Tt
  have Tb : (B :: Γ) ⊢[Δ]
      Term.lam (Term.app (Term.app ((f.shift 0).shift 0) (Term.var 1)) x₀) ⦂ S ⟶ C :=
    .lam hS (.app (.app Tf.shift0.shift0 (.var rfl)) (.var rfl))
  have Ta₁ : (S :: Γ) ⊢[Δ] Term.var (a + 1) ⦂ B := by simpa [Term.shift] using Ta.shift0 (B := S)
  have Tb₂ : (S :: Γ) ⊢[Δ] Term.app (Term.app (f.shift 0) (Term.var (a + 1))) x₀ ⦂ C :=
    .app (.app Tf.shift0 Ta₁) (.var rfl)
  have h₁ := LogEq.Plus.beta (i := i) hB hΓ Tb Ta
    (by rw [Term.Stable.dupAt .var]; exact Usage.le_thunk _)
  have h₂ := LogEq.Plus.beta (i := i) hS hΓ Tb₂ Tt
    (Usage.le_trans (by simp [Term.usage, Term.usage_shift_self]; decide) Term.one_le_dupAt)
  have e₁ : (Term.lam (Term.app (Term.app ((f.shift 0).shift 0) (Term.var 1)) x₀)).inst 0
      (Term.var a) = Term.lam (Term.app (Term.app (f.shift 0) (Term.var (a + 1))) x₀) := by
    simp only [Term.inst, Term.shift, Nat.lt_irrefl, ite_false, ite_true, Nat.not_lt_zero]
    rw [← Term.shift_shift (c := 0) (d := 0) (Nat.le_refl 0), Term.inst_shift]
    simp
  have e₂ : (Term.app (Term.app (f.shift 0) (Term.var (a + 1))) x₀).inst 0 t =
      Term.app (Term.app f (Term.var a)) t := by simp [Term.inst]
  rw [e₁] at h₁
  rw [e₂] at h₂
  exact (LogEq.Plus.app_l hΓ (.app (.lam hB Tb) Ta) (.lam hS Tb₂) Tt h₁).trans
    (.app (.lam hS Tb₂) Tt) h₂

/-- The sides of `keepS` at the variable `0` of `(B ⟶ Sig A ⟶ C) :: Γ`, with `g` for it. -/
lemma keepSL_inst {A u x z g} :
    (keepSL A (Term.var 0) (Term.var (u + 1)) (x + 1) (z + 1)).inst 0 g =
      keepSL A g (Term.var u) x z := by
  simp [keepSL, Term.inst, Term.shift, Term.fmapE_closed.inst, Term.mapLeft_closed.inst]

lemma keepSR_inst {A u x z g} :
    (keepSR A (Term.var 0) (Term.var (u + 1)) (x + 1) (z + 1)).inst 0 g =
      keepSR A g (Term.var u) x z := by
  simp [keepSR, Term.inst, Term.shift, Term.fmapE_closed.inst, Term.mapLeft_closed.inst]

/-- The continuation of the left-hand side of `keepS`, at `g`. -/
lemma _root_.HasType.keepSLK {Δ Γ A B C g u} : A.Closed → B.Closed → C.Closed →
    (Γ ⊢[Δ] g ⦂ B ⟶ .sig A ⟶ C) → (Γ ⊢[Δ] Term.var u ⦂ Ⓔ B) →
    (.sig A :: Γ) ⊢[Δ] Term.app (Term.app Term.fmapE (Term.app Term.mapLeft
      (Term.lam (Term.app (Term.app ((g.shift 0).shift 0) x₀) (Term.var 1)))))
      (Term.select (Term.var (u + 1)) (Term.tail x₀)) ⦂ Ⓔ ((C ⨁ .sig A) ⨁ (B ⨂ .sig A)) := by
  intro hA hB hC Tg Tu
  have hS : (Typ.sig A).Closed := .sig hA
  exact .app (.app (HasType.fmapE (.sum (.sum hB hS) (.prod hB hS))
      (.sum (.sum hC hS) (.prod hB hS))) (.app (HasType.mapLeft hB hS hC)
      (.lam hB (.app (.app Tg.shift0.shift0 (.var rfl)) (.var rfl)))))
    (.select hB hS Tu.shift0 (.tail (.var rfl)))

lemma _root_.HasType.keepSR {Δ Γ A B C g u x z} : A.Closed → B.Closed → C.Closed →
    (Γ ⊢[Δ] g ⦂ B ⟶ .sig A ⟶ C) → (Γ ⊢[Δ] Term.var u ⦂ Ⓔ B) → (Γ ⊢[Δ] Term.var x ⦂ A) →
    (Γ ⊢[Δ] Term.var z ⦂ Ⓔ (.sig A)) →
    Γ ⊢[Δ] keepSR A g (Term.var u) x z ⦂ Ⓔ ((C ⨁ .sig A) ⨁ (B ⨂ .sig A)) := by
  intro hA hB hC Tg Tu Tx Tz
  have hS : (Typ.sig A).Closed := .sig hA
  exact .app (.app (HasType.fmapE (.sum (.sum hB hS) (.prod hB hS))
      (.sum (.sum hC hS) (.prod hB hS))) (.app (HasType.mapLeft hB hS hC)
      (.lam hB (.app (.app Tg.shift0 (.var rfl)) (.sig Tx.shift0 Tz.shift0)))))
    (.select hB hS Tu Tz)

/-- **`keepS` is valid at any function term `f`**, by β at the stable `λ a y . f a y`. -/
theorem LogEqO.keepS_fn {Δ Γ i A B C f u x z} (hA : A.Closed) (hB : B.Closed) (hC : C.Closed)
    (hΓ : Ctx.Closed Γ) (Tf : Γ ⊢[Δ] f ⦂ B ⟶ .sig A ⟶ C)
    (Tu : Γ ⊢[Δ] Term.var u ⦂ Ⓔ B) (Tx : Γ ⊢[Δ] Term.var x ⦂ A)
    (Tz : Γ ⊢[Δ] Term.var z ⦂ Ⓔ (.sig A)) :
    LogEqO.Plus Δ Γ i (keepSL A f (Term.var u) x z) (keepSR A f (Term.var u) x z)
      (Ⓔ ((C ⨁ .sig A) ⨁ (B ⨂ .sig A))) := by
  have hS : (Typ.sig A).Closed := .sig hA
  have hF : (B ⟶ .sig A ⟶ C).Closed := .arr hB (.arr hS hC)
  have hΓS : Ctx.Closed (.sig A :: Γ) := hΓ.cons hS
  have Tg : Γ ⊢[Δ] Term.eta2 f ⦂ B ⟶ .sig A ⟶ C :=
    .lam hB (.lam hS (.app (.app Tf.shift0.shift0 (.var rfl)) (.var rfl)))
  have TL : ∀ {Γ' g u x z}, (Γ' ⊢[Δ] g ⦂ B ⟶ .sig A ⟶ C) → (Γ' ⊢[Δ] Term.var u ⦂ Ⓔ B) →
      (Γ' ⊢[Δ] Term.var x ⦂ A) → (Γ' ⊢[Δ] Term.var z ⦂ Ⓔ (.sig A)) →
      Γ' ⊢[Δ] keepSL A g (Term.var u) x z ⦂ Ⓔ ((C ⨁ .sig A) ⨁ (B ⨂ .sig A)) :=
    fun Tg Tu Tx Tz => .app (.lam hS (HasType.keepSLK hA hB hC Tg Tu)) (.sig Tx Tz)
  have TR : ∀ {Γ' g u x z}, (Γ' ⊢[Δ] g ⦂ B ⟶ .sig A ⟶ C) → (Γ' ⊢[Δ] Term.var u ⦂ Ⓔ B) →
      (Γ' ⊢[Δ] Term.var x ⦂ A) → (Γ' ⊢[Δ] Term.var z ⦂ Ⓔ (.sig A)) →
      Γ' ⊢[Δ] keepSR A g (Term.var u) x z ⦂ Ⓔ ((C ⨁ .sig A) ⨁ (B ⨂ .sig A)) :=
    HasType.keepSR hA hB hC
  -- the rule at the variable `0` of `(B ⟶ Sig A ⟶ C) :: Γ`, under `let f = λ a y . f a y`
  have TL' := TL (Γ' := (B ⟶ .sig A ⟶ C) :: Γ) (g := Term.var 0) (.var rfl) Tu.shift0
    Tx.shift0 Tz.shift0
  have TR' := TR (Γ' := (B ⟶ .sig A ⟶ C) :: Γ) (g := Term.var 0) (.var rfl) Tu.shift0
    Tx.shift0 Tz.shift0
  have K : LogEqO.Plus Δ Γ i
      (Term.app (Term.lam (keepSL A (Term.var 0) (Term.var (u + 1)) (x + 1) (z + 1))) (Term.eta2 f))
      (Term.app (Term.lam (keepSR A (Term.var 0) (Term.var (u + 1)) (x + 1) (z + 1))) (Term.eta2 f))
      (Ⓔ ((C ⨁ .sig A) ⨁ (B ⨂ .sig A))) :=
    (LogEqO.keepS_var (i := i) (f := 0) hA hB hC (hΓ.cons hF) (.var rfl) Tu.shift0 Tx.shift0
      Tz.shift0).map (F := fun t => Term.app (Term.lam t) (Term.eta2 f)) TL' TR'
      (fun T₁ T₂ h => LogEqO.app hΓ (LogEqO.lam hF hΓ ⟨T₁, T₂⟩ h) Tg)
      (fun T => .app (.lam hF T) Tg)
  have hg : ∀ {b : Term}, b.usage 0 false ≤ (Term.eta2 f).dupAt (B ⟶ .sig A ⟶ C) := by
    intro b; rw [Term.eta2, Term.Stable.dupAt .lam0]; exact Usage.le_thunk _
  have bL := LogEq.Plus.beta (i := i) hF hΓ TL' Tg hg
  have bR := LogEq.Plus.beta (i := i) hF hΓ TR' Tg hg
  rw [keepSL_inst] at bL
  rw [keepSR_inst] at bR
  have hX := Typ.Wf.sum (Typ.Wf.sum hB hS) (Typ.Wf.prod hB hS)
  have hY := Typ.Wf.sum (Typ.Wf.sum hC hS) (Typ.Wf.prod hB hS)
  -- `(λ a y . f a y) a y = f a y` in the continuations, under `mapLeft` and `▹`
  have lift : ∀ {Γ' s t d}, Ctx.Closed Γ' → ((B :: Γ') ⊢[Δ] s ⦂ C) → ((B :: Γ') ⊢[Δ] t ⦂ C) →
      (Γ' ⊢[Δ] d ⦂ Ⓔ ((B ⨁ .sig A) ⨁ (B ⨂ .sig A))) → LogEq.Plus Δ (B :: Γ') i s t C →
      LogEq.Plus Δ Γ' i
        (Term.app (Term.app Term.fmapE (Term.app Term.mapLeft (Term.lam s))) d)
        (Term.app (Term.app Term.fmapE (Term.app Term.mapLeft (Term.lam t))) d)
        (Ⓔ ((C ⨁ .sig A) ⨁ (B ⨂ .sig A))) := by
    intro Γ' s t d hΓ' Ts Tt Td h
    have TML := HasType.mapLeft (Γ := Γ') (Δ := Δ) (H := ∅) hB hS hC
    have TME := HasType.fmapE (Γ := Γ') (Δ := Δ) (H := ∅) hX hY
    exact LogEq.Plus.app_l hΓ' (.app TME (.app TML (.lam hB Ts))) (.app TME (.app TML (.lam hB Tt)))
      Td (LogEq.Plus.app_r hΓ' TME (.app TML (.lam hB Ts)) (.app TML (.lam hB Tt))
        (LogEq.Plus.app_r hΓ' TML (.lam hB Ts) (.lam hB Tt) (LogEq.Plus.lam' hB hΓ' Ts Tt h)))
  have EL : LogEq.Plus Δ Γ i (keepSL A (Term.eta2 f) (Term.var u) x z) (keepSL A f (Term.var u) x z)
      (Ⓔ ((C ⨁ .sig A) ⨁ (B ⨂ .sig A))) := by
    have E := LogEq.Plus.eta2_beta (i := i) (a := 0) (t := Term.var 1) hB hS (hΓS.cons hB)
      Tf.shift0.shift0 (.var rfl) (.var rfl)
    rw [← Term.eta2_shift, ← Term.eta2_shift] at E
    have Ti : ∀ {g}, (Γ ⊢[Δ] g ⦂ B ⟶ .sig A ⟶ C) → (B :: .sig A :: Γ) ⊢[Δ]
        Term.app (Term.app ((g.shift 0).shift 0) x₀) (Term.var 1) ⦂ C :=
      fun Tg => .app (.app Tg.shift0.shift0 (.var rfl)) (.var rfl)
    exact LogEq.Plus.app_l hΓ (.lam hS (HasType.keepSLK hA hB hC Tg Tu))
      (.lam hS (HasType.keepSLK hA hB hC Tf Tu)) (.sig Tx Tz)
      (LogEq.Plus.lam' hS hΓ (HasType.keepSLK hA hB hC Tg Tu) (HasType.keepSLK hA hB hC Tf Tu)
        (lift hΓS (Ti Tg) (Ti Tf) (.select hB hS Tu.shift0 (.tail (.var rfl))) E))
  have ER : LogEq.Plus Δ Γ i (keepSR A (Term.eta2 f) (Term.var u) x z) (keepSR A f (Term.var u) x z)
      (Ⓔ ((C ⨁ .sig A) ⨁ (B ⨂ .sig A))) := by
    have Ty : (B :: Γ) ⊢[Δ] Term.sig A (Term.var (x + 1)) (Term.var (z + 1)) ⦂ .sig A :=
      .sig Tx.shift0 Tz.shift0
    have E := LogEq.Plus.eta2_beta (i := i) (a := 0) hB hS (hΓ.cons hB) Tf.shift0 (.var rfl) Ty
    rw [← Term.eta2_shift] at E
    exact lift hΓ (.app (.app Tg.shift0 (.var rfl)) Ty) (.app (.app Tf.shift0 (.var rfl)) Ty)
      (.select hB hS Tu Tz) E
  -- the equations as owned chains
  have own : ∀ {s t}, (Γ ⊢[Δ] s ⦂ Ⓔ ((C ⨁ .sig A) ⨁ (B ⨂ .sig A))) →
      (Γ ⊢[Δ] t ⦂ Ⓔ ((C ⨁ .sig A) ⨁ (B ⨂ .sig A))) →
      LogEq.Plus Δ Γ i s t (Ⓔ ((C ⨁ .sig A) ⨁ (B ⨂ .sig A))) →
      LogEqO.Plus Δ Γ i s t (Ⓔ ((C ⨁ .sig A) ⨁ (B ⨂ .sig A))) :=
    fun Ts Tt h => h.map (F := id) Ts Tt (fun _ _ l => LogEqO.of_logEq l) id
  have TLg := TL Tg Tu Tx Tz
  have TRg := TR Tg Tu Tx Tz
  have TlL : Γ ⊢[Δ] Term.app (Term.lam (keepSL A (Term.var 0) (Term.var (u + 1)) (x + 1) (z + 1)))
      (Term.eta2 f) ⦂ _ := .app (.lam hF TL') Tg
  have TlR : Γ ⊢[Δ] Term.app (Term.lam (keepSR A (Term.var 0) (Term.var (u + 1)) (x + 1) (z + 1)))
      (Term.eta2 f) ⦂ _ := .app (.lam hF TR') Tg
  exact (own (TL Tf Tu Tx Tz) TLg (EL.symm TLg LogEq.symm)).trans TLg
    ((own TLg TlL (bL.symm TlL LogEq.symm)).trans TlL
      (K.trans TlR ((own TlR TRg bR).trans TRg (own TRg (TR Tf Tu Tx Tz) ER))))

end Equality
