import AsyncRaTT.Embedding.Tail

/-!
Compatibility lemmas for the fundamental property, for every term former but
`delay` and clock expressions. Those for formers without binders or clocks are
stated for arbitrary related terms.
-/

namespace ToRizzo

------------------------------------------------
-- Variables and first-order data             --
------------------------------------------------

theorem compat_var {Δ Γ e S m W γA γR x A acc} : CRel Δ Γ e S m W γA γR →
    Γ.lookup x = some (A, acc) → acc = .now ∨ A.Stable →
    TRel Δ m A W ((AsyncRaTT.Term.var x).subst γA 0) ((tr e (.var x)).subs γR 0) := by
  intro C L h
  obtain ⟨a, r, hA, hR, V⟩ := C.var L h
  rw [AsyncRaTT.Term.subst_var_zero hA,
    show (tr e (.var x)).subs γR 0 = r.val from Term.subs_var_zero hR]
  exact TRel.intro (.value V.valueA) (Eval.value r.property) V

theorem compat_unit {Δ m W} : TRel Δ m .unit W .unit .unit :=
  TRel.intro (.value trivial) (Eval.value IsMValue.unit) (VRel.unit_def.mpr ⟨rfl, rfl⟩)

theorem compat_zero {Δ m W} : TRel Δ m .nat W .zero Term.zero :=
  TRel.intro (.value trivial) (Eval.value (Term.numeral_isMValue 0)) (VRel.nat_def.mpr ⟨0, rfl, rfl⟩)

theorem compat_suc {Δ m W a s} : TRel Δ m .nat W a s → TRel Δ m .nat W (.suc a) (Term.succ s) := by
  intro ih
  obtain ⟨a', σ', r, ε', RA, RR, V⟩ := TRel_def.mp ih
  obtain ⟨n, rfl, hr⟩ := VRel.nat_def.mp V
  refine TRel.intro (.suc RA) (Eval.cons (Eval.in2 RR)) (VRel.nat_def.mpr ⟨n + 1, rfl, ?_⟩)
  show Term.succ r.val = Term.numeral (n + 1)
  rw [hr]; rfl

theorem compat_pair {Δ m A B W a b s t} : TRel Δ m A W a s →
    (∀ W' : World, W.le W' → TRel Δ m B W' b t) →
    TRel Δ m (.prod A B) W (.pair a b) (.pair s t) := by
  intro ih₁ ih₂
  obtain ⟨a₁, σ₁, r₁, ε₁, RA₁, RR₁, V₁⟩ := TRel_def.mp ih₁
  obtain ⟨a₂, σ₂, r₂, ε₂, RA₂, RR₂, V₂⟩ :=
    TRel_def.mp (ih₂ ⟨σ₁, ε₁⟩ (World.le.of_eval RA₁.incr RR₁.incr))
  refine TRel.intro (.pair RA₁ RA₂) (Eval.pair RR₁ RR₂)
    (VRel.prod_def.mpr ⟨a₁, a₂, r₁, r₂, rfl, rfl, ?_, V₂⟩)
  exact V₁.mono (World.le.of_eval RA₂.incr RR₂.incr)

theorem compat_pr1 {Δ m A B W a s} : TRel Δ m (.prod A B) W a s →
    TRel Δ m A W (.pr1 a) (.pr1 s) := by
  intro ih
  obtain ⟨a', σ', r, ε', RA, RR, V⟩ := TRel_def.mp ih
  obtain ⟨a₁, a₂, r₁, r₂, rfl, rfl, V₁, V₂⟩ := VRel.prod_def.mp V
  exact TRel.intro (.pr1 RA) (.pr1 RR) V₁

theorem compat_pr2 {Δ m A B W a s} : TRel Δ m (.prod A B) W a s →
    TRel Δ m B W (.pr2 a) (.pr2 s) := by
  intro ih
  obtain ⟨a', σ', r, ε', RA, RR, V⟩ := TRel_def.mp ih
  obtain ⟨a₁, a₂, r₁, r₂, rfl, rfl, V₁, V₂⟩ := VRel.prod_def.mp V
  exact TRel.intro (.pr2 RA) (.pr2 RR) V₂

theorem compat_in1 {Δ m A B W a s} : TRel Δ m A W a s →
    TRel Δ m (.sum A B) W (.in1 a) (.in1 s) := by
  intro ih
  obtain ⟨a', σ', r, ε', RA, RR, V⟩ := TRel_def.mp ih
  exact TRel.intro (.in1 RA) (.in1 RR) (VRel.sum_def.mpr (.inl ⟨a', r, rfl, rfl, V⟩))

theorem compat_in2 {Δ m A B W a s} : TRel Δ m B W a s →
    TRel Δ m (.sum A B) W (.in2 a) (.in2 s) := by
  intro ih
  obtain ⟨a', σ', r, ε', RA, RR, V⟩ := TRel_def.mp ih
  exact TRel.intro (.in2 RA) (.in2 RR) (VRel.sum_def.mpr (.inr ⟨a', r, rfl, rfl, V⟩))

------------------------------------------------
-- Functions, sums and `let`                  --
------------------------------------------------

theorem compat_lam {Δ m A B W} {γA : List AsyncRaTT.Term} {γR : List Term} {e : TrEnv}
    {t : AsyncRaTT.Term} : (∀ v ∈ γA, v.Closed) → (∀ v ∈ γR, v.Closed) →
    (t.subst γA 1).ClosedAt 1 → ((tr e.lift t).subs γR 1).ClosedAt 1 →
    (∀ (m' : Nat) (W' : World) (a' : AsyncRaTT.Term) (r' : MVal), m' ≤ m → W.le W' →
      VRel Δ m' A W' a' r' →
      TRel Δ m' B W' (t.subst (a' :: γA) 0) ((tr e.lift t).subs (r'.val :: γR) 0)) →
    TRel Δ m (.arr A B) W ((AsyncRaTT.Term.lam t).subst γA 0) ((tr e (.lam t)).subs γR 0) := by
  intro hγA hγR htA hsR ih
  refine TRel.intro (.value trivial) (Eval.value IsMValue.lam)
    (VRel.arr_def.mpr ⟨t.subst γA 1, (tr e.lift t).subs γR 1, rfl, htA, rfl, hsR, ?_⟩)
  intro m' W' hm hW a' r' V
  rw [AsyncRaTT.Term.subst_subst hγA, Term.sub, Term.subs_subs_closed hγR]
  exact ih m' W' a' r' hm hW V

theorem compat_app {Δ m A B W a b s t} : TRel Δ m (.arr A B) W a s →
    (∀ W' : World, W.le W' → TRel Δ m A W' b t) → TRel Δ m B W (.app a b) (.app s t) := by
  intro ih₁ ih₂
  obtain ⟨a₁, σ₁, r₁, ε₁, RA₁, RR₁, V₁⟩ := TRel_def.mp ih₁
  obtain ⟨t', s', rfl, ht', rfl, hs', H⟩ := VRel.arr_def.mp V₁
  obtain ⟨a₂, σ₂, r₂, ε₂, RA₂, RR₂, V₂⟩ :=
    TRel_def.mp (ih₂ ⟨σ₁, ε₁⟩ (World.le.of_eval RA₁.incr RR₁.incr))
  obtain ⟨a₃, σ₃, r₃, ε₃, RA₃, RR₃, V₃⟩ := TRel_def.mp
    (H m ⟨σ₂, ε₂⟩ (Nat.le_refl m) (World.le.of_eval RA₂.incr RR₂.incr) a₂ r₂ V₂)
  exact TRel.intro (.app RA₁ RA₂ RA₃) (Eval.app RR₁ RR₂ RR₃) V₃

theorem compat_case {Δ m A B C W} {γA : List AsyncRaTT.Term} {γR : List Term} {e : TrEnv}
    {t t₁ t₂ : AsyncRaTT.Term} : (∀ v ∈ γA, v.Closed) → (∀ v ∈ γR, v.Closed) →
    TRel Δ m (.sum A B) W (t.subst γA 0) ((tr e t).subs γR 0) →
    (∀ (W' : World) (a' : AsyncRaTT.Term) (r' : MVal), W.le W' → VRel Δ m A W' a' r' →
      TRel Δ m C W' (t₁.subst (a' :: γA) 0) ((tr e.lift t₁).subs (r'.val :: γR) 0)) →
    (∀ (W' : World) (a' : AsyncRaTT.Term) (r' : MVal), W.le W' → VRel Δ m B W' a' r' →
      TRel Δ m C W' (t₂.subst (a' :: γA) 0) ((tr e.lift t₂).subs (r'.val :: γR) 0)) →
    TRel Δ m C W ((AsyncRaTT.Term.case t t₁ t₂).subst γA 0)
      ((tr e (.case t t₁ t₂)).subs γR 0) := by
  intro hγA hγR ih ih₁ ih₂
  obtain ⟨a', σ', r, ε', RA, RR, V⟩ := TRel_def.mp ih
  have hW := World.le.of_eval RA.incr RR.incr
  rcases VRel.sum_def.mp V with ⟨a₀, r₀, rfl, rfl, V₀⟩ | ⟨a₀, r₀, rfl, rfl, V₀⟩
  · obtain ⟨a₃, σ₃, r₃, ε₃, RA₃, RR₃, V₃⟩ :=
      TRel_def.mp (ih₁ ⟨σ', ε'⟩ a₀ r₀ hW V₀)
    rw [← AsyncRaTT.Term.subst_subst hγA] at RA₃
    rw [← Term.subs_subs_closed hγR] at RR₃
    exact TRel.intro (.case1 RA RA₃) (Eval.case1 RR RR₃) V₃
  · obtain ⟨a₃, σ₃, r₃, ε₃, RA₃, RR₃, V₃⟩ :=
      TRel_def.mp (ih₂ ⟨σ', ε'⟩ a₀ r₀ hW V₀)
    rw [← AsyncRaTT.Term.subst_subst hγA] at RA₃
    rw [← Term.subs_subs_closed hγR] at RR₃
    exact TRel.intro (.case2 RA RA₃) (Eval.case2 RR RR₃) V₃

theorem compat_letin {Δ m A B W} {γA : List AsyncRaTT.Term} {γR : List Term} {e : TrEnv}
    {s t : AsyncRaTT.Term} : (∀ v ∈ γA, v.Closed) → (∀ v ∈ γR, v.Closed) →
    TRel Δ m A W (s.subst γA 0) ((tr e s).subs γR 0) →
    (∀ (W' : World) (a' : AsyncRaTT.Term) (r' : MVal), W.le W' → VRel Δ m A W' a' r' →
      TRel Δ m B W' (t.subst (a' :: γA) 0) ((tr e.lift t).subs (r'.val :: γR) 0)) →
    TRel Δ m B W ((AsyncRaTT.Term.letin s t).subst γA 0) ((tr e (.letin s t)).subs γR 0) := by
  intro hγA hγR ih₁ ih₂
  obtain ⟨a₁, σ₁, r₁, ε₁, RA₁, RR₁, V₁⟩ := TRel_def.mp ih₁
  obtain ⟨a₂, σ₂, r₂, ε₂, RA₂, RR₂, V₂⟩ :=
    TRel_def.mp (ih₂ ⟨σ₁, ε₁⟩ a₁ r₁ (World.le.of_eval RA₁.incr RR₁.incr) V₁)
  rw [← AsyncRaTT.Term.subst_subst hγA] at RA₂
  rw [← Term.subs_subs_closed hγR] at RR₂
  exact TRel.intro (.letin RA₁ RA₂) (Eval.app (Eval.value IsMValue.lam) RR₁ RR₂) V₂

------------------------------------------------
-- Signals                                    --
------------------------------------------------

theorem compat_into {Δ m A W a s} : TRel Δ m (.prod A (.later (.sig A))) W a s →
    TRel Δ m (.sig A) W (.into A a)
      (.app (.lam (.sig (trTyp A) (.pr1 (.var 0)) (.pr2 (.var 0)))) s) := by
  intro ih
  obtain ⟨a', σ', r, ε', RA, RR, V⟩ := TRel_def.mp ih
  obtain ⟨a₁, a₂, r₁, r₂, rfl, rfl, V₁, V₂⟩ := VRel.prod_def.mp V
  obtain ⟨st, ch⟩ := ε'
  refine TRel.intro (.into RA)
    (Eval.app (Eval.value IsMValue.lam) RR
      (Eval.sig (Eval.pr1 (Eval.value _)) (Eval.pr2 (Eval.value _)))) ?_
  have hW : World.le ⟨σ', st ⧸ ch⟩ ⟨σ', st.insert st.alloc ⟨trTyp A, r₁, false, r₂⟩ st.alloc_fresh ⧸ ch⟩ :=
    ⟨.refl _, (Store.le.insert st st.alloc ⟨trTyp A, r₁, false, r₂⟩ st.alloc_fresh).now,
      AList.refl _⟩
  have hlook := Store.lookup_insert st.alloc ⟨trTyp A, r₁, false, r₂⟩ st st.alloc_fresh
  exact VRel.sig_def.mpr ⟨A, a₁, a₂, st.alloc, ⟨trTyp A, r₁, false, r₂⟩, rfl, rfl, hlook, rfl,
    V₁.mono hW, VRel.tail_reach hlook (.refl _) (VRel.mono (A := .later (.sig A)) hW V₂)⟩

theorem compat_out {Δ m A W a s} : TRel Δ m (.sig A) W a s →
    TRel Δ m (.prod A (.later (.sig A))) W (.out a)
      (.app (.lam (.pair (.head (.var 0)) (.tail (.var 0)))) s) := by
  intro ih
  obtain ⟨a', σ', r, ε', RA, RR, V⟩ := TRel_def.mp ih
  obtain ⟨A', v, b, L, s, rfl, rfl, hlook, htype, Vv, Vb⟩ := VRel.sig_def.mp V
  refine TRel.intro (.out RA)
    (Eval.app (Eval.value IsMValue.lam) RR
      (Eval.pair (Eval.head (Eval.value IsMValue.loc) (by rw [hlook]; rfl))
        (Eval.tail (Eval.value IsMValue.loc)))) ?_
  exact VRel.prod_def.mpr ⟨v, b, s.head, MVal.tail L, rfl, rfl, Vv, Vb⟩

------------------------------------------------
-- Thunks and fixed points                    --
------------------------------------------------

theorem compat_box {Δ m A W} {γA : List AsyncRaTT.Term} {γR : List Term} {e : TrEnv}
    {t : AsyncRaTT.Term} : (∀ v ∈ γR, v.Closed) → (t.subst γA 0).Closed →
    ((tr e.weaken t).subs γR 1).ClosedAt 1 →
    (∀ (m' : Nat) (W' : World), m' ≤ m →
      TRel Δ m' A W' (t.subst γA 0) ((tr e.weaken t).subs (Term.unit :: γR) 0)) →
    TRel Δ m (.box A) W ((AsyncRaTT.Term.box t).subst γA 0) ((tr e (.box t)).subs γR 0) := by
  intro hγR htA hsR ih
  refine TRel.intro (.value trivial) (Eval.value IsMValue.lam)
    (VRel.box_def.mpr ⟨t.subst γA 0, (tr e.weaken t).subs γR 1, rfl, htA, rfl, hsR, ?_⟩)
  intro m' W' hm
  rw [Term.sub, Term.subs_subs_closed hγR]
  exact ih m' W' hm

theorem compat_unbox {Δ m A W a s} : TRel Δ m (.box A) W a s →
    TRel Δ m A W (.unbox a) (.app s .unit) := by
  intro ih
  obtain ⟨a', σ', r, ε', RA, RR, V⟩ := TRel_def.mp ih
  obtain ⟨t', s', rfl, ht', rfl, hs', H⟩ := VRel.box_def.mp V
  obtain ⟨a₂, σ₂, r₂, ε₂, RA₂, RR₂, V₂⟩ := TRel_def.mp (H m ⟨σ', ε'⟩ (Nat.le_refl m))
  exact TRel.intro (.unbox RA RA₂) (Eval.app RR (Eval.value IsMValue.unit) RR₂) V₂

theorem compat_fix {Δ m A W} {γA : List AsyncRaTT.Term} {γR : List Term} {e : TrEnv}
    {t : AsyncRaTT.Term} : (∀ v ∈ γA, v.Closed) → (∀ v ∈ γR, v.Closed) →
    (t.subst γA 1).ClosedAt 1 → ((tr e.lift t).subs γR 1).ClosedAt 1 →
    (∀ (m' : Nat) (W' : World) (a' : AsyncRaTT.Term) (r' : MVal), m' ≤ m →
      VRel Δ m' (.always A) W' a' r' →
      TRel Δ m' A W' (t.subst (a' :: γA) 0) ((tr e.lift t).subs (r'.val :: γR) 0)) →
    TRel Δ m A W ((AsyncRaTT.Term.fix t).subst γA 0) ((tr e (.fix t)).subs γR 0) := by
  intro hγA hγR htA hsR ih
  -- the body with the recursive occurrence substituted, on both sides
  have hstep : ∀ (m' : Nat) (W' : World), m' ≤ m →
      VRel Δ m' (.always A) W' (.dfix (t.subst γA 1))
        (MVal.delay (Term.fix ((tr e.lift t).subs γR 1))) →
      TRel Δ m' A W' ((t.subst γA 1).subst [.dfix (t.subst γA 1)] 0)
        (Term.fix ((tr e.lift t).subs γR 1)) := by
    intro m' W' hm V
    have H := ih m' W' _ _ hm V
    rw [← AsyncRaTT.Term.subst_subst hγA] at H
    rw [show ((MVal.delay (Term.fix ((tr e.lift t).subs γR 1))).val :: γR)
        = (Term.delay (Term.fix ((tr e.lift t).subs γR 1)) :: γR) from rfl,
      ← Term.subs_subs_closed hγR] at H
    obtain ⟨a₂, σ₂, r₂, ε₂, RA₂, RR₂, V₂⟩ := TRel_def.mp H
    exact TRel.intro RA₂ (Eval.fix RR₂) V₂
  -- Löb induction: the recursive value is related at every index below `m`
  have key : ∀ (m' : Nat), m' ≤ m → ∀ W' : World, VRel Δ m' (.always A) W'
      (.dfix (t.subst γA 1)) (MVal.delay (Term.fix ((tr e.lift t).subs γR 1))) := by
    intro m'
    induction m' using Nat.strong_induction_on with
    | _ m' IH =>
      intro hm W'
      refine VRel.always_iff.mpr
        ⟨t.subst γA 1, Term.fix ((tr e.lift t).subs γR 1), rfl, htA, rfl, hsR, ?_⟩
      intro m₃ W₃ hm₃
      exact hstep m₃ W₃ (by omega) (IH m₃ hm₃ (by omega) W₃)
  obtain ⟨a₂, σ₂, r₂, ε₂, RA₂, RR₂, V₂⟩ :=
    TRel_def.mp (hstep m W (Nat.le_refl m) (key m (Nat.le_refl m) W))
  exact TRel.intro (.fix RA₂) RR₂ V₂

------------------------------------------------
-- Delayed computations                       --
------------------------------------------------

theorem compat_never {Δ m A W} : TRel Δ m (.later A) W .never .never := by
  refine TRel.intro .never (Eval.value IsMValue.never) ?_
  have hbody : ∀ (Obl : World → AsyncRaTT.Event → AsyncRaTT.Term → MVal → Prop),
      LaterRel Δ A Obl ⟨W.σ, W.ε⟩ (.loc (W.σ.fresh ∅)) MVal.never := by
    intro Obl
    refine ⟨.inl ⟨_, rfl⟩, trivial, fun es e Wk W' Ts Tk hes => ⟨?_, fun hκ => ?_⟩⟩
    · simp [MVal.ticked, MVal.never, Term.ticked, AsyncRaTT.Term.clockOf, AsyncRaTT.Store.fresh]
    · simp [AsyncRaTT.Term.clockOf, AsyncRaTT.Store.fresh] at hκ
  exact VRel.later_iff.mpr (hbody _)

theorem compat_wait {Δ m A W κ} : Δ.lookup κ = some A →
    TRel Δ m (.later A) W (.wait κ) (.wait (.chan κ)) := by
  intro L
  refine TRel.intro (.value trivial) (Eval.wait (Eval.value IsMValue.chan)) ?_
  have hticked : ∀ (η : Heap) (c : Chan),
      ((MVal.wait κ).ticked η c = true ↔ c ∈ (AsyncRaTT.Term.wait κ).clockOf) := by
    intro η c; simp [MVal.ticked, MVal.wait, Term.ticked, AsyncRaTT.Term.clockOf]
  refine VRel.later_iff.mpr
    ⟨.inr ⟨κ, rfl, L⟩, trivial, fun es e Wk W' Ts Tk hes => ⟨hticked _ _, fun hκ m' _ => ?_⟩⟩
  have hc : e.chan = κ := by simpa [AsyncRaTT.Term.clockOf] using hκ
  obtain ⟨A', hlook, hval, hv, Tv⟩ := Tk.event
  rw [hc, L] at hlook
  cases hlook
  obtain ⟨η, hη, hσ⟩ := Tk.async
  obtain ⟨ηN, ηL, hW'σ⟩ := AsyncRaTT.Store.tick_le_inv hσ
  obtain ⟨h, V⟩ := VRel.of_valueType (m := m') (W := W') hval Tv hv
  refine ⟨e.val, W'.σ, ⟨translate e.val, h⟩, W'.ε, ?_, ?_, V⟩
  · rw [hW'σ, ← hc]; exact AsyncRaTT.Eval.advWait
  · rw [← hc]; exact Adv.wait (Eval.value h)

theorem compat_advA {Δ Γ e S m W} {γA : List AsyncRaTT.Term} {γR : List Term} {z A} :
    CRel Δ Γ e S m W γA γR → S z → Γ.lookup z = some (.always A, .tick) →
    TRel Δ m A W ((AsyncRaTT.Term.advA (.var z)).subst γA 0)
      ((tr e (.advA (.var z))).subs γR 0) := by
  intro C hS L
  obtain ⟨a, r, hA, hR, AR⟩ := C.advA hS L
  rw [show (AsyncRaTT.Term.advA (.var z)).subst γA 0
      = .advA ((AsyncRaTT.Term.var z).subst γA 0) from rfl,
    AsyncRaTT.Term.subst_var_zero hA,
    show (tr e (.advA (.var z))).subs γR 0 = r.val from Term.subs_var_zero hR]
  exact EvalRel.toTRel AR

theorem compat_adv {Δ Γ e S m W} {γA : List AsyncRaTT.Term} {γR : List Term}
    {Γ₀ : AsyncRaTT.Ctx} {v t : AsyncRaTT.Term} {k A} (C : CRel Δ Γ e S m W γA γR)
    (Lt : Γ.LastTick Γ₀ (.cl v) k) (Vv : v.IsValue)
    (Tv : AsyncRaTT.HasType Δ Γ₀ v (.later A)) (ht : t = v.rename (· + k))
    (hv : v.ClosedAt (γA.length - k)) (hk : k ≤ γA.length) :
    TRel Δ m A W ((AsyncRaTT.Term.adv t).subst γA 0) ((tr e (.adv t)).subs γR 0) := by
  obtain ⟨r, hR, TR⟩ := C.tick Lt (.cl Vv Tv)
  subst ht
  rw [show (AsyncRaTT.Term.adv (v.rename (· + k))).subst γA 0
      = .adv ((v.rename (· + k)).subst γA 0) from rfl,
    AsyncRaTT.Term.rename_add_subst hv hk,
    show (tr e (.adv (v.rename (· + k)))).subs γR 0 = r.val from Term.subs_var_zero hR]
  exact EvalRel.toTRel TR

theorem compat_select {Δ Γ e S m W} {γA : List AsyncRaTT.Term} {γR : List Term}
    {Γ₀ : AsyncRaTT.Ctx} {v₁ v₂ t₁ t₂ : AsyncRaTT.Term} {k A₁ A₂} (C : CRel Δ Γ e S m W γA γR)
    (Lt : Γ.LastTick Γ₀ (.union (.cl v₁) (.cl v₂)) k) (V₁ : v₁.IsValue) (V₂ : v₂.IsValue)
    (T₁ : AsyncRaTT.HasType Δ Γ₀ v₁ (.later A₁)) (T₂ : AsyncRaTT.HasType Δ Γ₀ v₂ (.later A₂))
    (ht₁ : t₁ = v₁.rename (· + k)) (ht₂ : t₂ = v₂.rename (· + k))
    (hv₁ : v₁.ClosedAt (γA.length - k)) (hv₂ : v₂.ClosedAt (γA.length - k))
    (hk : k ≤ γA.length) :
    TRel Δ m (A₁.selectTy A₂) W ((AsyncRaTT.Term.select t₁ t₂).subst γA 0)
      ((tr e (.select t₁ t₂)).subs γR 0) := by
  obtain ⟨r, hR, TR⟩ := C.tick Lt (.union (.cl V₁ T₁) (.cl V₂ T₂))
  subst ht₁; subst ht₂
  rw [show (AsyncRaTT.Term.select (v₁.rename (· + k)) (v₂.rename (· + k))).subst γA 0
      = .select ((v₁.rename (· + k)).subst γA 0) ((v₂.rename (· + k)).subst γA 0) from rfl,
    AsyncRaTT.Term.rename_add_subst hv₁ hk, AsyncRaTT.Term.rename_add_subst hv₂ hk,
    show (tr e (.select (v₁.rename (· + k)) (v₂.rename (· + k)))).subs γR 0 = r.val from
      Term.subs_var_zero hR]
  exact EvalRel.toTRel TR

------------------------------------------------
-- Recursion on numerals                      --
------------------------------------------------

/-- The recursion of `rec_Nat`, by induction on the numeral `j` the scrutinee
`U` evaluates to; the base case's Rizzo value `us` is computed once. -/
lemma recNat_rel {Δ m A} {W : World} {s t : AsyncRaTT.Term} {sR fb : Term} {us : MVal}
    {εs : Env} : us.val.Closed → fb.ClosedAt 2 → (sR, W.ε) ⇓ (us, εs) →
    (∀ W' : World, W.le W' → TRel Δ m A W' s sR) →
    (∀ (W' : World) (a₁ a₂ : AsyncRaTT.Term) (r₁ r₂ : MVal), W.le W' →
      VRel Δ m .nat W' a₁ r₁ → VRel Δ m A W' a₂ r₂ →
      TRel Δ m A W' (t.subst [a₂, a₁] 0) (fb.subs [r₂.val, r₁.val] 0)) →
    ∀ (j : Nat) (U : AsyncRaTT.Term) (σ₀ σ : AsyncRaTT.Store) (ε : Env),
      AsyncRaTT.Eval U σ₀ (numA j) σ → W.σ.le σ → εs.now.le ε.now → εs.chans.le ε.chans →
      ∃ v σ', ∃ r : MVal, ∃ ε',
        AsyncRaTT.Eval (.recNat A s t U) σ₀ v σ' ∧
        (Term.recur (𝟭 ⨁ Typ.α₀) (trTyp A) (Term.recNatBody us.val (MVal.lam (Term.lam fb)).val)
          (Term.numeral j), ε) ⇓ (r, ε') ∧
        VRel Δ m A ⟨σ', ε'⟩ v r := by
  intro hus hfb RRs ih_s ih_t
  have hfv : (MVal.lam (Term.lam fb)).val.Closed := hfb
  intro j
  induction j with
  | zero =>
    intro U σ₀ σ ε RU hσ hε₁ hε₂
    obtain ⟨v, σ', us', εs', RAs', RRs', Vs'⟩ :=
      TRel_def.mp (ih_s ⟨σ, W.ε⟩ ⟨hσ, AList.refl _, AList.refl _⟩)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (RRs.determ RRs')
    exact ⟨v, σ', us, ε, .recNatZero RU RAs',
      Eval.recur_numeral_zero hus hfv (Eval.value us.property),
      VRel.mono (W := ⟨σ', εs⟩) (W' := ⟨σ', ε⟩) ⟨.refl _, hε₁, hε₂⟩ Vs'⟩
  | succ j IH =>
    intro U σ₀ σ ε RU hσ hε₁ hε₂
    obtain ⟨v', σ'', r', ε₁, RArec, RRrec, Vrec⟩ :=
      IH (numA j) σ σ ε (.value (numA_isValue j)) hσ hε₁ hε₂
    have hW₁ : W.le ⟨σ'', ε₁⟩ :=
      ⟨hσ.trans RArec.incr, (RRs.incr.store.now.trans hε₁).trans RRrec.incr.store.now,
        (RRs.incr.chans.trans hε₂).trans RRrec.incr.chans⟩
    obtain ⟨w, σ''', rw, ε₂, RAb, RRb, Vb⟩ := TRel_def.mp
      (ih_t ⟨σ'', ε₁⟩ (numA j) v' ⟨Term.numeral j, Term.numeral_isMValue j⟩ r' hW₁
        (VRel.nat_def.mpr ⟨j, rfl, rfl⟩) Vrec)
    exact ⟨w, σ''', rw, ε₂, .recNatSuc RU RArec RAb, Eval.recur_numeral_succ hus hfb RRrec RRb, Vb⟩

theorem compat_recNat {Δ m A} {W : World} {γA : List AsyncRaTT.Term} {γR : List Term} {e : TrEnv}
    {s t u : AsyncRaTT.Term} : (∀ a ∈ γA, a.Closed) → (∀ v ∈ γR, v.Closed) →
    ((tr e.lift.lift t).subs γR 2).ClosedAt 2 →
    (∀ W' : World, W.le W' → TRel Δ m A W' (s.subst γA 0) ((tr e s).subs γR 0)) →
    (∀ W' : World, W.le W' → TRel Δ m .nat W' (u.subst γA 0) ((tr e u).subs γR 0)) →
    (∀ (W' : World) (a₁ a₂ : AsyncRaTT.Term) (r₁ r₂ : MVal), W.le W' →
      VRel Δ m .nat W' a₁ r₁ → VRel Δ m A W' a₂ r₂ →
      TRel Δ m A W' (t.subst (a₂ :: a₁ :: γA) 0)
        ((tr e.lift.lift t).subs (r₂.val :: r₁.val :: γR) 0)) →
    TRel Δ m A W ((AsyncRaTT.Term.recNat A s t u).subst γA 0)
      ((tr e (.recNat A s t u)).subs γR 0) := by
  intro hγA hγR hfb ih_s ih_u ih_t
  -- the Rizzo value of the base case, computed once
  obtain ⟨vs0, σs0, us, εs, RAs0, RRs, Vs0⟩ := TRel_def.mp (ih_s W (World.le.refl W))
  have hus : us.val.Closed := Vs0.closedR
  -- the scrutinee, and the recursion on the numeral it evaluates to
  obtain ⟨vu, σu, ru, εu, RAu, RRu, Vu⟩ :=
    TRel_def.mp (ih_u ⟨W.σ, εs⟩ (World.le.of_eval (.refl _) RRs.incr))
  obtain ⟨n, rfl, hru⟩ := VRel.nat_def.mp Vu
  obtain ⟨v, σ', r, ε', RA, RR, V⟩ := recNat_rel (t := t.subst γA 2) hus hfb RRs ih_s
    (fun W' a₁ a₂ r₁ r₂ hW V₁ V₂ => by
      rw [show (t.subst γA 2).subst [a₂, a₁] 0 = t.subst (a₂ :: a₁ :: γA) 0 from
          AsyncRaTT.Term.subst_append_closed hγA (δ := [a₂, a₁]) (j := 0),
        show ((tr e.lift.lift t).subs γR 2).subs [r₂.val, r₁.val] 0
          = (tr e.lift.lift t).subs (r₂.val :: r₁.val :: γR) 0 from
          Term.subs_append_closed hγR (δ := [r₂.val, r₁.val]) (j := 0)]
      exact ih_t W' a₁ a₂ r₁ r₂ hW V₁ V₂)
    n (u.subst γA 0) W.σ σu εu RAu RAu.incr RRu.incr.store.now RRu.incr.chans
  refine TRel.intro RA ?_ V
  rw [show (tr e (.recNat A s t u)).subs γR 0
      = Term.app (Term.app (Term.app (Term.recNatFn (trTyp A)) ((tr e s).subs γR 0))
          (Term.lam (Term.lam ((tr e.lift.lift t).subs γR 2)))) ((tr e u).subs γR 0) from by
    simp [tr, Term.subs, (Term.recNatFn_closed (B := trTyp A)).subs]]
  exact Eval.recNatFn_app (fv := MVal.lam (Term.lam _)) hus hfb RRs (Eval.value IsMValue.lam) RRu
    (hru ▸ RR)

end ToRizzo
