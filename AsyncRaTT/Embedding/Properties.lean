import AsyncRaTT.Embedding.LogicalRelation

/-!
Basic properties of the logical relation of the embedding.
-/

namespace ToRizzo

--------------------------------------------
-- Properties of `Clocked` and `LaterRel`  --
--------------------------------------------

namespace Clocked

variable {Δ : AsyncRaTT.ChanCtx} {Θ : Finset Chan} {Obl : World → AsyncRaTT.Event → Prop}
  {W W' Wk : World} {r : MVal}

lemma weaken {Obl' : World → AsyncRaTT.Event → Prop} : (∀ W e, Obl W e → Obl' W e) →
    Clocked Δ Θ Obl W r → Clocked Δ Θ Obl' W r := fun h => fun ⟨hc, H⟩ =>
  ⟨hc, fun es e Wk W' Ts T hes => ⟨(H es e Wk W' Ts T hes).1, fun hκ =>
    h _ _ ((H es e Wk W' Ts T hes).2 hκ)⟩⟩

lemma of_le : W.le W' → Clocked Δ Θ Obl W r → Clocked Δ Θ Obl W' r := by
  intro hW ⟨hc, H⟩
  refine ⟨hc, fun es e Wk W'' Ts T hes => ?_⟩
  cases Ts with
  | nil => exact H [] e W W'' .nil (T.of_le hW) hes
  | cons T' Ts' => exact H _ e _ W'' (.cons (T'.of_le hW) Ts') T hes

/-- Being clocked persists across a tick irrelevant for the clock. -/
lemma persist {e} : Tick Δ (Valid r.val) W e W' → e.chan ∉ Θ →
    Clocked Δ Θ Obl W r → Clocked Δ Θ Obl W' r := by
  intro T hκ
  intro ⟨hc, H⟩
  exact ⟨hc, fun es e' Wk W'' Ts T' hes =>
    H (e :: es) e' Wk W'' (.cons T Ts) T' (List.forall_mem_cons.mpr ⟨hκ, hes⟩)⟩

/-- The tick agreement, after a sequence of irrelevant ticks. -/
lemma ticked {es e} : Clocked Δ Θ Obl W r → Ticks Δ (Valid r.val) W es Wk →
    Tick Δ (Valid r.val) Wk e W' → (∀ e' ∈ es, e'.chan ∉ Θ) →
    (r.ticked W'.ε.now e.chan = true ↔ e.chan ∈ Θ) :=
  fun C Ts Tk hes => (C.2 es e Wk W' Ts Tk hes).1

/-- The obligation at a relevant tick, after a sequence of irrelevant ticks. -/
lemma obl {es e} : Clocked Δ Θ Obl W r → Ticks Δ (Valid r.val) W es Wk →
    Tick Δ (Valid r.val) Wk e W' → (∀ e' ∈ es, e'.chan ∉ Θ) → e.chan ∈ Θ → Obl W' e :=
  fun C Ts Tk hes hκ => (C.2 es e Wk W' Ts Tk hes).2 hκ

end Clocked

lemma LaterRel.weaken {Obl Obl' : World → AsyncRaTT.Event → AsyncRaTT.Term → MVal → Prop} :
    (∀ W e a r, Obl W e a r → Obl' W e a r) → LaterRel Δ A Obl W a r → LaterRel Δ A Obl' W a r :=
  fun h => fun ⟨S, C⟩ => ⟨S, C.weaken fun _ _ => h _ _ _ _⟩

lemma AdvObl.weaken {R R' : World → AsyncRaTT.Term → MVal → Prop} :
    (∀ W a r, R W a r → R' W a r) → AdvObl R W e a r → AdvObl R' W e a r := by
  intro h
  intro ⟨a', σ', r', ε', Ra, Rr, hR⟩
  exact ⟨a', σ', r', ε', Ra, Rr, h _ _ _ hR⟩

lemma LaterRel.of_le : W.le W' → LaterRel Δ A R W a r → LaterRel Δ A R W' a r :=
  fun hW ⟨S, C⟩ => ⟨S, C.of_le hW⟩

/-- The relation at `Ⓔ A` persists across a tick irrelevant for the clock of `a`. -/
lemma LaterRel.persist : Tick Δ (Valid r.val) W e W' → e.chan ∉ a.clockOf →
    LaterRel Δ A R W a r → LaterRel Δ A R W' a r :=
  fun T hκ => fun ⟨S, C⟩ => ⟨S, C.persist T hκ⟩

--------------------------------
-- Unfolding the relation     --
--------------------------------

/-
One unfolding of `VRel` per type former; unlike `simp only [VRel]` they do
not unfold the component types, and state the Rizzo value as an `MVal`
equation so that an `rfl` pattern can substitute it.
-/

lemma VRel.unit_def {Δ m W a} {r : MVal} :
    VRel Δ m .unit W a r ↔ a = .unit ∧ r.val = .unit := by rw [VRel]

lemma VRel.nat_def {Δ m W a} {r : MVal} :
    VRel Δ m .nat W a r ↔ ∃ n, a = numA n ∧ r.val = Term.numeral n := by rw [VRel]

lemma VRel.prod_def {Δ m A B W a} {r : MVal} :
    VRel Δ m (.prod A B) W a r ↔ ∃ a₁ a₂, ∃ r₁ r₂ : MVal,
      a = .pair a₁ a₂ ∧ r = MVal.pair r₁ r₂ ∧
        VRel Δ m A W a₁ r₁ ∧ VRel Δ m B W a₂ r₂ := by
  rw [VRel]; simp only [Subtype.ext_iff]; exact Iff.rfl

lemma VRel.sum_def {Δ m A B W a} {r : MVal} :
    VRel Δ m (.sum A B) W a r ↔
      (∃ a', ∃ r' : MVal, a = .in1 a' ∧ r = MVal.in1 r' ∧ VRel Δ m A W a' r') ∨
      (∃ a', ∃ r' : MVal, a = .in2 a' ∧ r = MVal.in2 r' ∧ VRel Δ m B W a' r') := by
  rw [VRel]; simp only [Subtype.ext_iff]; exact Iff.rfl

lemma VRel.arr_def {Δ m A B W a} {r : MVal} :
    VRel Δ m (.arr A B) W a r ↔ ∃ t s, a = .lam t ∧ t.ClosedAt 1 ∧ r = MVal.lam s ∧
      s.ClosedAt 1 ∧ ∀ m' W', m' ≤ m → W.le W' → ∀ a', ∀ r' : MVal, VRel Δ m' A W' a' r' →
        TRel Δ m' B W' (t.subst [a'] 0) (s.sub r'.val) := by
  rw [VRel]; simp only [Subtype.ext_iff]; exact Iff.rfl

lemma VRel.box_def {Δ m A W a} {r : MVal} :
    VRel Δ m (.box A) W a r ↔ ∃ t s, a = .box t ∧ t.Closed ∧ r = MVal.lam s ∧ s.ClosedAt 1 ∧
      ∀ m' W', m' ≤ m → TRel Δ m' A W' t (s.sub .unit) := by
  rw [VRel]; simp only [Subtype.ext_iff]; exact Iff.rfl

/-- One unfolding at `Ⓐ A`, uniformly in the step index. -/
lemma VRel.always_iff {Δ m A W a} {r : MVal} :
    VRel Δ m (.always A) W a r ↔ ∃ t s, a = .dfix t ∧ t.ClosedAt 1 ∧ r = MVal.delay s ∧
      s.Closed ∧ ∀ m' W', m' < m → TRel Δ m' A W' (t.subst [.dfix t] 0) s := by
  cases m <;> rw [VRel] <;> simp only [Subtype.ext_iff]
  · exact ⟨fun ⟨t, s, h₁, h₂, h₃, h₄⟩ => ⟨t, s, h₁, h₂, h₃, h₄, fun _ _ h => absurd h (by omega)⟩,
      fun ⟨t, s, h₁, h₂, h₃, h₄, _⟩ => ⟨t, s, h₁, h₂, h₃, h₄⟩⟩
  · exact ⟨fun ⟨t, s, h₁, h₂, h₃, h₄, H⟩ => ⟨t, s, h₁, h₂, h₃, h₄, fun m' W' h => H m' W' (by omega)⟩,
      fun ⟨t, s, h₁, h₂, h₃, h₄, H⟩ => ⟨t, s, h₁, h₂, h₃, h₄, fun m' W' h => H m' W' (by omega)⟩⟩

/-- One unfolding at `Ⓔ X`, uniformly in the step index: the obligation
only applies at a positive index. -/
lemma VRel.later_iff {Δ m X W a} {r : MVal} :
    VRel Δ m (.later X) W a r ↔
      LaterRel Δ X (fun W' e a r => ∀ k, m = k + 1 →
        AdvObl (fun W'' a' r' => VRel Δ k X W'' a' r') W' e a r) W a r := by
  cases m <;> rw [VRel]
  · exact ⟨LaterRel.weaken fun _ _ _ _ _ k hk => absurd hk (by omega),
      LaterRel.weaken fun _ _ _ _ _ => trivial⟩
  · exact ⟨LaterRel.weaken fun _ _ _ _ h k hk => by cases hk; exact h,
      LaterRel.weaken fun _ _ _ _ h => h _ rfl⟩

/-- One unfolding at a signal type, not unfolding the relation for the tail. -/
lemma VRel.sig_def {Δ m A W a} {r : MVal} :
    VRel Δ m (.sig A) W a r ↔ ∃ A' v b L s, a = .into A' (.pair v b) ∧ r = MVal.loc L ∧
      W.ε.now.lookup L = some s ∧ s.type = trTyp A ∧
      VRel Δ m A W v s.head ∧ VRel Δ m (.later (.sig A)) W b (MVal.tail L) := by
  rw [VRel]; simp only [Subtype.ext_iff]; exact Iff.rfl

/-- Monotonicity at `Ⓔ X` in world and step index, given downward closure at `X`. -/
lemma VRel.later_mono_le {Δ m m'} {X : AsyncRaTT.Typ} :
    (∀ j < m, ∀ {k W a r}, k ≤ j → VRel Δ j X W a r → VRel Δ k X W a r) →
    m' ≤ m → W.le W' → VRel Δ m (.later X) W a r → VRel Δ m' (.later X) W' a r := by
  intro h
  intro hm hW V
  refine VRel.later_iff.mpr (LaterRel.of_le hW (LaterRel.weaken ?_ (VRel.later_iff.mp V)))
  intro W₁ e a₁ r₁ H k hk
  subst hk
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  exact (H j rfl).weaken fun _ _ _ => h j (by omega) (by omega)

lemma VRel.later_shape {Δ m X W a} {r : MVal} :
    VRel Δ m (.later X) W a r → EShape Δ X a ∧ r.val.Closed := by
  intro V; exact ⟨(VRel.later_iff.mp V).1, (VRel.later_iff.mp V).2.1⟩

--------------------------------
-- Closedness                 --
--------------------------------

/-- The Async RaTT side is a value, and both sides are closed. -/
lemma VRel.value_closed {Δ} : ∀ {A m W a} {r : MVal}, VRel Δ m A W a r →
    a.IsValue ∧ a.Closed ∧ r.val.Closed := by
  intro A
  induction A with
  | unit =>
    intro m W a r V
    obtain ⟨rfl, hr⟩ := VRel.unit_def.mp V
    exact ⟨trivial, trivial, by rw [hr]; trivial⟩
  | nat =>
    intro m W a r V
    obtain ⟨n, rfl, hr⟩ := VRel.nat_def.mp V
    exact ⟨numA_isValue n, numA_closed n, by rw [hr]; exact Term.numeral_closed n⟩
  | prod A B ihA ihB =>
    intro m W a r V
    obtain ⟨a₁, a₂, r₁, r₂, rfl, rfl, V₁, V₂⟩ := VRel.prod_def.mp V
    obtain ⟨v₁, c₁, c₁'⟩ := ihA V₁
    obtain ⟨v₂, c₂, c₂'⟩ := ihB V₂
    exact ⟨⟨v₁, v₂⟩, ⟨c₁, c₂⟩, ⟨c₁', c₂'⟩⟩
  | sum A B ihA ihB =>
    intro m W a r V
    rcases VRel.sum_def.mp V with ⟨a', r', rfl, rfl, V'⟩ | ⟨a', r', rfl, rfl, V'⟩
    · have h := ihA V'; exact h
    · have h := ihB V'; exact h
  | arr A B _ _ =>
    intro m W a r V
    obtain ⟨t, s, rfl, ht, rfl, hs, -⟩ := VRel.arr_def.mp V
    exact ⟨trivial, ht, hs⟩
  | box A _ =>
    intro m W a r V
    obtain ⟨t, s, rfl, ht, rfl, hs, -⟩ := VRel.box_def.mp V
    exact ⟨trivial, ht, hs⟩
  | always A _ =>
    intro m W a r V
    obtain ⟨t, s, rfl, ht, rfl, hs, -⟩ := VRel.always_iff.mp V
    exact ⟨trivial, ht, hs⟩
  | later A _ =>
    intro m W a r V
    obtain ⟨S, hc⟩ := V.later_shape
    rcases S with ⟨l, rfl⟩ | ⟨κ, rfl, -⟩ <;> exact ⟨trivial, trivial, hc⟩
  | sig A ihA =>
    intro m W a r V
    obtain ⟨A', v, b, L, s, rfl, rfl, -, -, Vv, Vb⟩ := VRel.sig_def.mp V
    obtain ⟨hv, hc, -⟩ := ihA Vv
    rcases Vb.later_shape.1 with ⟨l, rfl⟩ | ⟨κ, rfl, -⟩ <;>
      exact ⟨⟨hv, trivial⟩, ⟨hc, trivial⟩, trivial⟩

lemma VRel.valueA : VRel Δ m A W a r → a.IsValue := fun V => V.value_closed.1

lemma VRel.closedA : VRel Δ m A W a r → a.Closed := fun V => V.value_closed.2.1

lemma VRel.closedR : VRel Δ m A W a r → r.val.Closed := fun V => V.value_closed.2.2

--------------------------------
-- Monotonicity               --
--------------------------------

/-- Kripke monotonicity and downward closure in the step index, in one. -/
lemma VRel.mono_le {Δ} : ∀ {m m' A W W' a r}, m' ≤ m → W.le W' →
    VRel Δ m A W a r → VRel Δ m' A W' a r := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro m' A
    induction A with
    | unit => intro W W' a r _ _ V; exact VRel.unit_def.mpr (VRel.unit_def.mp V)
    | nat => intro W W' a r _ _ V; exact VRel.nat_def.mpr (VRel.nat_def.mp V)
    | prod A B ihA ihB =>
      intro W W' a r hm hW V
      obtain ⟨a₁, a₂, r₁, r₂, rfl, rfl, V₁, V₂⟩ := VRel.prod_def.mp V
      exact VRel.prod_def.mpr ⟨a₁, a₂, r₁, r₂, rfl, rfl, ihA hm hW V₁, ihB hm hW V₂⟩
    | sum A B ihA ihB =>
      intro W W' a r hm hW V
      rcases VRel.sum_def.mp V with ⟨a', r', rfl, rfl, V'⟩ | ⟨a', r', rfl, rfl, V'⟩
      · exact VRel.sum_def.mpr (.inl ⟨a', r', rfl, rfl, ihA hm hW V'⟩)
      · exact VRel.sum_def.mpr (.inr ⟨a', r', rfl, rfl, ihB hm hW V'⟩)
    | arr A B _ _ =>
      intro W W' a r hm hW V
      obtain ⟨t, s, rfl, ht, rfl, hs, H⟩ := VRel.arr_def.mp V
      exact VRel.arr_def.mpr ⟨t, s, rfl, ht, rfl, hs,
        fun k W'' hk hW'' => H k W'' (by omega) (hW.trans hW'')⟩
    | box A _ =>
      intro W W' a r hm hW V
      obtain ⟨t, s, rfl, ht, rfl, hs, H⟩ := VRel.box_def.mp V
      exact VRel.box_def.mpr ⟨t, s, rfl, ht, rfl, hs, fun k W'' hk => H k W'' (by omega)⟩
    | always A _ =>
      intro W W' a r hm hW V
      obtain ⟨t, s, rfl, ht, rfl, hs, H⟩ := VRel.always_iff.mp V
      exact VRel.always_iff.mpr ⟨t, s, rfl, ht, rfl, hs, fun k W'' hk => H k W'' (by omega)⟩
    | later A _ =>
      intro W W' a r hm hW V
      exact VRel.later_mono_le (fun j hj _ _ _ _ hk => ih j hj hk (.refl _)) hm hW V
    | sig A ihA =>
      intro W W' a r hm hW V
      obtain ⟨A', v, b, L, s, rfl, rfl, hlook, htype, Vv, Vb⟩ := VRel.sig_def.mp V
      refine VRel.sig_def.mpr ⟨A', v, b, L, s, rfl, rfl, ?_, htype, ihA hm hW Vv,
        VRel.later_mono_le (X := .sig A) (fun j hj _ _ _ _ hk => ih j hj hk (.refl _)) hm hW Vb⟩
      rw [← hlook]
      exact AList.lookup_eq_of_le_mem hW.now (mem_now_of_lookup hlook)

lemma VRel.mono {Δ A m W W' a r} : W.le W' → VRel Δ m A W a r → VRel Δ m A W' a r :=
  VRel.mono_le le_rfl

lemma VRel.down {Δ m A W a r} : VRel Δ (m + 1) A W a r → VRel Δ m A W a r :=
  VRel.mono_le (Nat.le_succ m) (.refl W)

--------------------------------
-- Stable types               --
--------------------------------

/-- The relation at a stable type does not depend on the world. -/
lemma VRel.stable {Δ} : ∀ {A m W W' a r}, A.Stable → VRel Δ m A W a r → VRel Δ m A W' a r := by
  intro A
  induction A with
  | unit => intro m W W' a r _ V; exact VRel.unit_def.mpr (VRel.unit_def.mp V)
  | nat => intro m W W' a r _ V; exact VRel.nat_def.mpr (VRel.nat_def.mp V)
  | prod A B ihA ihB =>
    intro m W W' a r hS V
    obtain ⟨a₁, a₂, r₁, r₂, rfl, rfl, V₁, V₂⟩ := VRel.prod_def.mp V
    exact VRel.prod_def.mpr ⟨a₁, a₂, r₁, r₂, rfl, rfl, ihA hS.1 V₁, ihB hS.2 V₂⟩
  | sum A B ihA ihB =>
    intro m W W' a r hS V
    rcases VRel.sum_def.mp V with ⟨a', r', rfl, rfl, V'⟩ | ⟨a', r', rfl, rfl, V'⟩
    · exact VRel.sum_def.mpr (.inl ⟨a', r', rfl, rfl, ihA hS.1 V'⟩)
    · exact VRel.sum_def.mpr (.inr ⟨a', r', rfl, rfl, ihB hS.2 V'⟩)
  | always A _ => intro m W W' a r _ V; exact VRel.always_iff.mpr (VRel.always_iff.mp V)
  | box A _ => intro m W W' a r _ V; exact VRel.box_def.mpr (VRel.box_def.mp V)
  | arr A B _ _ | later A _ | sig A _ => intro m W W' a r hS _; exact absurd hS (by simp [AsyncRaTT.Typ.Stable])

--------------------------------
-- Persistence                --
--------------------------------

/-- The relation at `Ⓔ X` persists across a tick irrelevant for the clock of `a`. -/
lemma VRel.persist {Δ} {X : AsyncRaTT.Typ} {r : MVal} :
    Tick Δ (Valid r.val) W e W' → e.chan ∉ a.clockOf →
    VRel Δ m (.later X) W a r → VRel Δ m (.later X) W' a r := by
  intro T hκ V
  exact VRel.later_iff.mpr (LaterRel.persist T hκ (VRel.later_iff.mp V))

/-- The relation at `Ⓔ X` persists across ticks irrelevant for the clock of `a`. -/
lemma VRel.persist_ticks {Δ m X} {a : AsyncRaTT.Term} {r : MVal} {W Wk es} :
    Ticks Δ (Valid r.val) W es Wk → (∀ e' ∈ es, e'.chan ∉ a.clockOf) →
    VRel Δ m (.later X) W a r → VRel Δ m (.later X) Wk a r :=
  fun Ts => Ts.induct_irrelevant fun T hκ V => VRel.persist T hκ V

--------------------------------------------
-- Projections of the relation at `Ⓔ X`   --
--------------------------------------------

/-- The tick agreement at `Ⓔ X`, after a sequence of irrelevant ticks. -/
lemma VRel.later_ticked_after {Δ m X W Wk W' es e a} {r : MVal} : VRel Δ m (.later X) W a r →
    Ticks Δ (Valid r.val) W es Wk → Tick Δ (Valid r.val) Wk e W' →
    (∀ e' ∈ es, e'.chan ∉ a.clockOf) → (r.ticked W'.ε.now e.chan = true ↔ e.chan ∈ a.clockOf) := by
  intro V Ts Tk hes
  exact (VRel.later_iff.mp V).2.ticked Ts Tk hes

/-- The advance obligation at `Ⓔ X`, after a sequence of irrelevant ticks. -/
lemma VRel.later_adv_after {Δ m X W Wk W' es e a} {r : MVal} : VRel Δ (m + 1) (.later X) W a r →
    Ticks Δ (Valid r.val) W es Wk → Tick Δ (Valid r.val) Wk e W' →
    (∀ e' ∈ es, e'.chan ∉ a.clockOf) → e.chan ∈ a.clockOf →
    ∃ a' σ', ∃ r' : MVal, ∃ ε', AsyncRaTT.Eval (.adv a) W'.σ a' σ' ∧
      (r, W'.ε) [trEvent e]⇘ (r', ε') ∧ VRel Δ m X ⟨σ', ε'⟩ a' r' := by
  intro V Ts Tk hes hκ
  exact (VRel.later_iff.mp V).2.obl Ts Tk hes hκ m rfl

lemma VRel.later_ticked {Δ m X W W' e a} {r : MVal} : VRel Δ m (.later X) W a r →
    Tick Δ (Valid r.val) W e W' → (r.ticked W'.ε.now e.chan = true ↔ e.chan ∈ a.clockOf) :=
  fun V T => V.later_ticked_after .nil T (by simp)

lemma VRel.later_adv {Δ m X W W' e a} {r : MVal} : VRel Δ (m + 1) (.later X) W a r →
    Tick Δ (Valid r.val) W e W' → e.chan ∈ a.clockOf →
    ∃ a' σ', ∃ r' : MVal, ∃ ε', AsyncRaTT.Eval (.adv a) W'.σ a' σ' ∧
      (r, W'.ε) [trEvent e]⇘ (r', ε') ∧ VRel Δ m X ⟨σ', ε'⟩ a' r' :=
  fun V T hκ => V.later_adv_after .nil T (by simp) hκ

--------------------------------
-- The term relation          --
--------------------------------

lemma TRel.intro {r : MVal} : AsyncRaTT.Eval a W.σ a' σ' → (s, W.ε) ⇓ (r, ε') →
    VRel Δ m A ⟨σ', ε'⟩ a' r → TRel Δ m A W a s :=
  fun Ra Rr V => TRel_def.mpr ⟨a', σ', r, ε', Ra, Rr, V⟩

--------------------------------
-- The value of a tick        --
--------------------------------

lemma EvalRel.mono {Δ u A m} {W W' : World} {r} :
    W.le W' → EvalRel Δ u A m W r → EvalRel Δ u A m W' r := fun hW ER σ' hσ =>
  let ⟨b, σ'', Rb, V⟩ := ER σ' (hW.store.trans hσ)
  ⟨b, σ'', Rb, V.mono (W := ⟨σ'', W.ε⟩) ⟨.refl _, hW.now, hW.chans⟩⟩

lemma EvalRel.down {Δ u A m W r} :
    EvalRel Δ u A (m + 1) W r → EvalRel Δ u A m W r := fun ER σ' hσ =>
  let ⟨b, σ'', Rb, V⟩ := ER σ' hσ; ⟨b, σ'', Rb, V.down⟩

lemma EvalRel.closed {Δ u A m W} {r : MVal} : EvalRel Δ u A m W r → r.val.Closed :=
  fun ER => let ⟨_, _, _, V⟩ := ER W.σ (.refl _); V.closedR

lemma EvalRel.toTRel {Δ u A m W} {r : MVal} : EvalRel Δ u A m W r → TRel Δ m A W u r.val :=
  fun ER => let ⟨_, _, Ra, V⟩ := ER W.σ (.refl _); TRel.intro Ra (Eval.value r.property) V

lemma TickRel.imp {Δ A A' m m'} {W W' : World} {r}
    (h : ∀ {u}, EvalRel Δ u A m W r → EvalRel Δ u A' m' W' r) :
    ∀ {θ}, TickRel Δ θ A m W r → TickRel Δ θ A' m' W' r := by
  intro θ
  match θ with
  | .cl _ | .union (.cl _) (.cl _) => exact h
  | .union (.cl _) (.union _ _) | .union (.union _ _) _ => exact id

lemma TickRel.mono {Δ θ A m} {W W' : World} {r} :
    W.le W' → TickRel Δ θ A m W r → TickRel Δ θ A m W' r :=
  fun hW => TickRel.imp (EvalRel.mono hW)

lemma TickRel.down {Δ θ A m} {W : World} {r} :
    TickRel Δ θ A (m + 1) W r → TickRel Δ θ A m W r :=
  TickRel.imp EvalRel.down

/-- The value provided by a tick is closed. -/
lemma TickRel.closed {Δ} : ∀ {θ A m} {W : World} {r : MVal},
    TickRel Δ θ A m W r → r.val.Closed := by
  intro θ
  match θ with
  | .cl _ | .union (.cl _) (.cl _) => intro A m W r; exact EvalRel.closed
  | .union (.cl _) (.union _ _) | .union (.union _ _) _ => intro _ _ _ _ h; exact h

--------------------------------
-- Clock expressions          --
--------------------------------

/-- The Rizzo value of a clock expression is closed. -/
lemma ClockRel.closed {Δ} : ∀ {θ A m} {W : World} {c : MVal},
    ClockRel Δ θ A m W c → c.val.Closed := by
  intro θ
  match θ with
  | .cl v => intro A m W c CR; simp only [ClockRel] at CR; exact CR.later_shape.2
  | .union θ₁ θ₂ => intro A m W c CR; exact CR.1

lemma ClockRel.mono {Δ} : ∀ {θ A m} {W W' : World} {c : MVal},
    W.le W' → ClockRel Δ θ A m W c → ClockRel Δ θ A m W' c := by
  intro θ
  match θ with
  | .cl v =>
    intro A m W W' c hW CR
    simp only [ClockRel] at CR ⊢
    exact VRel.mono hW CR
  | .union θ₁ θ₂ =>
    intro A m W W' c hW CR
    simp only [ClockRel] at CR ⊢
    exact CR.of_le hW

lemma ClockRel.ticked {Δ θ T m W W' Wk es e} {c : MVal} : ClockRel Δ θ T m W c →
    Ticks Δ (Valid c.val) W es Wk → Tick Δ (Valid c.val) Wk e W' →
    (∀ e' ∈ es, e'.chan ∉ θ.clockOf) → (c.ticked W'.ε.now e.chan = true ↔ e.chan ∈ θ.clockOf) := by
  intro CR Ts Tk hes
  match θ with
  | .cl v =>
    simp only [ClockRel] at CR
    exact CR.later_ticked_after Ts Tk hes
  | .union θ₁ θ₂ => exact Clocked.ticked CR Ts Tk hes

/-- Advancing the Rizzo value of a clock expression gives the value the
tick provides, related to every Async RaTT evaluation consuming the tick. -/
lemma ClockRel.adv {Δ θ T m W W' Wk es e} {c : MVal} : ClockRel Δ θ T (m + 1) W c →
    Ticks Δ (Valid c.val) W es Wk → Tick Δ (Valid c.val) Wk e W' →
    (∀ e' ∈ es, e'.chan ∉ θ.clockOf) → e.chan ∈ θ.clockOf →
    ∃ r : MVal, ∃ ε', (c, W'.ε) [trEvent e]⇘ (r, ε') ∧ TickRel Δ θ T m ⟨W'.σ, ε'⟩ r := by
  intro CR Ts Tk hes hκ
  match θ with
  | .cl v =>
    simp only [ClockRel] at CR
    obtain ⟨a', σ', r', ε', Ra, Rr, V⟩ := CR.later_adv_after Ts Tk hes hκ
    refine ⟨r', ε', Rr, fun σ₂ hσ => ?_⟩
    have Tk' : Tick Δ (Valid c.val) Wk e ⟨σ₂, W'.ε⟩ :=
      ⟨Tk.event, Tk.async.mono hσ, Tk.rizzo, Tk.valid⟩
    obtain ⟨a₂, σ₃, r₂, ε₂, Ra₂, Rr₂, V₂⟩ := CR.later_adv_after Ts Tk' hes hκ
    -- the Rizzo advance is deterministic
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Rr.determ Rr₂)
    exact ⟨a₂, σ₃, Ra₂, V₂⟩
  | .union θ₁ θ₂ => exact Clocked.obl CR Ts Tk hes hκ m rfl

--------------------------------
-- Values of type `Ⓐ B`       --
--------------------------------

/-- Forcing a value of type `Ⓐ B`: one Rizzo evaluation, related to every
Async RaTT evaluation of `adv∀ a` in any larger store. -/
lemma VRel.always_force {Δ m B W a} {r : MVal} {s ε} {σ : AsyncRaTT.Store} :
    VRel Δ (m + 1) (.always B) W a r → r.val = .delay s →
    ∃ (r' : MVal) (ε' : Env), (s, ε) ⇓ (r', ε') ∧ AdvARel Δ B m ⟨σ, ε'⟩ a r' := by
  intro V hr
  obtain ⟨t, s₀, rfl, ht, hr₀, hs₀, H⟩ := VRel.always_iff.mp V
  rw [hr₀] at hr
  cases hr
  obtain ⟨b, σ₁, r', ε', Rb, Rr, V'⟩ := TRel_def.mp (H m ⟨σ, ε⟩ (Nat.lt_succ_self _))
  refine ⟨r', ε', Rr, fun σ₂ hσ => ?_⟩
  obtain ⟨b₂, σ₃, r₂, ε₂, Rb₂, Rr₂, V₂⟩ := TRel_def.mp (H m ⟨σ₂, ε⟩ (Nat.lt_succ_self _))
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Rr.determ Rr₂)
  exact ⟨b₂, σ₃, .advA Rb₂, V₂⟩

lemma VRel.always_delay {Δ m B W a} {r : MVal} : VRel Δ m (.always B) W a r →
    ∃ s, r.val = Term.delay s := by
  intro V
  obtain ⟨t, s, -, -, rfl, -⟩ := VRel.always_iff.mp V; exact ⟨s, rfl⟩

--------------------------------
-- The context relation       --
--------------------------------

/-- The context relation is preserved by maps of the relations it records. -/
lemma CRel.map {m' W'} : (∀ {A a r}, VRel Δ m A W a r → VRel Δ m' A W' a r) →
    (∀ {θ A r}, TickRel Δ θ A m W r → TickRel Δ θ A m' W' r) →
    (∀ {u A r}, EvalRel Δ u A m W r → EvalRel Δ u A m' W' r) →
    CRel Δ Γ e S m W γA γR → CRel Δ Γ e S m' W' γA γR := fun hV hT hE => fun C =>
  ⟨C.closedA, C.valueA, C.closedR,
    fun L h => let ⟨a, r, hA, hR, V⟩ := C.var L h; ⟨a, r, hA, hR, hV V⟩,
    fun L CT => let ⟨r, hR, TR⟩ := C.tick L CT; ⟨r, hR, hT TR⟩,
    fun hS L => let ⟨a, r, hA, hR, AR⟩ := C.advA hS L; ⟨a, r, hA, hR, hE AR⟩⟩

lemma CRel.mono : W.le W' → CRel Δ Γ e S m W γA γR → CRel Δ Γ e S m W' γA γR :=
  fun hW => CRel.map (fun V => V.mono hW) (TickRel.mono hW) (EvalRel.mono hW)

lemma CRel.down : CRel Δ Γ e S (m + 1) W γA γR → CRel Δ Γ e S m W γA γR :=
  CRel.map VRel.down TickRel.down EvalRel.down

lemma CRel.lift {Γ : AsyncRaTT.Ctx} {r : MVal} : CRel Δ Γ e S m W γA γR → VRel Δ m A W a r →
    CRel Δ (Γ.var A) e.lift (liftS S) m W (a :: γA) (r.val :: γR) := by
  intro C V
  constructor
  · exact List.forall_mem_cons.mpr ⟨V.closedA, C.closedA⟩
  · exact List.forall_mem_cons.mpr ⟨V.valueA, C.valueA⟩
  · exact List.forall_mem_cons.mpr ⟨V.closedR, C.closedR⟩
  · intro x B acc L h
    cases x with
    | zero =>
      simp only [AsyncRaTT.Ctx.lookup, Option.some.injEq, Prod.mk.injEq] at L
      obtain ⟨rfl, rfl⟩ := L
      exact ⟨a, r, rfl, by simp [TrEnv.lift, AsyncRaTT.Ren.lift], V⟩
    | succ x =>
      obtain ⟨a', r', hA, hR, V'⟩ := C.var L h
      exact ⟨a', r', hA, by simpa [TrEnv.lift, AsyncRaTT.Ren.lift] using hR, V'⟩
  · intro Γ₀ θ k A' L CT
    cases L with
    | var L =>
      obtain ⟨r', hR, TR⟩ := C.tick L CT
      exact ⟨r', by simpa [TrEnv.lift] using hR, by simpa using TR⟩
  · intro z A' hS L
    cases z with
    | zero => simp [AsyncRaTT.Ctx.lookup] at L
    | succ z =>
      obtain ⟨a', r', hA, hR, AR⟩ := C.advA hS L
      exact ⟨a', r', hA, by simpa [TrEnv.lift, AsyncRaTT.Ren.lift] using hR, AR⟩

/-- Locking the context; the result holds in every world, since only stable
variables remain. -/
lemma CRel.lock {Γ : AsyncRaTT.Ctx} (C : CRel Δ Γ e S m W γA γR) (W' : World) :
    CRel Δ Γ.lock e (fun _ => True) m W' γA γR := by
  constructor
  · exact C.closedA
  · exact C.valueA
  · exact C.closedR
  · intro x B acc L h
    simp only [AsyncRaTT.Ctx.lookup, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at L
    obtain ⟨B', acc', L, rfl, rfl⟩ := L
    rcases h with h | h
    · exact absurd h (by simp)
    · obtain ⟨a, r, hA, hR, V⟩ := C.var L (Or.inr h)
      exact ⟨a, r, hA, hR, VRel.stable h V⟩
  · intro Γ₀ θ k A L _
    cases L
  · intro z A _ L
    simp only [AsyncRaTT.Ctx.lookup, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at L
    obtain ⟨-, -, -, -, h⟩ := L
    exact absurd h (by simp)

lemma CRel.down_le {Γ : AsyncRaTT.Ctx} : ∀ {m m'}, m' ≤ m →
    CRel Δ Γ e S m W γA γR → CRel Δ Γ e S m' W γA γR :=
  fun h => antitone_nat_of_succ_le (f := fun k => CRel Δ Γ e S k W γA γR) (fun _ => CRel.down) h

/-- Extending the Rizzo substitution by a thunk's argument (no Async RaTT counterpart). -/
lemma CRel.weaken : CRel Δ Γ e S m W γA γR → CRel Δ Γ e.weaken S m W γA (Term.unit :: γR) := by
  intro C
  refine ⟨C.closedA, C.valueA, List.forall_mem_cons.mpr ⟨trivial, C.closedR⟩, fun L h => ?_,
    fun L CT => ?_, fun hS L => ?_⟩
  · obtain ⟨a, r, hA, hR, V⟩ := C.var L h
    exact ⟨a, r, hA, by simpa [TrEnv.weaken] using hR, V⟩
  · obtain ⟨r, hR, TR⟩ := C.tick L CT
    exact ⟨r, by simpa [TrEnv.weaken] using hR, TR⟩
  · obtain ⟨a, r, hA, hR, AR⟩ := C.advA hS L
    exact ⟨a, r, hA, by simpa [TrEnv.weaken] using hR, AR⟩

--------------------------------
-- Value types                --
--------------------------------

/-- At a value type, the Rizzo value is the translation of the Async RaTT value. -/
lemma VRel.valueType {Δ} : ∀ {A m W a} {r : MVal}, A.IsValueType →
    VRel Δ m A W a r → r.val = translate a := by
  intro A
  induction A with
  | unit =>
    intro m W a r _ V
    obtain ⟨rfl, hr⟩ := VRel.unit_def.mp V
    exact hr
  | nat =>
    intro m W a r _ V
    obtain ⟨n, rfl, hr⟩ := VRel.nat_def.mp V
    rw [hr, translate_numA]
  | prod A B ihA ihB =>
    intro m W a r hT V
    obtain ⟨a₁, a₂, r₁, r₂, rfl, rfl, V₁, V₂⟩ := VRel.prod_def.mp V
    exact congrArg₂ Term.pair (ihA hT.1 V₁) (ihB hT.2 V₂)
  | sum A B ihA ihB =>
    intro m W a r hT V
    rcases VRel.sum_def.mp V with ⟨a', r', rfl, rfl, V'⟩ | ⟨a', r', rfl, rfl, V'⟩
    · exact congrArg Term.in1 (ihA hT.1 V')
    · exact congrArg Term.in2 (ihB hT.2 V')
  | arr A B _ _ | later A _ | always A _ | box A _ | sig A _ =>
    intro m W a r hT
    exact absurd hT (by simp [AsyncRaTT.Typ.IsValueType])

lemma VRel.of_valueType_aux {Δ} : ∀ {Γ A a}, AsyncRaTT.HasType Δ Γ a A → Γ = .nil →
    A.IsValueType → a.IsValue → ∀ (m : Nat) (W : World),
      ∃ h : IsMValue (translate a), VRel Δ m A W a ⟨translate a, h⟩ := by
  intro Γ A a T
  induction T using AsyncRaTT.HasType.rec (motive_2 := fun _ _ _ _ => True) with
  | var L h => intro hΓ; subst hΓ; simp at L
  | unit => intro _ _ _ m W; exact ⟨IsMValue.unit, VRel.unit_def.mpr ⟨rfl, rfl⟩⟩
  | zero =>
    intro _ _ _ m W
    exact ⟨IsMValue.cons (IsMValue.in1 IsMValue.unit), VRel.nat_def.mpr ⟨0, rfl, rfl⟩⟩
  | suc T ih =>
    intro hΓ _ hv m W
    obtain ⟨hm, V⟩ := ih hΓ trivial hv m W
    obtain ⟨n, rfl, -⟩ := VRel.nat_def.mp V
    have h : translate (.suc (numA n)) = Term.numeral (n + 1) := translate_numA (n + 1)
    exact ⟨h ▸ Term.numeral_isMValue (n + 1), VRel.nat_def.mpr ⟨n + 1, rfl, h⟩⟩
  | pair T₁ T₂ ih₁ ih₂ =>
    intro hΓ hT hv m W
    obtain ⟨h₁, V₁⟩ := ih₁ hΓ hT.1 hv.1 m W
    obtain ⟨h₂, V₂⟩ := ih₂ hΓ hT.2 hv.2 m W
    exact ⟨IsMValue.pair h₁ h₂,
      VRel.prod_def.mpr ⟨_, _, ⟨_, h₁⟩, ⟨_, h₂⟩, rfl, rfl, V₁, V₂⟩⟩
  | in1 T ih =>
    intro hΓ hT hv m W
    obtain ⟨h, V⟩ := ih hΓ hT.1 hv m W
    exact ⟨IsMValue.in1 h, VRel.sum_def.mpr (.inl ⟨_, ⟨_, h⟩, rfl, rfl, V⟩)⟩
  | in2 T ih =>
    intro hΓ hT hv m W
    obtain ⟨h, V⟩ := ih hΓ hT.2 hv m W
    exact ⟨IsMValue.in2 h, VRel.sum_def.mpr (.inr ⟨_, ⟨_, h⟩, rfl, rfl, V⟩)⟩
  | lam | never | wait | box | into =>
    intro _ hT _; exact absurd hT (by simp [AsyncRaTT.Typ.IsValueType])
  | recNat | app | pr1 | pr2 | case | letin | delay | adv | select | advA | fix | unbox | out =>
    intro _ _ hv; exact absurd hv (by simp [AsyncRaTT.Term.IsValue])
  | cl | union => trivial

/-- A closed value of a value type is related to its translation. -/
lemma VRel.of_valueType {Δ m W A a} : A.IsValueType → AsyncRaTT.HasType Δ .nil a A → a.IsValue →
    ∃ h : IsMValue (translate a), VRel Δ m A W a ⟨translate a, h⟩ :=
  fun hT T hv => VRel.of_valueType_aux T rfl hT hv m W

/-- At `Ⓔ X` for `X` not a value type, the value is a heap location
(channels carry values of value types). -/
lemma VRel.later_loc {Δ m X W a} {r : MVal} : Δ.ValueTypes → ¬ X.IsValueType →
    VRel Δ m (.later X) W a r → ∃ l, a = .loc l := by
  intro hΔ hX V
  rcases V.later_shape.1 with h | ⟨κ, rfl, hκ⟩
  · exact h
  · exact absurd (hΔ κ X hκ) hX

lemma VRel.later_sig_loc {Δ m A W a} {r : MVal} : Δ.ValueTypes → VRel Δ m (.later (.sig A)) W a r →
    ∃ l, a = .loc l :=
  fun hΔ V => V.later_loc hΔ (by simp [AsyncRaTT.Typ.IsValueType])
end ToRizzo
