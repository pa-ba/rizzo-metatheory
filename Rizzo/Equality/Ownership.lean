import Rizzo.Equality.Worlds

/-!
What a stored tail owns in a tick. A signal a stored tail owns is updated before the
holder is processed, and what its update allocates has no partner until the stored
tail advances; so the relation looks at the world at the moments the owned signals are
processed, and at tick worlds that leave their allocations alone.
-/

open Typ

namespace Equality

-----------------------------------------
-- What a stored tail owns, in a tick  --
-----------------------------------------

/-- **`P` is past the signal `l`**: `l` has been processed, `P` extends the environment
`a l` in which `l`'s stored tail advanced, and `l` holds what the update gave it (its
flag set iff the tail ticked at its moment `m l`). -/
structure Past (ε : Env) (o : Option Event) (m a : Loc → Env) (l : Loc) (P : Env) : Prop where
  mem : l ∈ P.now
  now : (a l).now.le (P.now.below l)
  chans : (a l).chans.le P.chans
  flag : ∀ {s}, ε.now.lookup l = some s →
    (MVal.tail l).tickedOn P.now o = s.tail.tickedOn (m l).now o
  kept : ∀ {s}, ε.now.lookup l = some s → s.tail.tickedOn (m l).now o = false →
    ∃ b, P.now.lookup l = some { s with ticked := b }
  upd : ∀ {s e}, ε.now.lookup l = some s → o = some e → s.tail.ticked (m l).now e.chan = true →
    ∃ l' s', (s.tail, m l) [e]⇘ (MVal.loc l', a l) ∧ (a l).now.lookup l' = some s' ∧
      P.now.lookup l = some (s'.tickAt (a l).now l')

/-- An environment past a signal stays past it as the machine allocates. -/
lemma Past.extend {ε} {o : Option Event} {m a : Loc → Env} {l P P'} : Past ε o m a l P →
    Extend P P' → Past ε o m a l P' := by
  intro h X
  have hle : P.now.le P'.now := X.incr.store.now
  have hlk : P'.now.lookup l = P.now.lookup l := AList.lookup_eq_of_le_mem hle h.mem
  refine ⟨AList.le.mem hle h.mem, h.now.trans (Heap.below_mono hle), h.chans.trans X.incr.chans,
    fun hs => ?_, fun hs hf => ?_, fun hs he ht => ?_⟩
  · rw [MVal.tail_tickedOn_le hle h.mem]; exact h.flag hs
  · obtain ⟨b, hb⟩ := h.kept hs hf
    exact ⟨b, hlk.trans hb⟩
  · obtain ⟨l', s', A, L, hl⟩ := h.upd hs he ht
    exact ⟨l', s', A, L, hlk.trans hl⟩

/-- `Past` for every environment holding less of the heap before the tick. -/
lemma Past.of_le {ε ε₀ : Env} {o : Option Event} {m a : Loc → Env} {l P} : ε.now.le ε₀.now →
    Past ε₀ o m a l P → Past ε o m a l P :=
  fun hle h => ⟨h.mem, h.now, h.chans, fun hs => h.flag (AList.le.lookup hle hs),
    fun hs => h.kept (AList.le.lookup hle hs), fun hs => h.upd (AList.le.lookup hle hs)⟩

/-- **One machine's part in a tick, as seen by a stored tail owning `o`.** `M` is the
moment the owned signal is processed, `A` where its stored tail advanced, and `P` is
past the signal. Owning nothing, `P` extends `M`. -/
def OwnSide (ε : Env) (ev : Option Event) (o : Option Loc) (M A P : Env) : Prop :=
  match o with
  | none => A = M ∧ Extend M P
  | some r => Past ε ev (fun _ => M) (fun _ => A) r P ∧ M.now.le A.now ∧ M.chans.le A.chans

namespace OwnSide

variable {ε : Env} {ev : Option Event} {o : Option Loc} {M A P : Env}

lemma grow_now : OwnSide ε ev o M A P → M.now.le A.now := by
  intro h
  cases o with
  | none => rw [h.1]
  | some r => exact h.2.1

lemma grow_chans : OwnSide ε ev o M A P → M.chans.le A.chans := by
  intro h
  cases o with
  | none => rw [h.1]
  | some r => exact h.2.2

lemma now_le : OwnSide ε ev o M A P → A.now.le P.now := by
  intro h
  cases o with
  | none => rw [h.1]; exact h.2.incr.store.now
  | some r => exact h.1.now.trans Heap.below_le

lemma chans_le : OwnSide ε ev o M A P → A.chans.le P.chans := by
  intro h
  cases o with
  | none => rw [h.1]; exact h.2.incr.chans
  | some r => exact h.1.chans

lemma extend {P'} : OwnSide ε ev o M A P → Extend P P' → OwnSide ε ev o M A P' := by
  intro h X
  cases o with
  | none => exact ⟨h.1, h.2.trans X⟩
  | some r => exact ⟨h.1.extend X, h.2⟩

lemma of_le {ε₀ : Env} : ε.now.le ε₀.now → OwnSide ε₀ ev o M A P → OwnSide ε ev o M A P := by
  intro hle h
  cases o with
  | none => exact h
  | some r => exact ⟨h.1.of_le hle, h.2⟩

end OwnSide

/-- **What a tick shows a stored tail of the signals it owns.** `P` is a tick world of
`W`; `M` is the tick world at the moments the owned signals are processed; and `P`
leaves alone what the owned signals' updates allocated (in `A₁`, `A₂`): no renaming of
those channels and no island over those signals or the owned ones. -/
structure Seen (tick : World → TickEv → World → Prop) (W : World) (o₁ o₂ : Option Loc)
    (τ : TickEv) (P M : World) (A₁ A₂ : Env) : Prop where
  tick : ∀ X : World, X.le W → (∀ r ∈ o₁, X.ε₁.now.le (W.ε₁.now.below r)) →
    (∀ r ∈ o₂, X.ε₂.now.le (W.ε₂.now.below r)) →
    (∀ ι ∈ X.isl, ι.h₁ ∈ X.ε₁.now ∧ ι.h₂ ∈ X.ε₂.now) → tick X τ M
  bij : M.ρ.Le P.ρ
  isl : ∀ ι ∈ M.isl, ι ∈ P.isl
  own₁ : OwnSide W.ε₁ τ.ev₁ o₁ M.ε₁ A₁ P.ε₁
  own₂ : OwnSide W.ε₂ τ.ev₂ o₂ M.ε₂ A₂ P.ε₂
  chan₁ : ∀ ⦃κ₁ κ₂ : Chan⦄, P.ρ κ₁ κ₂ → κ₁ ∈ A₁.chans → κ₁ ∈ M.Δ₁
  chan₂ : ∀ ⦃κ₁ κ₂ : Chan⦄, P.ρ κ₁ κ₂ → κ₂ ∈ A₂.chans → κ₂ ∈ M.Δ₂
  isl₁ : ∀ ι ∈ P.isl, ∀ x ∈ ι.locs₁, x ∉ o₁ ∧ (x ∈ A₁.now → x ∈ M.ε₁.now)
  isl₂ : ∀ ι ∈ P.isl, ∀ x ∈ ι.locs₂, x ∉ o₂ ∧ (x ∈ A₂.now → x ∈ M.ε₂.now)

namespace Seen

variable {tick : World → TickEv → World → Prop} {W P M : World} {o₁ o₂ : Option Loc}
  {τ : TickEv} {A₁ A₂ : Env}

/-- The world at the moments of the owned signals is below the tick world. -/
lemma le : Seen tick W o₁ o₂ τ P M A₁ A₂ → M.le P :=
  fun S => ⟨S.own₁.grow_now.trans S.own₁.now_le, S.own₂.grow_now.trans S.own₂.now_le,
    S.own₁.grow_chans.trans S.own₁.chans_le, S.own₂.grow_chans.trans S.own₂.chans_le,
    S.bij, S.isl⟩

/-- A stored tail that owns nothing sees the tick world itself. -/
lemma none {R : Typ → World → MVal → MVal → Prop} {wf : World → Prop} : TickW R wf W τ P →
    Seen (TickW R wf) W none none τ P P P.ε₁ P.ε₂ :=
  fun T =>
    ⟨fun _ hX _ _ _ => T.of_le hX, ChanRen.Le.refl _, fun _ h => h, ⟨rfl, .done⟩, ⟨rfl, .done⟩,
      fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ _ _ => ⟨by simp, fun h => h⟩,
      fun _ _ _ _ => ⟨by simp, fun h => h⟩⟩

/-- `Seen` holds in every world that `W` is a future world of. -/
lemma of_le {W₀ : World} : W₀.le W → Seen tick W o₁ o₂ τ P M A₁ A₂ →
    Seen tick W₀ o₁ o₂ τ P M A₁ A₂ :=
  fun hle S => ⟨fun X hX b₁ b₂ hm => S.tick X (hX.trans hle)
      (fun r hr => (b₁ r hr).trans (Heap.below_mono hle.now₁))
      (fun r hr => (b₂ r hr).trans (Heap.below_mono hle.now₂)) hm,
    S.bij, S.isl, S.own₁.of_le hle.now₁, S.own₂.of_le hle.now₂, S.chan₁, S.chan₂, S.isl₁, S.isl₂⟩

/-- A tick world extended by adding only what is new on both sides is still `Seen`. -/
lemma ext {P' : World} : Seen tick W o₁ o₂ τ P M A₁ A₂ → P.le P' → World.Fresh P P' →
    Extend P.ε₁ P'.ε₁ → Extend P.ε₂ P'.ε₂ → Seen tick W o₁ o₂ τ P' M A₁ A₂ := by
  intro S hle hf X₁ X₂
  refine ⟨S.tick, S.bij.trans hle.bij, fun ι hι => hle.isl ι (S.isl ι hι), S.own₁.extend X₁,
    S.own₂.extend X₂, fun κ₁ κ₂ hb hA => ?_, fun κ₁ κ₂ hb hA => ?_, fun ι hι x hx => ?_,
    fun ι hι x hx => ?_⟩
  · rcases hf.chan hb with hb' | ⟨n, -⟩
    · exact S.chan₁ hb' hA
    · exact absurd (AList.le.mem S.own₁.chans_le hA) n
  · rcases hf.chan hb with hb' | ⟨-, n⟩
    · exact S.chan₂ hb' hA
    · exact absurd (AList.le.mem S.own₂.chans_le hA) n
  · rcases hf.isl ι hι with hι' | ⟨n, -⟩
    · exact S.isl₁ ι hι' x hx
    · refine ⟨fun ho => ?_, fun hA => absurd (AList.le.mem S.own₁.now_le hA) (n x hx)⟩
      cases o₁ with
      | none => simp at ho
      | some r =>
          obtain rfl : r = x := by simpa using ho
          exact n r hx S.own₁.1.mem
  · rcases hf.isl ι hι with hι' | ⟨-, n⟩
    · exact S.isl₂ ι hι' x hx
    · refine ⟨fun ho => ?_, fun hA => absurd (AList.le.mem S.own₂.now_le hA) (n x hx)⟩
      cases o₂ with
      | none => simp at ho
      | some r =>
          obtain rfl : r = x := by simpa using ho
          exact n r hx S.own₂.1.mem

end Seen

/-- The channels the update of an owned signal allocated: in `A`, not in `M`. -/
def OwnChan (M A : Env) (κ : Chan) : Prop := κ ∈ A.chans ∧ κ ∉ M.chans

/-- The owned signal, and the signals that its update allocated. -/
def OwnLoc (o : Option Loc) (M A : Env) (x : Loc) : Prop := x ∈ o ∨ (x ∈ A.now ∧ x ∉ M.now)

/-- An advance that allocated nothing gives no channel to own. -/
lemma not_ownChan_self {M κ} : ¬ OwnChan M M κ := fun h => h.2 h.1

/-- A stored tail that owned nothing, and allocated nothing, owns no signal. -/
lemma not_ownLoc_none_self {M x} : ¬ OwnLoc none M M x := by
  rintro (h | h)
  exacts [by simp at h, h.2 h.1]

/-- **What a stored tail owns after a tick in which it did not tick**: on each side the
signal it owned, or a signal that signal's update allocated (a stored tail running a
computation comes to follow the signal it built). -/
def Pass (M : World) (A₁ A₂ : Env) (o₁ o₂ o₁' o₂' : Option Loc) : Prop :=
  (∀ r ∈ o₁', OwnLoc o₁ M.ε₁ A₁ r) ∧ (∀ r ∈ o₂', OwnLoc o₂ M.ε₂ A₂ r)

/-- A stored tail may keep what it owns. -/
lemma Pass.refl {M A₁ A₂} {o₁ o₂ : Option Loc} : Pass M A₁ A₂ o₁ o₂ o₁ o₂ :=
  ⟨fun _ h => .inl h, fun _ h => .inl h⟩

/-- A stored tail that owns nothing comes to own nothing. -/
lemma Pass.eq_none {P : World} {o₁' o₂' : Option Loc} : Pass P P.ε₁ P.ε₂ none none o₁' o₂' →
    o₁' = none ∧ o₂' = none := by
  intro h
  refine ⟨Option.eq_none_iff_forall_not_mem.mpr fun r hr => ?_,
    Option.eq_none_iff_forall_not_mem.mpr fun r hr => ?_⟩
  · rcases h.1 r hr with h | ⟨h, n⟩
    · simp at h
    · exact n h
  · rcases h.2 r hr with h | ⟨h, n⟩
    · simp at h
    · exact n h

/-- As `World.Fresh`, but the advance may also pair channels and add islands over
signals that the owned signals' updates allocated. -/
structure World.FreshK (M : World) (A₁ A₂ : Env) (o₁ o₂ : Option Loc) (W W' : World) : Prop where
  chan : ∀ ⦃κ₁ κ₂ : Chan⦄, W'.ρ κ₁ κ₂ → W.ρ κ₁ κ₂ ∨
    ((κ₁ ∉ W.Δ₁ ∨ OwnChan M.ε₁ A₁ κ₁) ∧ (κ₂ ∉ W.Δ₂ ∨ OwnChan M.ε₂ A₂ κ₂))
  isl : ∀ ι ∈ W'.isl, ι ∈ W.isl ∨
    ((∀ x ∈ ι.locs₁, x ∉ W.ε₁.now ∨ OwnLoc o₁ M.ε₁ A₁ x) ∧
      (∀ x ∈ ι.locs₂, x ∉ W.ε₂.now ∨ OwnLoc o₂ M.ε₂ A₂ x))

lemma World.Fresh.toK {M A₁ A₂} {o₁ o₂ : Option Loc} {W W'} : World.Fresh W W' →
    World.FreshK M A₁ A₂ o₁ o₂ W W' := by
  intro h
  refine ⟨fun κ₁ κ₂ hb => ?_, fun ι hι => ?_⟩
  · rcases h.chan hb with hb' | ⟨n₁, n₂⟩
    · exact .inl hb'
    · exact .inr ⟨.inl n₁, .inl n₂⟩
  · rcases h.isl ι hι with hι' | ⟨n₁, n₂⟩
    · exact .inl hι'
    · exact .inr ⟨fun x hx => .inl (n₁ x hx), fun x hx => .inl (n₂ x hx)⟩

lemma World.FreshK.trans {M A₁ A₂} {o₁ o₂ : Option Loc} {W W' W''} : W.le W' →
    World.FreshK M A₁ A₂ o₁ o₂ W W' → World.FreshK M A₁ A₂ o₁ o₂ W' W'' →
    World.FreshK M A₁ A₂ o₁ o₂ W W'' := by
  intro hle h h'
  refine ⟨fun κ₁ κ₂ hb => ?_, fun ι hι => ?_⟩
  · rcases h'.chan hb with hb' | ⟨n₁, n₂⟩
    · exact h.chan hb'
    · exact .inr ⟨n₁.imp_left fun n m => n (AList.le.mem hle.chans₁ m),
        n₂.imp_left fun n m => n (AList.le.mem hle.chans₂ m)⟩
  · rcases h'.isl ι hι with hι' | ⟨n₁, n₂⟩
    · exact h.isl ι hι'
    · exact .inr ⟨fun x hx => (n₁ x hx).imp_left fun n m => n (AList.le.mem hle.now₁ m),
        fun x hx => (n₂ x hx).imp_left fun n m => n (AList.le.mem hle.now₂ m)⟩

/-- **A result of a stored tail's advance**: a well-formed future world adding only
what is new or what the owned signals' updates allocated. -/
structure World.ExtK (wf : World → Prop) (M : World) (A₁ A₂ : Env) (o₁ o₂ : Option Loc)
    (W W' : World) : Prop extends toLe : World.le W W' where
  fresh : World.FreshK M A₁ A₂ o₁ o₂ W W'
  wf : wf W'

namespace World.ExtK

variable {wf : World → Prop} {M : World} {A₁ A₂ : Env} {o₁ o₂ : Option Loc} {W W' W'' : World}

/-- A result that adds only what is new is one. -/
lemma _root_.Equality.World.ExtW.toK : World.ExtW wf W W' → World.ExtK wf M A₁ A₂ o₁ o₂ W W' :=
  fun h => ⟨h.toLe, h.fresh.toK, h.wf⟩

lemma trans : World.ExtK wf M A₁ A₂ o₁ o₂ W W' → World.ExtK wf M A₁ A₂ o₁ o₂ W' W'' →
    World.ExtK wf M A₁ A₂ o₁ o₂ W W'' :=
  fun h h' => ⟨h.toLe.trans h'.toLe, h.fresh.trans h.toLe h'.fresh, h'.wf⟩

/-- Followed by a result that adds only what is new. -/
lemma trans_extW : World.ExtK wf M A₁ A₂ o₁ o₂ W W' → World.ExtW wf W' W'' →
    World.ExtK wf M A₁ A₂ o₁ o₂ W W'' :=
  fun h h' => h.trans h'.toK

/-- Preceded by a result that adds only what is new. -/
lemma extW_trans : World.ExtW wf W W' → World.ExtK wf M A₁ A₂ o₁ o₂ W' W'' →
    World.ExtK wf M A₁ A₂ o₁ o₂ W W'' :=
  fun h h' => h.toK.trans h'

/-- The advance of a stored tail that owns nothing adds only what is new. -/
lemma toExtW {P : World} : World.ExtK wf P P.ε₁ P.ε₂ none none W W' → World.ExtW wf W W' := by
  intro h
  refine ⟨h.toLe, ⟨fun κ₁ κ₂ hb => ?_, fun ι hι => ?_⟩, h.wf⟩
  · rcases h.fresh.chan hb with hb' | ⟨n₁, n₂⟩
    exacts [.inl hb', .inr ⟨n₁.resolve_right not_ownChan_self, n₂.resolve_right not_ownChan_self⟩]
  · rcases h.fresh.isl ι hι with hι' | ⟨n₁, n₂⟩
    exacts [.inl hι', .inr ⟨fun x hx => (n₁ x hx).resolve_right not_ownLoc_none_self,
      fun x hx => (n₂ x hx).resolve_right not_ownLoc_none_self⟩]

end World.ExtK

/-- A tick world for two events, extended by allocation to a well-formed future world,
is a tick world. -/
lemma TickW.ext_both {R : Typ → World → MVal → MVal → Prop} {wf : World → Prop} {W W' W'' : World}
    {e₁ e₂} : TickW R wf W (.both e₁ e₂) W' → W'.le W'' → wf W'' → Extend W'.ε₁ W''.ε₁ →
    Extend W'.ε₂ W''.ε₂ → TickW R wf W (.both e₁ e₂) W'' :=
  fun T hle hw X₁ X₂ => ⟨Chans.EventRel.mono T.event hle.chans₁ hle.chans₂ hle.bij,
    T.tick₁.extend X₁, T.tick₂.extend X₂, T.bij.trans hle.bij, T.valid.mono hle,
    fun ι hι => (T.reest ι hι).mono hle, hw⟩

end Equality
