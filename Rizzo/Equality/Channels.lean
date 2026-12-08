import Rizzo.Equality.Syntax
import Rizzo.Preservation
import Rizzo.Frame

/-!
The channels of two machines, related by a renaming (`Chans`), and what the
two receive in a tick. An unpaired channel is one machine's own; event values are
related when they are instances of one term at related channels (`Chans.ValRel`).
-/

------------
-- Events --
------------

/-- The channel of an event is a channel of its context. -/
lemma IsEvent.chan_mem {Δ} {e : Event} : ⊢[Δ] e ⦂Event → e.chan ∈ Δ := by
  intro h
  obtain ⟨A, hA, -⟩ := h
  exact AList.lookup_isSome.mp (Option.isSome_iff_exists.mpr ⟨A, hA⟩)

----------------------------------------
-- A machine that sits a tick out     --
----------------------------------------

/-- Whether a value ticks on what a machine receives in a tick (never on `none`). -/
def MVal.tickedOn (v : MVal) (η : Heap) : Option Event → Bool
  | some e => v.ticked η e.chan
  | none => false

@[simp] lemma MVal.tickedOn_some {v : MVal} {η} {e : Event} :
    v.tickedOn η (some e) = v.ticked η e.chan := rfl

@[simp] lemma MVal.tickedOn_none {v : MVal} {η} : v.tickedOn η none = false := rfl

lemma MVal.tickedOn_never {η} {o : Option Event} : MVal.never.tickedOn η o = false := by
  cases o <;> simp [MVal.tickedOn, MVal.ticked, MVal.never, Term.ticked]

lemma MVal.tickedOn_select {v w : MVal} {η} {o : Option Event} :
    (v.select w).tickedOn η o = (v.tickedOn η o || w.tickedOn η o) := by
  cases o <;> simp [MVal.tickedOn, MVal.ticked, MVal.select, Term.ticked]

lemma MVal.tickedOn_appE {c} {u : MVal} {η} {o : Option Event} :
    ((MVal.delay c).appE u).tickedOn η o = u.tickedOn η o := by
  cases o <;> simp [MVal.tickedOn, MVal.ticked, MVal.appE, MVal.delay, Term.ticked]

@[simp] lemma MVal.ticked_select {v w : MVal} {η κ} :
    (v.select w).ticked η κ = (v.val.ticked η κ || w.val.ticked η κ) := by
  simp [MVal.ticked, MVal.select, Term.ticked]

@[simp] lemma MVal.ticked_appE {c} {u : MVal} {η κ} :
    ((MVal.delay c).appE u).ticked η κ = u.val.ticked η κ := by
  simp [MVal.ticked, MVal.appE, MVal.delay, Term.ticked]

@[simp] lemma MVal.ticked_never {η κ} : MVal.never.ticked η κ = false := by
  simp [MVal.ticked, MVal.never, Term.ticked]

/-- A signal's flag as seen by a machine receiving `o` (never set on `none`). -/
def Sig.tickedOn (s : Sig) : Option Event → Bool
  | some _ => s.ticked
  | none => false

@[simp] lemma Sig.tickedOn_some {s : Sig} {e} : s.tickedOn (some e) = s.ticked := rfl
@[simp] lemma Sig.tickedOn_none {s : Sig} : s.tickedOn none = false := rfl

/-- A machine that sees a signal ticked received an event. -/
lemma Sig.tickedOn_some_of {s : Sig} {o : Option Event} : s.tickedOn o = true →
    ∃ e, o = some e := by
  intro h
  cases o with
  | none => simp [Sig.tickedOn] at h
  | some e => exact ⟨e, rfl⟩

/-- A machine on which a value ticks received an event. -/
lemma MVal.tickedOn_some_of {v : MVal} {η} {o : Option Event} : v.tickedOn η o = true →
    ∃ e, o = some e := by
  intro h
  cases o with
  | none => simp at h
  | some e => exact ⟨e, rfl⟩

lemma MVal.tail_tickedOn {η : Heap} {l} {s : Sig} (h : η.lookup l = some s) (o : Option Event) :
    (MVal.tail l).tickedOn η o = s.tickedOn o := by
  cases o <;> simp [MVal.tickedOn, Sig.tickedOn, MVal.ticked, MVal.tail, Term.ticked, h]

lemma MVal.tail_tickedOn_le {η η' : Heap} {l} (h : η.le η') (hl : l ∈ η) (o : Option Event) :
    (MVal.tail l).tickedOn η' o = (MVal.tail l).tickedOn η o := by
  obtain ⟨s, hs⟩ := AList.exists_lookup_of_mem hl
  have hs' : η'.lookup l = some s := AList.le.lookup h hs
  cases o <;> simp [MVal.tickedOn, MVal.ticked, MVal.tail, Term.ticked, hs, hs']

lemma MVal.watch_tickedOn {η : Heap} {l} {s : Sig} (h : η.lookup l = some s) (o : Option Event) :
    (MVal.watch l).tickedOn η o = (s.tickedOn o && s.head.isSome) := by
  cases o <;> simp [MVal.tickedOn, Sig.tickedOn, MVal.ticked, MVal.watch, Term.ticked, MVal.isSome, h]

namespace Equality

--------------------------------------
-- The channels of the two machines --
--------------------------------------

/-- The channels of two machines: their channel contexts and the renaming relating
the channels they share. -/
structure Chans : Type where
  Δ₁ : ChanCtx
  Δ₂ : ChanCtx
  ρ : ChanRen

/-- The renaming relates channels of the same type, one to one. -/
structure Chans.Wf (C : Chans) : Prop where
  typed : ∀ ⦃κ₁ κ₂ : Chan⦄, C.ρ κ₁ κ₂ → ∃ A, C.Δ₁.lookup κ₁ = some A ∧ C.Δ₂.lookup κ₂ = some A
  func : ∀ ⦃κ₁ κ₂ κ₂' : Chan⦄, C.ρ κ₁ κ₂ → C.ρ κ₁ κ₂' → κ₂ = κ₂'
  inj : ∀ ⦃κ₁ κ₁' κ₂ : Chan⦄, C.ρ κ₁ κ₂ → C.ρ κ₁' κ₂ → κ₁ = κ₁'

/-- Two machines sharing the channel context `Δ`, each channel paired with itself. -/
def Chans.id (Δ : ChanCtx) : Chans := ⟨Δ, Δ, ChanRen.id Δ⟩

lemma Chans.Wf.id (Δ : ChanCtx) : (Chans.id Δ).Wf where
  typed := by
    rintro κ₁ κ₂ ⟨rfl, h⟩
    obtain ⟨A, hA⟩ := AList.exists_lookup_of_mem h
    exact ⟨A, hA, hA⟩
  func := by rintro _ _ _ ⟨rfl, -⟩ ⟨rfl, -⟩; rfl
  inj := by rintro _ _ _ ⟨rfl, -⟩ ⟨rfl, -⟩; rfl

/-- Paired channels belong to their machines. -/
lemma Chans.Wf.mem {C : Chans} {κ₁ κ₂} : C.Wf → C.ρ κ₁ κ₂ → κ₁ ∈ C.Δ₁ ∧ κ₂ ∈ C.Δ₂ := by
  intro h hb
  obtain ⟨_, h₁, h₂⟩ := h.typed hb
  exact ⟨AList.mem_of_lookup_eq_some h₁, AList.mem_of_lookup_eq_some h₂⟩

/-- The channels seen from the right machine. -/
def Chans.swap (C : Chans) : Chans := ⟨C.Δ₂, C.Δ₁, C.ρ.swap⟩

@[simp] lemma Chans.swap_swap (C : Chans) : C.swap.swap = C := rfl

lemma Chans.Wf.swap {C : Chans} (h : C.Wf) : C.swap.Wf where
  typed := fun _ _ hb => by
    obtain ⟨A, h₁, h₂⟩ := h.typed hb
    exact ⟨A, h₂, h₁⟩
  func := fun _ _ _ hb hb' => h.inj hb hb'
  inj := fun _ _ _ hb hb' => h.func hb hb'

/-- Both contexts extend `Δ`, and the renaming is the identity on `Δ`. -/
structure Chans.Over (C : Chans) (Δ : ChanCtx) : Prop where
  le₁ : Δ.le C.Δ₁
  le₂ : Δ.le C.Δ₂
  bij : ∀ κ, κ ∈ Δ → C.ρ κ κ

lemma Chans.Over.id (Δ : ChanCtx) : (Chans.id Δ).Over Δ :=
  ⟨AList.refl _, AList.refl _, fun _ h => ⟨rfl, h⟩⟩

lemma Chans.Over.swap {C : Chans} {Δ} : C.Over Δ → C.swap.Over Δ :=
  fun h => ⟨h.le₂, h.le₁, h.bij⟩

lemma Chans.Over.id_le {C : Chans} {Δ} : C.Over Δ → (ChanRen.id Δ).Le C.ρ := by
  intro h
  rintro κ₁ κ₂ ⟨rfl, hκ⟩
  exact h.bij κ₁ hκ

lemma Chans.Wf.comp {Δ₁ Δ₂ Δ₃ : ChanCtx} {ρ ρ' : ChanRen} (h : Chans.Wf ⟨Δ₁, Δ₂, ρ⟩)
    (h' : Chans.Wf ⟨Δ₂, Δ₃, ρ'⟩) : Chans.Wf ⟨Δ₁, Δ₃, ρ.comp ρ'⟩ where
  typed := by
    rintro κ₁ κ₃ ⟨κ₂, a, b⟩
    obtain ⟨A, h₁, h₂⟩ := h.typed a
    obtain ⟨A', h₂', h₃⟩ := h'.typed b
    obtain rfl : A = A' := Option.some.inj (h₂.symm.trans h₂')
    exact ⟨A, h₁, h₃⟩
  func := by
    rintro κ₁ κ₃ κ₃' ⟨κ₂, a, b⟩ ⟨κ₂', a', b'⟩
    obtain rfl := h.func a a'
    exact h'.func b b'
  inj := by
    rintro κ₁ κ₁' κ₃ ⟨κ₂, a, b⟩ ⟨κ₂', a', b'⟩
    obtain rfl := h'.inj b b'
    exact h.inj a a'

lemma Chans.Over.comp {Δ Δ₁ Δ₂ Δ₃} {ρ ρ' : ChanRen} : Chans.Over ⟨Δ₁, Δ₂, ρ⟩ Δ →
    Chans.Over ⟨Δ₂, Δ₃, ρ'⟩ Δ → Chans.Over ⟨Δ₁, Δ₃, ρ.comp ρ'⟩ Δ :=
  fun h h' => ⟨h.le₁, h'.le₂, fun κ hκ => ⟨κ, h.bij κ hκ, h'.bij κ hκ⟩⟩

--------------------------
-- The events of a tick --
--------------------------

/-- What the two machines receive in a tick: an event each, or an event for one only. -/
inductive TickEv : Type where
  | both (e₁ e₂ : Event)
  | left (e : Event)
  | right (e : Event)

/-- What the left machine receives. -/
def TickEv.ev₁ : TickEv → Option Event
  | .both e _ => some e
  | .left e => some e
  | .right _ => none

/-- What the right machine receives. -/
def TickEv.ev₂ : TickEv → Option Event
  | .both _ e => some e
  | .left _ => none
  | .right e => some e

/-- The tick seen from the other machine. -/
def TickEv.swap : TickEv → TickEv
  | .both e₁ e₂ => .both e₂ e₁
  | .left e => .right e
  | .right e => .left e

-- equation lemmas only: unfolding `τ.swap.ev₁` to a `match` would hide it from `swap_ev₁`
attribute [simp] TickEv.ev₁.eq_1 TickEv.ev₁.eq_2 TickEv.ev₁.eq_3 TickEv.ev₂.eq_1
  TickEv.ev₂.eq_2 TickEv.ev₂.eq_3 TickEv.swap.eq_1 TickEv.swap.eq_2 TickEv.swap.eq_3

@[simp] lemma TickEv.swap_ev₁ (τ : TickEv) : τ.swap.ev₁ = τ.ev₂ := by cases τ <;> rfl
@[simp] lemma TickEv.swap_ev₂ (τ : TickEv) : τ.swap.ev₂ = τ.ev₁ := by cases τ <;> rfl
@[simp] lemma TickEv.swap_swap (τ : TickEv) : τ.swap.swap = τ := by cases τ <;> rfl

lemma TickEv.eq_both {τ : TickEv} {e₁ e₂} : τ.ev₁ = some e₁ → τ.ev₂ = some e₂ →
    τ = .both e₁ e₂ := by
  intro h₁ h₂
  cases τ <;> simp_all [TickEv.ev₁, TickEv.ev₂]

/-- Two closing substitutions for a context of channel types, by related channels of
the same type. -/
inductive Chans.Subs (C : Chans) : Ctx → List Term → List Term → Prop
  | nil : Chans.Subs C [] [] []
  | cons {B : Typ} {Γ : Ctx} {κ₁ κ₂ : Chan} {γ₁ γ₂ : List Term} : C.ρ κ₁ κ₂ →
      C.Δ₁.lookup κ₁ = some B → C.Δ₂.lookup κ₂ = some B → Chans.Subs C Γ γ₁ γ₂ →
      Chans.Subs C (Typ.chan B :: Γ) (Term.chan κ₁ :: γ₁) (Term.chan κ₂ :: γ₂)

lemma Chans.Subs.mono {C C' : Chans} {Γ} {γ₁ γ₂ : List Term} : Chans.Subs C Γ γ₁ γ₂ →
    C.Δ₁.le C'.Δ₁ → C.Δ₂.le C'.Δ₂ → C.ρ.Le C'.ρ → Chans.Subs C' Γ γ₁ γ₂ := by
  intro h h₁ h₂ hb
  induction h with
  | nil => exact .nil
  | cons b l₁ l₂ _ ih => exact .cons (hb b) (AList.le.lookup h₁ l₁) (AList.le.lookup h₂ l₂) ih

lemma Chans.Subs.swap {C : Chans} {Γ} {γ₁ γ₂ : List Term} : Chans.Subs C Γ γ₁ γ₂ →
    Chans.Subs C.swap Γ γ₂ γ₁ := by
  intro h
  induction h with
  | nil => exact .nil
  | cons b l₁ l₂ _ ih => exact .cons b l₂ l₁ ih

/-- **Two values equal up to the renaming of channels**: two instances of one term at
related channels (`Chans.Subs`), the term having a variable where the machines' names
for a channel differ. -/
def Chans.ValRel (C : Chans) (A : Typ) (v₁ v₂ : Term) : Prop :=
  ∃ Δv Γ t γ₁ γ₂, C.Over Δv ∧ Ctx.Closed Γ ∧ Chans.Subs C Γ γ₁ γ₂ ∧ (Γ ⊢[Δv] t ⦂ A) ∧
    v₁ = t.subs γ₁ 0 ∧ v₂ = t.subs γ₂ 0

lemma Chans.ValRel.mono {C C' : Chans} {A v₁ v₂} : C.ValRel A v₁ v₂ → C.Δ₁.le C'.Δ₁ →
    C.Δ₂.le C'.Δ₂ → C.ρ.Le C'.ρ → C'.ValRel A v₁ v₂ := by
  intro h h₁ h₂ hb
  obtain ⟨Δv, Γ, t, γ₁, γ₂, hO, hΓ, hγ, T, e₁, e₂⟩ := h
  exact ⟨Δv, Γ, t, γ₁, γ₂, ⟨hO.le₁.trans h₁, hO.le₂.trans h₂, fun κ hκ => hb (hO.bij κ hκ)⟩,
    hΓ, hγ.mono h₁ h₂ hb, T, e₁, e₂⟩

lemma Chans.ValRel.swap {C : Chans} {A v₁ v₂} : C.ValRel A v₁ v₂ → C.swap.ValRel A v₂ v₁ := by
  intro h
  obtain ⟨Δv, Γ, t, γ₁, γ₂, hO, hΓ, hγ, T, e₁, e₂⟩ := h
  exact ⟨Δv, Γ, t, γ₂, γ₁, hO.swap, hΓ, hγ.swap, T, e₂, e₁⟩

/-- Two events on related channels whose values are equal up to the renaming. -/
structure Chans.EventRel (C : Chans) (e₁ e₂ : Event) : Prop where
  wf₁ : ⊢[C.Δ₁] e₁ ⦂Event
  wf₂ : ⊢[C.Δ₂] e₂ ⦂Event
  bij : C.ρ e₁.chan e₂.chan
  val : ∃ A, C.Δ₁.lookup e₁.chan = some A ∧ C.Δ₂.lookup e₂.chan = some A ∧
    C.ValRel A e₁.val e₂.val

lemma Chans.EventRel.mono {C C' : Chans} {e₁ e₂} : Chans.EventRel C e₁ e₂ → C.Δ₁.le C'.Δ₁ →
    C.Δ₂.le C'.Δ₂ → C.ρ.Le C'.ρ → Chans.EventRel C' e₁ e₂ := by
  intro h h₁ h₂ hb
  obtain ⟨E₁, E₂, b, A, l₁, l₂, I⟩ := h
  exact ⟨E₁.le h₁, E₂.le h₂, hb b, A, AList.le.lookup h₁ l₁, AList.le.lookup h₂ l₂,
    I.mono h₁ h₂ hb⟩

/-- Two related events, or one event on an unpaired channel for one machine only. -/
def TickEv.Rel (C : Chans) : TickEv → Prop
  | .both e₁ e₂ => Chans.EventRel C e₁ e₂
  | .left e => (⊢[C.Δ₁] e ⦂Event) ∧ ∀ κ, ¬ C.ρ e.chan κ
  | .right e => (⊢[C.Δ₂] e ⦂Event) ∧ ∀ κ, ¬ C.ρ κ e.chan

lemma TickEv.Rel.wf₁ {C : Chans} {τ : TickEv} {e} : τ.Rel C → τ.ev₁ = some e → ⊢[C.Δ₁] e ⦂Event := by
  intro h he
  cases τ with
  | both e₁ e₂ => cases he; exact Chans.EventRel.wf₁ h
  | left e' => cases he; exact h.1
  | right e' => cases he

lemma TickEv.Rel.swap {C : Chans} {τ : TickEv} : τ.Rel C → τ.swap.Rel C.swap := by
  intro h
  cases τ with
  | both e₁ e₂ =>
      obtain ⟨E₁, E₂, b, A, l₁, l₂, I⟩ := h
      exact ⟨E₂, E₁, b, A, l₂, l₁, I.swap⟩
  | left e => exact h
  | right e => exact h

lemma TickEv.Rel.wf₂ {C : Chans} {τ : TickEv} {e} : τ.Rel C → τ.ev₂ = some e → ⊢[C.Δ₂] e ⦂Event :=
  fun h he => h.swap.wf₁ (by rw [TickEv.swap_ev₁]; exact he)

end Equality
