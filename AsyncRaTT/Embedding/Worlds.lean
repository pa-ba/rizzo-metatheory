import AsyncRaTT.Deterministic
import AsyncRaTT.ToRizzo
import Rizzo.Updates
import Rizzo.Deterministic

/-!
Worlds and ticks for the logical relation between Async RaTT and Rizzo.
A world pairs an Async RaTT store with a Rizzo environment; both evolve by
allocation and by ticks, i.e. reactions to an input.
-/

namespace ToRizzo

/-- The translation of input events. -/
def trEvent (e : AsyncRaTT.Event) : Event := e.chan ↦ translate e.val

/-- The translation of a well-typed input is a well-typed input. -/
lemma _root_.AsyncRaTT.Event.WellTyped.tr {Δ} {e : AsyncRaTT.Event} :
    e.WellTyped Δ → ⊢[trChanCtx Δ] trEvent e ⦂Event :=
  fun ⟨A, hlook, _, _, Tv⟩ => ⟨trTyp A, by simp [trChanCtx_lookup, hlook, trEvent], translate_typing Tv⟩

------------
-- Worlds --
------------

structure World : Type where
  σ : AsyncRaTT.Store
  ε : Env

/-- Future worlds reached by allocation. For Rizzo, only the now heap is
required to grow: the earlier heap shrinks while signals are updated. -/
structure World.le (W W' : World) : Prop where
  store : W.σ.le W'.σ
  now : W.ε.now.le W'.ε.now
  chans : W.ε.chans.le W'.ε.chans

lemma World.le.refl (W : World) : W.le W := ⟨.refl _, AList.refl _, AList.refl _⟩

lemma World.le.trans {W W' W'' : World} : W.le W' → W'.le W'' → W.le W'' :=
  fun h h' => ⟨h.store.trans h'.store, h.now.trans h'.now, h.chans.trans h'.chans⟩

lemma World.le.of_eval {W : World} {σ' : AsyncRaTT.Store} {ε'} : W.σ.le σ' → W.ε.le ε' →
    W.le ⟨σ', ε'⟩ := fun hA hR => ⟨hA, hR.store.now, hR.chans⟩

-----------
-- Ticks --
-----------

/-- The store `σ'` is reached while reacting to `e` from a store `σ` of the
previous time step. -/
def ATick (σ : AsyncRaTT.Store) (e : AsyncRaTT.Event) (σ' : AsyncRaTT.Store) : Prop :=
  ∃ η : AsyncRaTT.Heap, σ.gc.le η ∧ (η.tick e.chan e.val).le σ'

/-- A tick of the world for the event `e`, such that the Rizzo environment
reached satisfies `P`. -/
structure Tick (Δ : AsyncRaTT.ChanCtx) (P : Env → Prop) (W : World) (e : AsyncRaTT.Event)
    (W' : World) : Prop where
  event : e.WellTyped Δ
  async : ATick W.σ e W'.σ
  rizzo : RTick W.ε (trEvent e) W'.ε
  valid : P W'.ε

/-- A sequence of ticks (in chronological order). -/
inductive Ticks (Δ : AsyncRaTT.ChanCtx) (P : Env → Prop) : World → List AsyncRaTT.Event → World → Prop
  | nil : Ticks Δ P W [] W
  | cons : Tick Δ P W e W₁ → Ticks Δ P W₁ es W₂ → Ticks Δ P W (e :: es) W₂

-------------------------
-- Properties of ticks --
-------------------------

lemma ATick.of_le : σ.le σ' → ATick σ' e σ'' → ATick σ e σ'' :=
  fun h ⟨η, h₁, h₂⟩ => ⟨η, h.gc.trans h₁, h₂⟩

lemma ATick.mono : ATick σ e σ' → σ'.le σ'' → ATick σ e σ'' :=
  fun ⟨η, h₁, h₂⟩ h => ⟨η, h₁, h₂.trans h⟩

lemma Tick.of_le : W.le W' → Tick Δ P W' e W'' → Tick Δ P W e W'' :=
  fun h T => ⟨T.event, T.async.of_le h.store, T.rizzo.of_le h.now h.chans, T.valid⟩

lemma Tick.mono_valid : (∀ ε, P ε → Q ε) → Tick Δ P W e W' → Tick Δ Q W e W' :=
  fun h T => ⟨T.event, T.async, T.rizzo, h _ T.valid⟩

lemma Ticks.mono_valid : (∀ ε, P ε → Q ε) → Ticks Δ P W es W' → Ticks Δ Q W es W' := by
  intro h T
  induction T with
  | nil => exact .nil
  | cons T _ ih => exact .cons (T.mono_valid h) ih

lemma Ticks.snoc : Ticks Δ P W es W₁ → Tick Δ P W₁ e W₂ → Ticks Δ P W (es ++ [e]) W₂ := by
  intro T T'
  induction T with
  | nil => exact .cons T' .nil
  | cons T _ ih => exact .cons T (ih T')


/-- A location whose clock does not contain the channel of the event
survives the tick, with the same stored term. -/
lemma ATick.lookup_gc {σ σ' : AsyncRaTT.Store} {l : AsyncRaTT.Loc} {tA e} :
    ATick σ e σ' → e.chan ∉ l.clock → σ.gc.lookup l = some tA → σ'.gc.lookup l = some tA := by
  intro ⟨η, hη, hσ⟩ hκ hl
  refine AList.le.lookup hσ.gc ?_
  rw [AsyncRaTT.Heap.tick_gc, AsyncRaTT.Heap.lookup_restrict hκ]
  exact AList.le.lookup hη hl

/-- What every tick irrelevant for the clock `Θ` preserves holds after a
sequence of such ticks. -/
lemma Ticks.induct_irrelevant {Δ P} {Θ : Finset Chan} {Q : World → Prop} {W Wk es} :
    Ticks Δ P W es Wk → (∀ {W e W'}, Tick Δ P W e W' → e.chan ∉ Θ → Q W → Q W') →
    (∀ e' ∈ es, e'.chan ∉ Θ) → Q W → Q Wk := by
  intro Ts step
  induction Ts with
  | nil => intro _ h; exact h
  | @cons _ e _ _ _ T Ts' ih =>
    intro hes h
    exact ih (fun e' he' => hes e' (by simp [he'])) (step T (hes e (by simp)) h)

lemma Ticks.lookup_gc {Δ P} {W Wk : World} {l : AsyncRaTT.Loc} {tA es} :
    Ticks Δ P W es Wk → (∀ e' ∈ es, e'.chan ∉ l.clock) →
    W.σ.gc.lookup l = some tA → Wk.σ.gc.lookup l = some tA :=
  fun Ts => Ts.induct_irrelevant fun T hκ hl => T.async.lookup_gc hκ hl

end ToRizzo
