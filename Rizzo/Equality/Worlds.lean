import Rizzo.Equality.Channels
import Rizzo.Updates
import Rizzo.Deterministic

/-!
Worlds with islands, and their ticks, for the logical relation of full Rizzo. Signals
are related by their heads and an *island*: a pair of holders whose stored tails are
related in the island's base world. A tick world re-establishes every island once, so
channels allocated by both holders' updates are paired once for the whole tick.
-/

open Typ

namespace Equality

----------------------------------------
-- One machine's part in a tick       --
----------------------------------------

/-- A machine receiving no event in a tick: `ε'` is reached from `ε`'s heap by allocation
alone. -/
def Idle (ε ε' : Env) : Prop :=
  ∃ η D Δ, ε.now.le η ∧ ε.chans.le Δ ∧ Extend (η ✓[D] ∅ ⧸ Δ) ε'

lemma Idle.of_le {ε ε₀ ε' : Env} :
    ε.now.le ε₀.now → ε.chans.le ε₀.chans → Idle ε₀ ε' → Idle ε ε' :=
  fun h₁ h₂ ⟨η, D, Δ, h₃, h₄, X⟩ => ⟨η, D, Δ, h₁.trans h₃, h₂.trans h₄, X⟩

lemma Idle.extend {ε ε' ε''} : Idle ε ε' → Extend ε' ε'' → Idle ε ε'' :=
  fun ⟨η, D, Δ, h₁, h₂, X⟩ X' => ⟨η, D, Δ, h₁, h₂, X.trans X'⟩

lemma Idle.chans_le {ε ε' : Env} : Idle ε ε' → ε.chans.le ε'.chans :=
  fun ⟨_, _, _, _, h, X⟩ => h.trans X.incr.chans

/-- A machine that receives no event keeps every signal it holds. -/
lemma Idle.now_le {ε ε' : Env} : Idle ε ε' → ε.now.le ε'.now :=
  fun ⟨_, _, _, h₁, _, X⟩ => h₁.trans X.incr.store.now

/-- An idle machine's earlier heap is empty. -/
lemma Idle.earlier {ε ε' : Env} : Idle ε ε' → ε'.earlier = ∅ :=
  fun ⟨_, _, _, _, _, X⟩ => X.incr.store.earlier.symm

/-- An idle machine keeps every signal with its contents. -/
lemma Idle.lookup {ε ε' : Env} {l s} :
    Idle ε ε' → ε.now.lookup l = some s → ε'.now.lookup l = some s :=
  fun I h => AList.le.lookup I.now_le h

/-- One machine's part in a tick: it reacts to its event (`RTick`) or is `Idle`. -/
def MTick (ε : Env) : Option Event → Env → Prop
  | some e, ε' => RTick ε e ε'
  | none, ε' => Idle ε ε'

lemma MTick.of_le {ε ε₀ ε' : Env} {o : Option Event} :
    ε.now.le ε₀.now → ε.chans.le ε₀.chans → MTick ε₀ o ε' → MTick ε o ε' := by
  cases o with
  | some e => exact RTick.of_le
  | none => exact Idle.of_le

lemma MTick.extend {ε ε' ε''} {o : Option Event} : MTick ε o ε' → Extend ε' ε'' →
    MTick ε o ε'' := by
  cases o with
  | some e => exact RTick.extend
  | none => exact Idle.extend

lemma MTick.chans_le {ε ε' : Env} {o : Option Event} : MTick ε o ε' → ε.chans.le ε'.chans := by
  cases o with
  | some e => exact RTick.chans_le
  | none => exact Idle.chans_le

------------
-- Worlds --
------------

/-- An island over worlds `α`: two holders, their head type, the base world their stored
tails are related in, and on each side at most one owned signal (one only the holder's
stored tail refers to). -/
structure IslandOf (α : Type) : Type where
  /-- The left holder. -/
  h₁ : Loc
  /-- The right holder. -/
  h₂ : Loc
  /-- The type of the holders' heads. -/
  B : Typ
  /-- The world the holders' stored tails are related in. -/
  base : α
  /-- The left signal the island owns, if any. -/
  o₁ : Option Loc
  /-- The right signal the island owns, if any. -/
  o₂ : Option Loc

/-- The left signals an island accounts for: holder and owned signal. -/
def IslandOf.locs₁ {α : Type} (ι : IslandOf α) : List Loc := ι.h₁ :: ι.o₁.toList

/-- The right signals an island accounts for. -/
def IslandOf.locs₂ {α : Type} (ι : IslandOf α) : List Loc := ι.h₂ :: ι.o₂.toList

lemma IslandOf.mem_locs₁ {α : Type} {ι : IslandOf α} {x} : x ∈ ι.locs₁ ↔
    x = ι.h₁ ∨ ι.o₁ = some x := by
  simp [IslandOf.locs₁, Option.mem_toList]

lemma IslandOf.mem_locs₂ {α : Type} {ι : IslandOf α} {x} : x ∈ ι.locs₂ ↔
    x = ι.h₂ ∨ ι.o₂ = some x := by
  simp [IslandOf.locs₂, Option.mem_toList]

lemma IslandOf.h₁_mem {α : Type} (ι : IslandOf α) : ι.h₁ ∈ ι.locs₁ :=
  IslandOf.mem_locs₁.mpr (.inl rfl)

lemma IslandOf.h₂_mem {α : Type} (ι : IslandOf α) : ι.h₂ ∈ ι.locs₂ :=
  IslandOf.mem_locs₂.mpr (.inl rfl)

/-- Two stores, their channels and a list of islands (whose bases are worlds again). -/
structure World : Type where
  σ₁ : Store
  σ₂ : Store
  ch : Chans
  isl : List (IslandOf World)

abbrev Island : Type := IslandOf World

/-- The left machine's channel context. -/
abbrev World.Δ₁ (W : World) : ChanCtx := W.ch.Δ₁

/-- The right machine's channel context. -/
abbrev World.Δ₂ (W : World) : ChanCtx := W.ch.Δ₂

/-- The renaming between the two machines' channels. -/
abbrev World.ρ (W : World) : ChanRen := W.ch.ρ

/-- The left machine. -/
def World.ε₁ (W : World) : Env := W.σ₁ ⧸ W.Δ₁

/-- The right machine. -/
def World.ε₂ (W : World) : Env := W.σ₂ ⧸ W.Δ₂

@[simp] lemma World.ε₁_chans {W : World} : W.ε₁.chans = W.Δ₁ := rfl
@[simp] lemma World.ε₂_chans {W : World} : W.ε₂.chans = W.Δ₂ := rfl

/-- The world's channels extend `Δ` identically on both sides. -/
abbrev World.Over (W : World) (Δ : ChanCtx) : Prop := W.ch.Over Δ

/-- η for worlds (not definitional, worlds being recursive). -/
lemma World.eta (W : World) : (⟨W.σ₁, W.σ₂, W.ch, W.isl⟩ : World) = W := by cases W; rfl

/-- The base of an island of a world is a smaller world. -/
lemma Island.sizeOf_base_lt {W : World} {ι : Island} : ι ∈ W.isl → sizeOf ι.base < sizeOf W := by
  intro h
  cases W with | mk σ₁ σ₂ ch isl =>
  have := List.sizeOf_lt_of_mem h
  cases ι with | mk h₁ h₂ B base o₁ o₂ =>
  simp at this ⊢
  omega

/-- Induction on worlds through the bases of their islands. -/
theorem World.induction {P : World → Prop} (h : ∀ W, (∀ ι ∈ W.isl, P ι.base) → P W) :
    ∀ W, P W := by
  intro W
  induction hn : sizeOf W using Nat.strong_induction_on generalizing W with
  | _ n ih =>
    subst hn
    exact h W fun ι hι => ih _ (Island.sizeOf_base_lt hι) _ rfl

/-- Future worlds: now heaps, channels and renaming grow, islands are kept. -/
structure World.le (W W' : World) : Prop where
  now₁ : W.ε₁.now.le W'.ε₁.now
  now₂ : W.ε₂.now.le W'.ε₂.now
  chans₁ : W.Δ₁.le W'.Δ₁
  chans₂ : W.Δ₂.le W'.Δ₂
  bij : W.ρ.Le W'.ρ
  isl : ∀ ι ∈ W.isl, ι ∈ W'.isl

@[refl, simp] lemma World.le.refl (W : World) : W.le W :=
  ⟨AList.refl _, AList.refl _, AList.refl _, AList.refl _, ChanRen.Le.refl _, fun _ h => h⟩

lemma World.le.trans {W W' W'' : World} : W.le W' → W'.le W'' → W.le W'' :=
  fun h h' => ⟨h.now₁.trans h'.now₁, h.now₂.trans h'.now₂, h.chans₁.trans h'.chans₁,
    h.chans₂.trans h'.chans₂, h.bij.trans h'.bij, fun ι hι => h'.isl ι (h.isl ι hι)⟩

lemma World.Over.mono {W W' : World} {Δ} : W.Over Δ → W.le W' → W'.Over Δ :=
  fun h hle => ⟨h.le₁.trans hle.chans₁, h.le₂.trans hle.chans₂, fun κ hκ => hle.bij (h.bij κ hκ)⟩

/-- What `W'` adds to `W` (channel pairs, islands) is new on both sides; keeps apart what
independent relations add. -/
structure World.Fresh (W W' : World) : Prop where
  chan : ∀ ⦃κ₁ κ₂ : Chan⦄, W'.ρ κ₁ κ₂ → W.ρ κ₁ κ₂ ∨ (κ₁ ∉ W.Δ₁ ∧ κ₂ ∉ W.Δ₂)
  isl : ∀ ι ∈ W'.isl, ι ∈ W.isl ∨
    ((∀ x ∈ ι.locs₁, x ∉ W.ε₁.now) ∧ (∀ x ∈ ι.locs₂, x ∉ W.ε₂.now))

lemma World.Fresh.refl (W : World) : World.Fresh W W :=
  ⟨fun _ _ h => .inl h, fun _ h => .inl h⟩

lemma World.Fresh.trans {W W' W'' : World} : W.le W' → World.Fresh W W' → World.Fresh W' W'' →
    World.Fresh W W'' := by
  intro hle h h'
  refine ⟨fun κ₁ κ₂ hb => ?_, fun ι hι => ?_⟩
  · rcases h'.chan hb with hb' | ⟨n₁, n₂⟩
    · exact h.chan hb'
    · exact .inr ⟨fun m => n₁ (AList.le.mem hle.chans₁ m), fun m => n₂ (AList.le.mem hle.chans₂ m)⟩
  · rcases h'.isl ι hι with hι' | ⟨n₁, n₂⟩
    · exact h.isl ι hι'
    · exact .inr ⟨fun x hx m => n₁ x hx (AList.le.mem hle.now₁ m),
        fun x hx m => n₂ x hx (AList.le.mem hle.now₂ m)⟩

/-- A world a relation's result may be in: a fresh, `wf` future world of `W`. -/
structure World.ExtW (wf : World → Prop) (W W' : World) : Prop extends toLe : World.le W W' where
  fresh : World.Fresh W W'
  wf : wf W'

lemma World.ExtW.refl {wf : World → Prop} {W} : wf W → World.ExtW wf W W :=
  fun hW => ⟨World.le.refl W, World.Fresh.refl W, hW⟩

lemma World.ExtW.trans {wf : World → Prop} {W W' W''} : World.ExtW wf W W' → World.ExtW wf W' W'' →
    World.ExtW wf W W'' :=
  fun h h' => ⟨h.toLe.trans h'.toLe, World.Fresh.trans h.toLe h.fresh h'.fresh, h'.wf⟩

/-- Related events stay related in fresh future worlds. -/
lemma TickEv.Rel.mono_fresh {W W' : World} {τ : TickEv} : τ.Rel W.ch → W.le W' → World.Fresh W W' →
    τ.Rel W'.ch := by
  intro h hle hf
  cases τ with
  | both e₁ e₂ => exact Chans.EventRel.mono h hle.chans₁ hle.chans₂ hle.bij
  | left e =>
      refine ⟨h.1.le hle.chans₁, fun κ hb => ?_⟩
      rcases hf.chan hb with hb' | ⟨n, -⟩
      · exact h.2 κ hb'
      · exact n h.1.chan_mem
  | right e =>
      refine ⟨h.1.le hle.chans₂, fun κ hb => ?_⟩
      rcases hf.chan hb with hb' | ⟨-, n⟩
      · exact h.2 κ hb'
      · exact n h.1.chan_mem

--------------------------------
-- Signals linked by islands  --
--------------------------------

/-- Two stored tails are *linked* at `B`: they reach signals that the holders of one
island reach too, or both reach signals never updated (`Heap.Static`). -/
def World.Linked (W : World) (B : Typ) (t₁ t₂ : MVal) : Prop :=
  (∃ ι ∈ W.isl, ι.B = B ∧ ∃ c₁ c₂, c₁ ∈ W.ε₁.now ∧ c₂ ∈ W.ε₂.now ∧
      W.ε₁.now.Reaches t₁ (MVal.tail c₁) ∧ W.ε₁.now.Reaches (MVal.tail ι.h₁) (MVal.tail c₁) ∧
      W.ε₂.now.Reaches t₂ (MVal.tail c₂) ∧ W.ε₂.now.Reaches (MVal.tail ι.h₂) (MVal.tail c₂)) ∨
  (W.ε₁.now.Static t₁ ∧ W.ε₂.now.Static t₂)

lemma World.Linked.mono {W W' : World} {B} {t₁ t₂ : MVal} : W.le W' →
    W.Linked B t₁ t₂ → W'.Linked B t₁ t₂ := by
  intro h
  rintro (⟨ι, hι, hB, c₁, c₂, m₁, m₂, r₁, r₁', r₂, r₂'⟩ | ⟨s₁, s₂⟩)
  · exact .inl ⟨ι, h.isl ι hι, hB, c₁, c₂, AList.le.mem h.now₁ m₁, AList.le.mem h.now₂ m₂,
      r₁.mono h.now₁, r₁'.mono h.now₁, r₂.mono h.now₂, r₂'.mono h.now₂⟩
  · exact .inr ⟨s₁.mono h.now₁, s₂.mono h.now₂⟩

/-- The signals of an island's holders are linked by it. -/
lemma World.Linked.of_island {W : World} {ι : Island} : ι ∈ W.isl → ι.h₁ ∈ W.ε₁.now →
    ι.h₂ ∈ W.ε₂.now → W.Linked ι.B (MVal.tail ι.h₁) (MVal.tail ι.h₂) :=
  fun hι m₁ m₂ => .inl ⟨ι, hι, rfl, ι.h₁, ι.h₂, m₁, m₂, .refl _, .refl _, .refl _, .refl _⟩

/-- A signal whose stored tail is `tail b` is linked as `b` is (left side). -/
lemma World.Linked.stepL {W : World} {B a b} {s : Sig} {t₂ : MVal} : W.ε₁.now.lookup a = some s →
    s.tail = MVal.tail b → W.Linked B (MVal.tail b) t₂ → W.Linked B (MVal.tail a) t₂ := by
  intro ha hs h
  rcases h with ⟨ι, hι, hB, c₁, c₂, m₁, m₂, r₁, r₁', r₂, r₂'⟩ | ⟨⟨c, sc, r, hc, hn⟩, s₂⟩
  · exact .inl ⟨ι, hι, hB, c₁, c₂, m₁, m₂, .step ha hs r₁, r₁', r₂, r₂'⟩
  · exact .inr ⟨⟨c, sc, .step ha hs r, hc, hn⟩, s₂⟩

/-- Linking is preserved by replacing the left tail with the end of its reference chain. -/
lemma World.Linked.tailOfL {W : World} {B l₁} {t₂ : MVal} {Δ₁'} : ⊢[Δ₁'] W.ε₁.now ⦂now →
    l₁ ∈ W.ε₁.now → W.Linked B (MVal.tail l₁) t₂ → W.Linked B (W.ε₁.now.tailOf l₁) t₂ := by
  intro T₁ m₁ h
  rcases h with ⟨ι, hι, hB, c₁, c₂, mc₁, mc₂, r₁, r₁', r₂, r₂'⟩ | ⟨⟨c₁, s₁, r₁, hc₁, hn₁⟩, st₂⟩
  · obtain ⟨e₁, se₁, he₁, hl₁, -, q₁⟩ := Heap.Reaches.of_tailOf T₁ m₁ r₁
    exact .inl ⟨ι, hι, hB, e₁, c₂, AList.lookup_isSome.mp (by simp [hl₁]), mc₂,
      by rw [he₁]; exact .refl _, r₁'.trans q₁, r₂, r₂'⟩
  · obtain ⟨e₁, se₁, he₁, hl₁, -, q₁⟩ := Heap.Reaches.of_tailOf T₁ m₁ r₁
    have n₁ : ∀ b, s₁.tail ≠ MVal.tail b := fun b h => by
      rw [hn₁] at h; simp [MVal.never, MVal.tail] at h
    have q₁' := Heap.Reaches.end_eq hc₁ n₁ q₁
    exact .inr ⟨⟨c₁, s₁, by rw [he₁, q₁']; exact .refl _, hc₁, hn₁⟩, st₂⟩

-----------
-- Ticks --
-----------

/-- Every signal of `W` is still present in `W'`, on both sides. -/
def World.Processed (W W' : World) : Prop :=
  (∀ l ∈ W.ε₁.now, l ∈ W'.ε₁.now) ∧ (∀ l ∈ W.ε₂.now, l ∈ W'.ε₂.now)

lemma World.Processed.mono {W W' W'' : World} : W'.le W'' → World.Processed W W' →
    World.Processed W W'' :=
  fun h P => ⟨fun l hl => AList.le.mem h.now₁ (P.1 l hl), fun l hl => AList.le.mem h.now₂ (P.2 l hl)⟩

lemma World.Processed.of_le {W W₀ W' : World} :
    W.le W₀ → World.Processed W₀ W' → World.Processed W W' :=
  fun h P => ⟨fun l hl => P.1 l (AList.le.mem h.now₁ hl), fun l hl => P.2 l (AList.le.mem h.now₂ hl)⟩

/-- An island re-established in tick world `W'`: both holders were updated or neither; if
not, `W'` keeps an island with the same holders; if so, a world `Y` below the holders
relates their new heads by `R` and links their new tails. -/
def Reest (R : Typ → World → MVal → MVal → Prop) (τ : TickEv) (W' : World) (ι : Island) : Prop :=
  ι.h₁ ∈ W'.ε₁.now ∧ ι.h₂ ∈ W'.ε₂.now ∧
  (MVal.tail ι.h₁).tickedOn W'.ε₁.now τ.ev₁ = (MVal.tail ι.h₂).tickedOn W'.ε₂.now τ.ev₂ ∧
  ((MVal.tail ι.h₁).tickedOn W'.ε₁.now τ.ev₁ = false →
    ∃ ι' ∈ W'.isl, ι'.h₁ = ι.h₁ ∧ ι'.h₂ = ι.h₂ ∧ ι'.B = ι.B) ∧
  ((MVal.tail ι.h₁).tickedOn W'.ε₁.now τ.ev₁ = true →
    ∃ Y s₁ s₂, Y.le W' ∧ Y.ε₁.now.le (W'.ε₁.now.below ι.h₁) ∧ Y.ε₂.now.le (W'.ε₂.now.below ι.h₂) ∧
      W'.ε₁.now.lookup ι.h₁ = some s₁ ∧ W'.ε₂.now.lookup ι.h₂ = some s₂ ∧
      s₁.type = ι.B ∧ s₂.type = ι.B ∧
      R ι.B Y s₁.head s₂.head ∧ Y.Linked ι.B s₁.tail s₂.tail)

lemma Reest.mono {R : Typ → World → MVal → MVal → Prop} {τ} {W' W'' : World} {ι} : W'.le W'' →
    Reest R τ W' ι → Reest R τ W'' ι := by
  intro h
  intro ⟨m₁, m₂, ag, nt, tk⟩
  have e₁ := MVal.tail_tickedOn_le h.now₁ m₁ τ.ev₁
  have e₂ := MVal.tail_tickedOn_le h.now₂ m₂ τ.ev₂
  refine ⟨AList.le.mem h.now₁ m₁, AList.le.mem h.now₂ m₂, by rw [e₁, e₂]; exact ag,
    fun hf => ?_, fun ht => ?_⟩
  · obtain ⟨ι', hι', h₁, h₂, hB⟩ := nt (e₁ ▸ hf)
    exact ⟨ι', h.isl ι' hι', h₁, h₂, hB⟩
  · obtain ⟨Y, s₁, s₂, hY, b₁, b₂, l₁, l₂, t₁, t₂, hR, hL⟩ := tk (e₁ ▸ ht)
    exact ⟨Y, s₁, s₂, hY.trans h, b₁.trans (Heap.below_mono h.now₁),
      b₂.trans (Heap.below_mono h.now₂), AList.le.lookup h.now₁ l₁, AList.le.lookup h.now₂ l₂,
      t₁, t₂, hR, hL⟩

lemma Reest.mono_rel {R R' : Typ → World → MVal → MVal → Prop} {τ W'} {ι : Island} :
    (∀ Y (v₁ v₂ : MVal), R ι.B Y v₁ v₂ → R' ι.B Y v₁ v₂) → Reest R τ W' ι → Reest R' τ W' ι := by
  intro hR
  intro ⟨m₁, m₂, ag, nt, tk⟩
  refine ⟨m₁, m₂, ag, nt, fun ht => ?_⟩
  obtain ⟨Y, s₁, s₂, hY, b₁, b₂, l₁, l₂, t₁, t₂, hV, hL⟩ := tk ht
  exact ⟨Y, s₁, s₂, hY, b₁, b₂, l₁, l₂, t₁, t₂, hR _ _ _ hV, hL⟩

/-- **A tick world**: each machine ticks independently (`MTick`) on related events, every
island of `W` is re-established (`Reest`), and the result is `wf`. -/
structure TickW (R : Typ → World → MVal → MVal → Prop) (wf : World → Prop)
    (W : World) (τ : TickEv) (W' : World) : Prop where
  event : τ.Rel W'.ch
  tick₁ : MTick W.ε₁ τ.ev₁ W'.ε₁
  tick₂ : MTick W.ε₂ τ.ev₂ W'.ε₂
  bij : W.ρ.Le W'.ρ
  valid : World.Processed W W'
  reest : ∀ ι ∈ W.isl, Reest R τ W' ι
  wf : wf W'

namespace TickW

variable {R : Typ → World → MVal → MVal → Prop} {wf : World → Prop} {W W' : World} {τ : TickEv}

lemma chans₁ : TickW R wf W τ W' → W.Δ₁.le W'.Δ₁ := fun T => T.tick₁.chans_le

lemma chans₂ : TickW R wf W τ W' → W.Δ₂.le W'.Δ₂ := fun T => T.tick₂.chans_le

lemma over {Δ} : TickW R wf W τ W' → W.Over Δ → W'.Over Δ :=
  fun T h => ⟨h.le₁.trans T.chans₁, h.le₂.trans T.chans₂, fun κ hκ => T.bij (h.bij κ hκ)⟩

/-- A tick of a future world is a tick of the world it came from. -/
lemma of_le {W₀} : W.le W₀ → TickW R wf W₀ τ W' → TickW R wf W τ W' :=
  fun h T => ⟨T.event, MTick.of_le (ε₀ := W₀.ε₁) h.now₁ h.chans₁ T.tick₁,
    MTick.of_le (ε₀ := W₀.ε₂) h.now₂ h.chans₂ T.tick₂, h.bij.trans T.bij,
    World.Processed.of_le h T.valid, fun ι hι => T.reest ι (h.isl ι hι), T.wf⟩

lemma mono {R' : Typ → World → MVal → MVal → Prop} {wf' : World → Prop} :
    (∀ B Y (v₁ v₂ : MVal), R B Y v₁ v₂ → R' B Y v₁ v₂) → (∀ W, wf W → wf' W) → TickW R wf W τ W' →
    TickW R' wf' W τ W' :=
  fun hR hw T => ⟨T.event, T.tick₁, T.tick₂, T.bij, T.valid,
    fun ι hι => (T.reest ι hι).mono_rel (hR ι.B), hw _ T.wf⟩

lemma wf₁ {e} : TickW R wf W τ W' → τ.ev₁ = some e → ⊢[W'.Δ₁] e ⦂Event :=
  fun T he => T.event.wf₁ he

lemma wf₂ {e} : TickW R wf W τ W' → τ.ev₂ = some e → ⊢[W'.Δ₂] e ⦂Event :=
  fun T he => T.event.wf₂ he

/-- A tick world extended to a fresh future world (by allocation) is a tick world. -/
lemma ext {W'' : World} : TickW R wf W τ W' → World.ExtW wf W' W'' → Extend W'.ε₁ W''.ε₁ →
    Extend W'.ε₂ W''.ε₂ → TickW R wf W τ W'' :=
  fun T X X₁ X₂ =>
    ⟨T.event.mono_fresh X.toLe X.fresh, T.tick₁.extend X₁, T.tick₂.extend X₂, T.bij.trans X.bij,
      T.valid.mono X.toLe, fun ι hι => (T.reest ι hι).mono X.toLe, X.wf⟩

end TickW

--------------------------
-- Well-formed worlds   --
--------------------------

/-- A relation between stored tails at a type and world, with the owned signal on each side. -/
abbrev OnceTy : Type := Typ → World → Option Loc → Option Loc → MVal → MVal → Prop

/-- **An island is justified** in `W`: its base is below `W` and below its holders, owns
signals of the base, and `once` relates the holders' stored tails at the base. -/
structure IslandOf.Justified (once : OnceTy) (W : World) (ι : Island) : Prop where
  le : ι.base.le W
  below₁ : ι.base.ε₁.now.le (W.ε₁.now.below ι.h₁)
  below₂ : ι.base.ε₂.now.le (W.ε₂.now.below ι.h₂)
  own₁ : ∀ r ∈ ι.o₁, r ∈ ι.base.ε₁.now
  own₂ : ∀ r ∈ ι.o₂, r ∈ ι.base.ε₂.now
  tails : ∃ s₁ s₂, W.ε₁.now.lookup ι.h₁ = some s₁ ∧ W.ε₂.now.lookup ι.h₂ = some s₂ ∧
    s₁.type = ι.B ∧ s₂.type = ι.B ∧ once (.sig ι.B) ι.base ι.o₁ ι.o₂ s₁.tail s₂.tail

lemma IslandOf.Justified.mem₁ {once} {W : World} {ι : Island} : ι.Justified once W →
    ι.h₁ ∈ W.ε₁.now := by
  intro h
  obtain ⟨s₁, _, h₁, -⟩ := h.tails
  exact AList.lookup_isSome.mp (by simp [h₁])

lemma IslandOf.Justified.mem₂ {once} {W : World} {ι : Island} : ι.Justified once W →
    ι.h₂ ∈ W.ε₂.now := by
  intro h
  obtain ⟨_, s₂, -, h₂, -⟩ := h.tails
  exact AList.lookup_isSome.mp (by simp [h₂])

lemma IslandOf.Justified.mem_locs₁ {once} {W : World} {ι : Island} : ι.Justified once W →
    ∀ x ∈ ι.locs₁, x ∈ W.ε₁.now := by
  intro h
  intro x hx
  rcases IslandOf.mem_locs₁.mp hx with rfl | ho
  · exact h.mem₁
  · exact AList.le.mem h.le.now₁ (h.own₁ x ho)

lemma IslandOf.Justified.mem_locs₂ {once} {W : World} {ι : Island} : ι.Justified once W →
    ∀ x ∈ ι.locs₂, x ∈ W.ε₂.now := by
  intro h
  intro x hx
  rcases IslandOf.mem_locs₂.mp hx with rfl | ho
  · exact h.mem₂
  · exact AList.le.mem h.le.now₂ (h.own₂ x ho)

lemma IslandOf.Justified.mono {once} {W W' : World} {ι : Island} : W.le W' → ι.Justified once W →
    ι.Justified once W' := by
  intro hle h
  obtain ⟨s₁, s₂, l₁, l₂, t₁, t₂, ho⟩ := h.tails
  exact ⟨h.le.trans hle, h.below₁.trans (Heap.below_mono hle.now₁),
    h.below₂.trans (Heap.below_mono hle.now₂), h.own₁, h.own₂,
    s₁, s₂, AList.le.lookup hle.now₁ l₁, AList.le.lookup hle.now₂ l₂, t₁, t₂, ho⟩

lemma IslandOf.Justified.mono_once {once once' W} {ι : Island} :
    (∀ A X o₁ o₂ (v₁ v₂ : MVal), once A X o₁ o₂ v₁ v₂ → once' A X o₁ o₂ v₁ v₂) →
    ι.Justified once W → ι.Justified once' W := by
  intro ho h
  obtain ⟨s₁, s₂, l₁, l₂, t₁, t₂, hs⟩ := h.tails
  exact ⟨h.le, h.below₁, h.below₂, h.own₁, h.own₂, s₁, s₂, l₁, l₂, t₁, t₂, ho _ _ _ _ _ _ hs⟩

/-- **Well-formed worlds**: well-typed machines and channels, no signal accounted for by
two islands, and every island justified with a well-formed base. -/
inductive World.WfAt (once : OnceTy) : World → Prop
  | mk {W : World} : (⊢ W.ε₁ ⦂Env) → (⊢ W.ε₂ ⦂Env) → W.ch.Wf →
      (∀ ι ∈ W.isl, ∀ κ ∈ W.isl, ∀ x ∈ ι.locs₁, x ∈ κ.locs₁ → ι = κ) →
      (∀ ι ∈ W.isl, ∀ κ ∈ W.isl, ∀ x ∈ ι.locs₂, x ∈ κ.locs₂ → ι = κ) →
      (∀ ι ∈ W.isl, ι.Justified once W) →
      (∀ ι ∈ W.isl, World.WfAt once ι.base) → World.WfAt once W

namespace World.WfAt

variable {once : OnceTy} {W : World}

lemma env₁ : World.WfAt once W → ⊢ W.ε₁ ⦂Env := fun ⟨h, _, _, _, _, _, _⟩ => h
lemma env₂ : World.WfAt once W → ⊢ W.ε₂ ⦂Env := fun ⟨_, h, _, _, _, _, _⟩ => h
lemma ch : World.WfAt once W → W.ch.Wf := fun ⟨_, _, h, _, _, _, _⟩ => h
lemma locs₁ : World.WfAt once W →
    ∀ ι ∈ W.isl, ∀ κ ∈ W.isl, ∀ x ∈ ι.locs₁, x ∈ κ.locs₁ → ι = κ :=
  fun ⟨_, _, _, h, _, _, _⟩ => h
lemma locs₂ : World.WfAt once W →
    ∀ ι ∈ W.isl, ∀ κ ∈ W.isl, ∀ x ∈ ι.locs₂, x ∈ κ.locs₂ → ι = κ :=
  fun ⟨_, _, _, _, h, _, _⟩ => h
lemma just : World.WfAt once W → ∀ ι ∈ W.isl, ι.Justified once W :=
  fun ⟨_, _, _, _, _, h, _⟩ => h
lemma base : World.WfAt once W → ∀ ι ∈ W.isl, World.WfAt once ι.base :=
  fun ⟨_, _, _, _, _, _, h⟩ => h

lemma mem : World.WfAt once W → ∀ ι ∈ W.isl, ι.h₁ ∈ W.ε₁.now ∧ ι.h₂ ∈ W.ε₂.now :=
  fun h => fun ι hι => ⟨(h.just ι hι).mem₁, (h.just ι hι).mem₂⟩

lemma mem_locs₁ : World.WfAt once W → ∀ ι ∈ W.isl, ∀ x ∈ ι.locs₁, x ∈ W.ε₁.now :=
  fun h => fun ι hι => (h.just ι hι).mem_locs₁

lemma mem_locs₂ : World.WfAt once W → ∀ ι ∈ W.isl, ∀ x ∈ ι.locs₂, x ∈ W.ε₂.now :=
  fun h => fun ι hι => (h.just ι hι).mem_locs₂

lemma mono_once {once'} :
    (∀ A X o₁ o₂ (v₁ v₂ : MVal), once A X o₁ o₂ v₁ v₂ → once' A X o₁ o₂ v₁ v₂) →
    World.WfAt once W → World.WfAt once' W := by
  intro ho
  intro h
  induction h with
  | mk T₁ T₂ hc i₁ i₂ hj _ ih => exact ⟨T₁, T₂, hc, i₁, i₂, fun ι hι => (hj ι hι).mono_once ho, ih⟩

/-- Well-formedness survives allocation that adds no island. -/
lemma of_le {W' : World} : World.WfAt once W → W.le W' → ⊢ W'.ε₁ ⦂Env → ⊢ W'.ε₂ ⦂Env → W'.ch.Wf →
    (∀ ι ∈ W'.isl, ι ∈ W.isl) → World.WfAt once W' :=
  fun hW hle T₁ T₂ hc hi => ⟨T₁, T₂, hc, fun ι hι κ hκ => hW.locs₁ ι (hi ι hι) κ (hi κ hκ),
    fun ι hι κ hκ => hW.locs₂ ι (hi ι hι) κ (hi κ hκ),
    fun ι hι => (hW.just ι (hi ι hι)).mono hle, fun ι hι => hW.base ι (hi ι hι)⟩

/-- Well-formedness survives adding one justified island disjoint from the others. -/
lemma cons_island {W' : World} {ι : Island} (hW : World.WfAt once W) (hle : W.le W')
    (T₁ : ⊢ W'.ε₁ ⦂Env) (T₂ : ⊢ W'.ε₂ ⦂Env) (hc : W'.ch.Wf)
    (hi : ∀ κ ∈ W'.isl, κ = ι ∨ κ ∈ W.isl) (hj : ι.Justified once W')
    (hb : World.WfAt once ι.base) (f₁ : ∀ x ∈ ι.locs₁, ∀ κ ∈ W.isl, x ∉ κ.locs₁)
    (f₂ : ∀ x ∈ ι.locs₂, ∀ κ ∈ W.isl, x ∉ κ.locs₂) :
    World.WfAt once W' := by
  refine ⟨T₁, T₂, hc, fun κ hκ κ' hκ' x hx hx' => ?_, fun κ hκ κ' hκ' x hx hx' => ?_,
    fun κ hκ => ?_, fun κ hκ => ?_⟩
  · rcases hi κ hκ with rfl | h <;> rcases hi κ' hκ' with rfl | h'
    · rfl
    · exact absurd hx' (f₁ x hx κ' h')
    · exact absurd hx (f₁ x hx' κ h)
    · exact hW.locs₁ κ h κ' h' x hx hx'
  · rcases hi κ hκ with rfl | h <;> rcases hi κ' hκ' with rfl | h'
    · rfl
    · exact absurd hx' (f₂ x hx κ' h')
    · exact absurd hx (f₂ x hx' κ h)
    · exact hW.locs₂ κ h κ' h' x hx hx'
  · rcases hi κ hκ with rfl | h
    · exact hj
    · exact (hW.just κ h).mono hle
  · rcases hi κ hκ with rfl | h
    · exact hb
    · exact hW.base κ h

end World.WfAt

end Equality
