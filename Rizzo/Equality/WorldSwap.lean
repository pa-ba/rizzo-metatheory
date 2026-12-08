import Rizzo.Equality.Ownership

/-!
Exchanging the two machines of a world, and the notions on worlds read the other way
round, so that statements about the right machine follow from those about the left.
-/

open Typ

namespace Equality

--------------------------------------
-- Exchanging the machines of worlds --
--------------------------------------

/-- The world with its two machines exchanged, also in every island. -/
def World.swap (W : World) : World :=
  ⟨W.σ₂, W.σ₁, W.ch.swap, W.isl.map fun ι => ⟨ι.h₂, ι.h₁, ι.B, ι.base.swap, ι.o₂, ι.o₁⟩⟩
  termination_by sizeOf W
  decreasing_by
    rename_i h
    exact Island.sizeOf_base_lt h

/-- The island with its two machines exchanged. -/
def IslandOf.swap (ι : Island) : Island := ⟨ι.h₂, ι.h₁, ι.B, ι.base.swap, ι.o₂, ι.o₁⟩

@[simp] lemma IslandOf.swap_h₁ {ι : Island} : ι.swap.h₁ = ι.h₂ := rfl
@[simp] lemma IslandOf.swap_h₂ {ι : Island} : ι.swap.h₂ = ι.h₁ := rfl
@[simp] lemma IslandOf.swap_B {ι : Island} : ι.swap.B = ι.B := rfl
@[simp] lemma IslandOf.swap_base {ι : Island} : ι.swap.base = ι.base.swap := rfl
@[simp] lemma IslandOf.swap_o₁ {ι : Island} : ι.swap.o₁ = ι.o₂ := rfl
@[simp] lemma IslandOf.swap_o₂ {ι : Island} : ι.swap.o₂ = ι.o₁ := rfl
@[simp] lemma IslandOf.swap_locs₁ {ι : Island} : ι.swap.locs₁ = ι.locs₂ := rfl
@[simp] lemma IslandOf.swap_locs₂ {ι : Island} : ι.swap.locs₂ = ι.locs₁ := rfl

lemma World.swap_def (W : World) :
    W.swap = ⟨W.σ₂, W.σ₁, W.ch.swap, W.isl.map IslandOf.swap⟩ := by
  rw [World.swap]; rfl

@[simp] lemma World.swap_σ₁ {W : World} : W.swap.σ₁ = W.σ₂ := by rw [World.swap_def]
@[simp] lemma World.swap_σ₂ {W : World} : W.swap.σ₂ = W.σ₁ := by rw [World.swap_def]
@[simp] lemma World.swap_ch {W : World} : W.swap.ch = W.ch.swap := by rw [World.swap_def]
@[simp] lemma World.swap_isl {W : World} : W.swap.isl = W.isl.map IslandOf.swap := by
  rw [World.swap_def]

@[simp] lemma World.swap_ε₁ {W : World} : W.swap.ε₁ = W.ε₂ := by
  simp only [World.ε₁, World.ε₂, World.Δ₁, World.Δ₂, World.swap_σ₁, World.swap_ch]; rfl

@[simp] lemma World.swap_ε₂ {W : World} : W.swap.ε₂ = W.ε₁ := by
  simp only [World.ε₁, World.ε₂, World.Δ₁, World.Δ₂, World.swap_σ₂, World.swap_ch]; rfl

@[simp] lemma World.swap_Δ₁ {W : World} : W.swap.Δ₁ = W.Δ₂ := by
  simp only [World.Δ₁, World.Δ₂, World.swap_ch]; rfl

@[simp] lemma World.swap_Δ₂ {W : World} : W.swap.Δ₂ = W.Δ₁ := by
  simp only [World.Δ₁, World.Δ₂, World.swap_ch]; rfl

lemma World.swap_ρ {W : World} {κ₁ κ₂} : W.swap.ρ κ₂ κ₁ ↔ W.ρ κ₁ κ₂ := by
  simp only [World.ρ, World.swap_ch]; rfl

@[simp] theorem World.swap_swap : ∀ W : World, W.swap.swap = W := by
  intro W
  induction W using World.induction with
  | h W ih =>
    have hi : ∀ ι ∈ W.isl, (IslandOf.swap ∘ IslandOf.swap) ι = id ι := by
      intro ι hι
      cases ι with | mk h₁ h₂ B base o₁ o₂ =>
      have := ih _ hι
      simp only [Function.comp, IslandOf.swap, id] at this ⊢
      rw [this]
    rw [World.swap_def W.swap]
    simp only [World.swap_σ₁, World.swap_σ₂, World.swap_ch, World.swap_isl, Chans.swap_swap,
      List.map_map]
    rw [List.map_congr_left hi, List.map_id]
    exact World.eta W

@[simp] lemma IslandOf.swap_swap (ι : Island) : ι.swap.swap = ι := by
  cases ι with | mk h₁ h₂ B base o₁ o₂ =>
  simp [IslandOf.swap]

lemma World.mem_swap_isl {W : World} {ι : Island} : ι ∈ W.swap.isl ↔ ι.swap ∈ W.isl := by
  rw [World.swap_isl, List.mem_map]
  constructor
  · rintro ⟨κ, hκ, rfl⟩; rwa [IslandOf.swap_swap]
  · intro h; exact ⟨ι.swap, h, IslandOf.swap_swap ι⟩

lemma World.swap_mem_isl {W : World} {ι : Island} : ι ∈ W.isl → ι.swap ∈ W.swap.isl :=
  fun h => World.mem_swap_isl.mpr (by rwa [IslandOf.swap_swap])

lemma World.le.swap {W W' : World} : W.le W' → W.swap.le W'.swap := by
  intro h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using h.now₂
  · simpa using h.now₁
  · simpa using h.chans₂
  · simpa using h.chans₁
  · intro κ₂ κ₁ hb; exact World.swap_ρ.mpr (h.bij (World.swap_ρ.mp hb))
  · intro ι hι; exact World.mem_swap_isl.mpr (h.isl _ (World.mem_swap_isl.mp hι))

lemma World.Fresh.swap {W W' : World} : World.Fresh W W' → World.Fresh W.swap W'.swap := by
  intro h
  refine ⟨fun κ₂ κ₁ hb => ?_, fun ι hι => ?_⟩
  · rcases h.chan (World.swap_ρ.mp hb) with hb' | ⟨n₁, n₂⟩
    · exact .inl (World.swap_ρ.mpr hb')
    · exact .inr ⟨by simpa using n₂, by simpa using n₁⟩
  · rcases h.isl _ (World.mem_swap_isl.mp hι) with hι' | ⟨n₁, n₂⟩
    · exact .inl (World.mem_swap_isl.mpr hι')
    · exact .inr ⟨by simpa using n₂, by simpa using n₁⟩

lemma World.ExtW.swap {wf wf' : World → Prop} {W W' : World} : (∀ Y, wf Y → wf' Y.swap) →
    World.ExtW wf W W' → World.ExtW wf' W.swap W'.swap :=
  fun hw h => ⟨h.toLe.swap, h.fresh.swap, hw _ h.wf⟩

lemma World.FreshK.swap {M : World} {A₁ A₂} {o₁ o₂ : Option Loc} {W W' : World} :
    World.FreshK M A₁ A₂ o₁ o₂ W W' → World.FreshK M.swap A₂ A₁ o₂ o₁ W.swap W'.swap := by
  intro h
  refine ⟨fun κ₂ κ₁ hb => ?_, fun ι hι => ?_⟩
  · rcases h.chan (World.swap_ρ.mp hb) with hb' | ⟨n₁, n₂⟩
    · exact .inl (World.swap_ρ.mpr hb')
    · exact .inr ⟨by simpa using n₂, by simpa using n₁⟩
  · rcases h.isl _ (World.mem_swap_isl.mp hι) with hι' | ⟨n₁, n₂⟩
    · exact .inl (World.mem_swap_isl.mpr hι')
    · exact .inr ⟨by simpa using n₂, by simpa using n₁⟩

lemma World.ExtK.swap {wf wf' : World → Prop} {M : World} {A₁ A₂} {o₁ o₂ : Option Loc}
    {W W' : World} : (∀ Y, wf Y → wf' Y.swap) → World.ExtK wf M A₁ A₂ o₁ o₂ W W' →
    World.ExtK wf' M.swap A₂ A₁ o₂ o₁ W.swap W'.swap :=
  fun hw h => ⟨h.toLe.swap, h.fresh.swap, hw _ h.wf⟩

lemma World.Processed.swap {W W' : World} : World.Processed W W' → World.Processed W.swap W'.swap :=
  fun h => ⟨by simpa using h.2, by simpa using h.1⟩

lemma World.Linked.swap {W : World} {B} {t₁ t₂ : MVal} : W.Linked B t₁ t₂ →
    W.swap.Linked B t₂ t₁ := by
  intro h
  rcases h with ⟨ι, hι, hB, c₁, c₂, m₁, m₂, r₁, r₁', r₂, r₂'⟩ | ⟨s₁, s₂⟩
  · exact .inl ⟨ι.swap, World.swap_mem_isl hι, hB, c₂, c₁, by simpa using m₂, by simpa using m₁,
      by simpa using r₂, by simpa using r₂', by simpa using r₁, by simpa using r₁'⟩
  · exact .inr ⟨by simpa using s₂, by simpa using s₁⟩

/-- `World.Linked.stepL` for the right machine. -/
lemma World.Linked.stepR {W : World} {B a b} {s : Sig} {t₁ : MVal} : W.ε₂.now.lookup a = some s →
    s.tail = MVal.tail b → W.Linked B t₁ (MVal.tail b) → W.Linked B t₁ (MVal.tail a) := by
  intro ha hs h
  simpa using (World.Linked.stepL (W := W.swap) (by simpa using ha) hs h.swap).swap

/-- `World.Linked.tailOfL` for the right machine. -/
lemma World.Linked.tailOfR {W : World} {B l₂} {t₁ : MVal} {Δ₂'} : ⊢[Δ₂'] W.ε₂.now ⦂now →
    l₂ ∈ W.ε₂.now → W.Linked B t₁ (MVal.tail l₂) → W.Linked B t₁ (W.ε₂.now.tailOf l₂) := by
  intro T₂ m₂ h
  simpa using (h.swap.tailOfL (W := W.swap) (by simpa using T₂) (by simpa using m₂)).swap

/-- Linked tails stay linked when each is replaced by the end of its chain of references. -/
lemma World.Linked.tailOf {W : World} {B l₁ l₂ Δ₁' Δ₂'} : ⊢[Δ₁'] W.ε₁.now ⦂now →
    ⊢[Δ₂'] W.ε₂.now ⦂now → l₁ ∈ W.ε₁.now → l₂ ∈ W.ε₂.now →
    W.Linked B (MVal.tail l₁) (MVal.tail l₂) →
    W.Linked B (W.ε₁.now.tailOf l₁) (W.ε₂.now.tailOf l₂) :=
  fun T₁ T₂ m₁ m₂ h => tailOfR T₂ m₂ (tailOfL T₁ m₁ h)

/-- A relation at each type, read with the two machines exchanged. -/
def swapR (R : Typ → World → MVal → MVal → Prop) : Typ → World → MVal → MVal → Prop :=
  fun B W v₁ v₂ => R B W.swap v₂ v₁

lemma swapR_swapR (R : Typ → World → MVal → MVal → Prop) : swapR (swapR R) = R := by
  funext B W v₁ v₂; simp [swapR]

/-- A predicate on worlds, read with the two machines exchanged. -/
def swapP (P : World → Prop) : World → Prop := fun W => P W.swap

lemma Reest.swap {R : Typ → World → MVal → MVal → Prop} {τ : TickEv} {W' : World} {ι : Island} :
    Reest R τ W' ι → Reest (swapR R) τ.swap W'.swap ι.swap := by
  intro h
  obtain ⟨m₁, m₂, ag, nt, tk⟩ := h
  simp only [Reest, IslandOf.swap_h₁, IslandOf.swap_h₂, IslandOf.swap_B, World.swap_ε₁,
    World.swap_ε₂, TickEv.swap_ev₁, TickEv.swap_ev₂]
  refine ⟨m₂, m₁, ag.symm, fun hf => ?_, fun ht => ?_⟩
  · obtain ⟨ι', hι', h₁, h₂, hB⟩ := nt (ag.trans hf)
    exact ⟨ι'.swap, World.swap_mem_isl hι', h₂, h₁, hB⟩
  · obtain ⟨Y, s₁, s₂, hY, b₁, b₂, l₁, l₂, t₁, t₂, hR, hL⟩ := tk (ag.trans ht)
    refine ⟨Y.swap, s₂, s₁, hY.swap, by simpa using b₂, by simpa using b₁, l₂, l₁, t₂, t₁, ?_,
      hL.swap⟩
    show R ι.B Y.swap.swap s₁.head s₂.head
    rwa [World.swap_swap]

lemma TickW.swap {R : Typ → World → MVal → MVal → Prop} {wf : World → Prop} {W W' : World}
    {τ : TickEv} (T : TickW R wf W τ W') :
    TickW (swapR R) (swapP wf) W.swap τ.swap W'.swap where
  event := by rw [World.swap_ch]; exact T.event.swap
  tick₁ := by rw [World.swap_ε₁, World.swap_ε₁, TickEv.swap_ev₁]; exact T.tick₂
  tick₂ := by rw [World.swap_ε₂, World.swap_ε₂, TickEv.swap_ev₂]; exact T.tick₁
  bij := fun κ₂ κ₁ hb => World.swap_ρ.mpr (T.bij (World.swap_ρ.mp hb))
  valid := T.valid.swap
  reest := fun ι hι => by
    have := (T.reest _ (World.mem_swap_isl.mp hι)).swap
    rwa [IslandOf.swap_swap] at this
  wf := by show wf W'.swap.swap; rw [World.swap_swap]; exact T.wf

lemma Seen.swap {tick tick' : World → TickEv → World → Prop} {W P M : World}
    {o₁ o₂ : Option Loc} {τ : TickEv} {A₁ A₂ : Env}
    (ht : ∀ X Y, tick X τ Y → tick' X.swap τ.swap Y.swap) (S : Seen tick W o₁ o₂ τ P M A₁ A₂) :
    Seen tick' W.swap o₂ o₁ τ.swap P.swap M.swap A₂ A₁ where
  tick := fun X hX b₁ b₂ hm => by
    have hX' : X.swap.le W := by simpa using hX.swap
    have := S.tick X.swap hX' (by simpa using b₂) (by simpa using b₁) (fun ι hι => by
      have := hm ι.swap (World.mem_swap_isl.mp hι)
      simpa using this.symm)
    simpa using ht _ _ this
  bij := fun κ₂ κ₁ hb => World.swap_ρ.mpr (S.bij (World.swap_ρ.mp hb))
  isl := fun ι hι => World.mem_swap_isl.mpr (S.isl _ (World.mem_swap_isl.mp hι))
  own₁ := by simp only [World.swap_ε₁, TickEv.swap_ev₁]; exact S.own₂
  own₂ := by simp only [World.swap_ε₂, TickEv.swap_ev₂]; exact S.own₁
  chan₁ := fun κ₂ κ₁ hb hA => by simpa using S.chan₂ (World.swap_ρ.mp hb) hA
  chan₂ := fun κ₂ κ₁ hb hA => by simpa using S.chan₁ (World.swap_ρ.mp hb) hA
  isl₁ := fun ι hι x hx => by simpa using S.isl₂ _ (World.mem_swap_isl.mp hι) x (by simpa using hx)
  isl₂ := fun ι hι x hx => by simpa using S.isl₁ _ (World.mem_swap_isl.mp hι) x (by simpa using hx)

/-- A relation between stored tails, read with the two machines exchanged. -/
def swapO (once : OnceTy) : OnceTy := fun B W o₁ o₂ v₁ v₂ => once B W.swap o₂ o₁ v₂ v₁

lemma IslandOf.Justified.swap {once} {W : World} {ι : Island} : ι.Justified once W →
    ι.swap.Justified (swapO once) W.swap := by
  intro h
  obtain ⟨s₁, s₂, l₁, l₂, t₁, t₂, ho⟩ := h.tails
  refine ⟨h.le.swap, by simpa using h.below₂, by simpa using h.below₁, by simpa using h.own₂,
    by simpa using h.own₁, s₂, s₁, by simpa using l₂, by simpa using l₁, t₂, t₁, ?_⟩
  show once (.sig ι.B) ι.base.swap.swap ι.o₁ ι.o₂ s₁.tail s₂.tail
  rwa [World.swap_swap]

lemma World.WfAt.swap {once} {W : World} : World.WfAt once W → World.WfAt (swapO once) W.swap := by
  intro h
  induction h with
  | @mk W T₁ T₂ hc i₁ i₂ hj _ ih =>
    refine ⟨by simpa using T₂, by simpa using T₁, by rw [World.swap_ch]; exact hc.swap,
      fun ι hι κ hκ x hx hx' => ?_, fun ι hι κ hκ x hx hx' => ?_, fun ι hι => ?_, fun ι hι => ?_⟩
    · have := i₂ _ (World.mem_swap_isl.mp hι) _ (World.mem_swap_isl.mp hκ) x (by simpa using hx)
        (by simpa using hx')
      simpa using congrArg IslandOf.swap this
    · have := i₁ _ (World.mem_swap_isl.mp hι) _ (World.mem_swap_isl.mp hκ) x (by simpa using hx)
        (by simpa using hx')
      simpa using congrArg IslandOf.swap this
    · have := (hj _ (World.mem_swap_isl.mp hι)).swap
      rwa [IslandOf.swap_swap] at this
    · have := ih _ (World.mem_swap_isl.mp hι)
      rwa [IslandOf.swap_base, World.swap_swap] at this

end Equality
