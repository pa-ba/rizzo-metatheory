import Rizzo.Equality.Validity
import Rizzo.Equality.Contexts
import Rizzo.Equality.TickWorlds
import Rizzo.Equality.Observation
import Rizzo.MainResults

/-!
Adequacy of the logical relation and soundness of the theory for observations, contextual
equivalence and the game. A move of the environment is a tick of both machines; a chain of
related programs runs in lockstep, a move routed link by link through the machines in the
middle, under the composite of the links' channel renamings.
-/

open Typ Term

namespace Equality

---------------------------------------
-- What the relation says of results --
---------------------------------------

/-- An environment entry at a closed type whose related values show the same up to the
world's renaming, heaps substituted in. -/
def SemTy.Obs (E : SemTy) : Prop :=
  E.type.Closed ∧ ∀ ⦃i W⦄ ⦃v₁ v₂ : MVal⦄, (⊢[W.Δ₁] W.ε₁.now ⦂now) → (⊢[W.Δ₂] W.ε₂.now ⦂now) →
    E.rel i W v₁ v₂ → ObsEqρ W.ρ E.type (v₁.val.heapSub W.ε₁.now) (v₂.val.heapSub W.ε₂.now)

/-- **The relation determines the observation**, in environments whose entries do: related
values give `ObsEqρ` results under the world's renaming, heaps substituted in. -/
theorem VRelE.obsEq {A : Typ} : ∀ {ρ : SemEnv}, SemEnv.All SemTy.Obs ρ →
    ∀ {i W} {v₁ v₂ : MVal}, (⊢[W.Δ₁] W.ε₁.now ⦂now) → (⊢[W.Δ₂] W.ε₂.now ⦂now) →
      VRelE A ρ i W v₁ v₂ →
      ObsEqρ W.ρ (A.substAll ρ.types) (v₁.val.heapSub W.ε₁.now) (v₂.val.heapSub W.ε₂.now) := by
  induction A with
  | var n =>
      intro ρ hρ i W v₁ v₂ T₁ T₂ V
      rw [VRelE.var_def] at V
      obtain ⟨E, hE, V⟩ := V
      have hty : (Typ.var n).substAll ρ.types = E.type := by
        simp [Typ.substAll, SemEnv.types, List.getD_eq_getElem?_getD, hE]
      rw [hty]
      exact (SemEnv.All.get hρ hE).2 T₁ T₂ V
  | unit =>
      intro ρ _ i W v₁ v₂ _ _ V
      obtain ⟨h₁, h₂⟩ := VRelE.unit_eq ▸ V
      rw [h₁, h₂, heapSub_unit, heapSub_unit]
      exact .unit
  | chan =>
      intro ρ _ i W v₁ v₂ _ _ V
      obtain ⟨κ₁, κ₂, h₁, h₂, hρ, -⟩ := VRelE.chan_eq ▸ V
      rw [h₁, h₂, heapSub_chan, heapSub_chan]
      exact .chan hρ
  | prod A B ihA ihB =>
      intro ρ hρ i W v₁ v₂ T₁ T₂ V
      obtain ⟨a₁, a₂, b₁, b₂, rfl, rfl, VA, VB⟩ := VRelE.prod_eq ▸ V
      erw [heapSub_pair, heapSub_pair]
      exact .pair (ihA hρ T₁ T₂ VA) (ihB hρ T₁ T₂ VB)
  | sum A B ihA ihB =>
      intro ρ hρ i W v₁ v₂ T₁ T₂ V
      rcases VRelE.sum_eq ▸ V with ⟨a₁, a₂, rfl, rfl, VA⟩ | ⟨b₁, b₂, rfl, rfl, VB⟩
      · erw [heapSub_in1, heapSub_in1]; exact .in1 (ihA hρ T₁ T₂ VA)
      · erw [heapSub_in2, heapSub_in2]; exact .in2 (ihB hρ T₁ T₂ VB)
  | arr | delayA | delayE => intros; constructor
  | sig B ih =>
      intro ρ hρ i W v₁ v₂ T₁ T₂ V
      obtain ⟨l₁, l₂, s₁, s₂, rfl, rfl, hl₁, hl₂, ht₁, ht₂, hhd, -⟩ := VRelE.sig_eq ▸ V
      have hh := ih hρ T₁ T₂ hhd
      rw [T₁.heapSub_head hl₁, T₂.heapSub_head hl₂] at hh
      show ObsEqρ _ _ ((Term.loc l₁).heapSub W.ε₁.now) ((Term.loc l₂).heapSub W.ε₂.now)
      rw [heapSub_loc_some hl₁, heapSub_loc_some hl₂, heapSub_sig, heapSub_sig, ht₁, ht₂]
      exact .sig hh
  | mu F ihF =>
      intro ρ hρ i W v₁ v₂ T₁ T₂ V
      obtain ⟨hw, V⟩ := VRelE.mu_def.mp V
      have hF := hw.mu_body
      have hcl : ∀ C ∈ ρ.types, C.Closed := SemEnv.All.types_closed (fun E hE => (hρ E hE).1)
      have hT : ((μ F).substAll ρ.types).Closed := Typ.substAll_Wf_closed (by simpa using hw) hcl
      let P : Rel := fun _ W v₁ v₂ => (⊢[W.Δ₁] W.ε₁.now ⦂now) → (⊢[W.Δ₂] W.ε₂.now ⦂now) →
        ObsEqρ W.ρ ((μ F).substAll ρ.types) (v₁.val.heapSub W.ε₁.now) (v₂.val.heapSub W.ε₂.now)
      have key : Rel.Le (Rel.lfp (muΦ F ρ)) P := by
        refine Rel.lfp_induct (muΦ_mono hF) ?_
        intro k W₀ u₁ u₂ hu T₁ T₂
        obtain ⟨a₁, a₂, rfl, rfl, Ha⟩ := hu
        have ho : SemEnv.All SemTy.Obs
            (⟨(μ F).substAll ρ.types, Rel.inf (Rel.lfp (muΦ F ρ)) P⟩ :: ρ) :=
          SemEnv.All.cons ⟨hT, fun _ _ _ _ T₁ T₂ hv => hv.2 T₁ T₂⟩ hρ
        have h := ihF ho T₁ T₂ Ha
        simp only [SemEnv.types_cons] at h
        rw [← Typ.muBody_sub (by simpa using hF) hcl] at h
        erw [heapSub_cons, heapSub_cons]
        exact .cons h
      exact key V T₁ T₂

/-- Related values show the same up to the world's renaming, heaps substituted in. -/
theorem VRel.obsEq {A i W} {v₁ v₂ : MVal} : ⊢[W.Δ₁] W.ε₁.now ⦂now → ⊢[W.Δ₂] W.ε₂.now ⦂now →
    VRel i A W v₁ v₂ → ObsEqρ W.ρ A (v₁.val.heapSub W.ε₁.now) (v₂.val.heapSub W.ε₂.now) := by
  intro T₁ T₂ V
  have := VRelE.obsEq SemEnv.All.nil T₁ T₂ V
  simpa using this

----------------------------
-- A move of the machines --
----------------------------

/-- A machine's part in a move: a reactive step on its event, or nothing. -/
inductive Move : MVal × Heap × ChanCtx → Option Event → MVal × Heap × ChanCtx → Prop
  | step {c c' : MVal × Heap × ChanCtx} {e : Event} : c [e]⟹ c' → Move c (some e) c'
  | idle {c : MVal × Heap × ChanCtx} : Move c none c

/-- A well-typed machine can make its part in any move. -/
lemma Move.exists {v : MVal} {η Δ} {o : Option Event} : ⊢[Δ] η ⦂now →
    (∀ e, o = some e → ⊢[Δ] e ⦂Event) → ∃ c, Move (v, η, Δ) o c := by
  intro hη ho
  cases o with
  | none => exact ⟨_, .idle⟩
  | some e =>
      obtain ⟨η', Δ', S⟩ := ReactStep.progress (v := v) (ho e rfl) hη
      exact ⟨_, .step S⟩

/-- A move keeps the channels beyond `Δ₀` at closed types. -/
lemma Move.closedOver {Δ₀ : ChanCtx} {v : MVal} {η Δ} {o : Option Event}
    {c : MVal × Heap × ChanCtx} : ⊢[Δ] η ⦂now → (∀ e, o = some e → ⊢[Δ] e ⦂Event) →
    Move (v, η, Δ) o c → Δ₀.ClosedOver Δ → Δ₀.ClosedOver c.2.2 := by
  intro hη ho S h
  cases S with
  | idle => exact h
  | step S => exact ReactStep.closedOver (ho _ rfl) hη S h

/-- **A machine's part in a move is its part in a tick** (`MTick`), between two time steps
(whole heap as `now`, empty `earlier`). -/
lemma Move.mtick {v : MVal} {ε : Env} {o : Option Event} {c : MVal × Heap × ChanCtx} : ⊢ ε ⦂Env →
    ε.earlier = ∅ → (∀ e, o = some e → ⊢[ε.chans] e ⦂Event) → Move (v, ε.now, ε.chans) o c →
    ∃ ε', c = (v, ε'.now, ε'.chans) ∧ ε'.earlier = ∅ ∧ (⊢ ε' ⦂Env) ∧ MTick ε o ε' ∧
      ∀ l ∈ ε.now, l ∈ ε'.now := by
  intro hε he ho S
  obtain ⟨⟨ηN, ηE, D⟩, Δ⟩ := ε
  obtain rfl : ηE = ∅ := he
  cases S with
  | idle =>
      exact ⟨_, rfl, rfl, hε, ⟨ηN, D, Δ, AList.refl _, AList.refl _, .done⟩, fun _ h => h⟩
  | step S =>
      cases S with
      | react U =>
          have hev : ⊢[Δ] _ ⦂Event := ho _ rfl
          have hε' := Updates.preserve (ε := ∅ ✓[_] ηN ⧸ Δ) hev (IsEnv.start hε.1) U
          exact ⟨_, rfl, rfl, hε',
            ⟨ηN, Δ, _, _, AList.refl _, AList.refl _, hε.1, hev, U, .done⟩,
            fun l hl => Updates.mem_now U rfl l (.inr hl)⟩

/-- **Related values across a tick of the machines**, one index down, in the tick world
that exists for it. -/
theorem VRel.step {i A} {W : World} {τ : TickEv} {ε₁ ε₂ : Env} {v₁ v₂ : MVal} (hW : W.Wf (i + 1))
    (V : VRel (i + 1) A W v₁ v₂) (hτ : τ.Rel W.ch) (T₁ : MTick W.ε₁ τ.ev₁ ε₁)
    (T₂ : MTick W.ε₂ τ.ev₂ ε₂) (hp₁ : ∀ l ∈ W.ε₁.now, l ∈ ε₁.now) (hp₂ : ∀ l ∈ W.ε₂.now, l ∈ ε₂.now)
    (hε₁ : ⊢ ε₁ ⦂Env) (hε₂ : ⊢ ε₂ ⦂Env) :
    ∃ W', Tick i W τ W' ∧ W'.ε₁ = ε₁ ∧ W'.ε₂ = ε₂ ∧ VRel i A W' v₁ v₂ := by
  obtain ⟨W', T, e₁, e₂⟩ := Tick.exists hW hτ T₁ T₂ hp₁ hp₂ hε₁ hε₂
  exact ⟨W', T, e₁, e₂, V.tick T⟩

-----------------------------------
-- Two machines between two time --
-- steps                         --
-----------------------------------

/-- **Two machines between two time steps**, `(v₁, W.ε₁.now, W.Δ₁)` and
`(v₂, W.ε₂.now, W.Δ₂)`, related at `n` in a well-formed world over `Δ`. -/
structure Link (Δ : ChanCtx) (n : Nat) (A : Typ) (W : World) (v₁ v₂ : MVal) : Prop where
  wf : W.Wf n
  over : W.Over Δ
  closed : Δ.ClosedOver W.Δ₁
  rest₁ : W.ε₁.earlier = ∅
  rest₂ : W.ε₂.earlier = ∅
  rel : VRel n A W v₁ v₂

namespace Link

variable {Δ : ChanCtx} {n : Nat} {A : Typ} {W : World} {v₁ v₂ : MVal}

lemma down {m} : m ≤ n → Link Δ n A W v₁ v₂ → Link Δ m A W v₁ v₂ :=
  fun hm L => ⟨L.wf.down hm, L.over, L.closed, L.rest₁, L.rest₂, L.rel.down hm⟩

/-- The two machines show the same up to the world's renaming. -/
lemma obsEq : Link Δ n A W v₁ v₂ →
    ObsEqρ W.ρ A (v₁.val.heapSub W.ε₁.now) (v₂.val.heapSub W.ε₂.now) :=
  fun L => L.rel.obsEq L.wf.nowL L.wf.nowR

/-- **A move of the environment** on events the world relates takes a link at `n + 1` to
one at `n`, under an extended renaming. -/
theorem move (L : Link Δ (n + 1) A W v₁ v₂) {τ : TickEv} (hτ : τ.Rel W.ch)
    {c₁ c₂ : MVal × Heap × ChanCtx} : Move (v₁, W.ε₁.now, W.Δ₁) τ.ev₁ c₁ →
    Move (v₂, W.ε₂.now, W.Δ₂) τ.ev₂ c₂ →
    ∃ W', Link Δ n A W' v₁ v₂ ∧ W.ρ.Le W'.ρ ∧
      c₁ = (v₁, W'.ε₁.now, W'.Δ₁) ∧ c₂ = (v₂, W'.ε₂.now, W'.Δ₂) := by
  intro S₁ S₂
  have hcl := Move.closedOver L.wf.nowL (fun _ he => hτ.wf₁ he) S₁ L.closed
  obtain ⟨ε₁, rfl, r₁, hε₁, T₁, P₁⟩ :=
    Move.mtick L.wf.env₁ L.rest₁ (fun _ he => hτ.wf₁ he) S₁
  obtain ⟨ε₂, rfl, r₂, hε₂, T₂, P₂⟩ :=
    Move.mtick L.wf.env₂ L.rest₂ (fun _ he => hτ.wf₂ he) S₂
  obtain ⟨W', T, rfl, rfl, V⟩ := VRel.step L.wf L.rel hτ T₁ T₂ P₁ P₂ hε₁ hε₂
  exact ⟨W', ⟨T.wf, T.over L.over, hcl, r₁, r₂, V⟩, T.bij, rfl, rfl⟩

end Link

-------------------------------
-- The moves of the game     --
-------------------------------

/-- **What two machines receive in a move**: events on related channels with renamed values,
an event on an unpaired channel for one machine, or nothing (a link the move misses). -/
inductive GMove (C : Chans) : Option Event → Option Event → Prop
  | both {e₁ e₂ : Event} : ⊢[C.Δ₁] e₁ ⦂Event → ⊢[C.Δ₂] e₂ ⦂Event → C.ρ e₁.chan e₂.chan →
      C.ρ.Renames e₁.val e₂.val → GMove C (some e₁) (some e₂)
  | left {e : Event} : ⊢[C.Δ₁] e ⦂Event → (∀ κ, ¬ C.ρ e.chan κ) → C.ρ.Covers e.val →
      GMove C (some e) none
  | right {e : Event} : ⊢[C.Δ₂] e ⦂Event → (∀ κ, ¬ C.ρ κ e.chan) → C.ρ.swap.Covers e.val →
      GMove C none (some e)
  | none : GMove C none none

/-- What the right machine receives is one of its events. -/
lemma GMove.wf₂ {C : Chans} {o₁ : Option Event} {e} : GMove C o₁ (some e) → ⊢[C.Δ₂] e ⦂Event := by
  intro M
  cases M with
  | both _ h₂ _ _ => exact h₂
  | right h _ _ => exact h

/-- **Routing.** A move under a composite renaming splits into a move on each half, the
middle machine receiving the value under its own names (`ChanRen.Renames.split`). -/
theorem GMove.route {Δ₁ Δ₂ Δ₃} {ρ ρ' : ChanRen} (h : Chans.Wf ⟨Δ₁, Δ₂, ρ⟩)
    (h' : Chans.Wf ⟨Δ₂, Δ₃, ρ'⟩) {o₁ o₃ : Option Event} : GMove ⟨Δ₁, Δ₃, ρ.comp ρ'⟩ o₁ o₃ →
    ∃ o₂, GMove ⟨Δ₁, Δ₂, ρ⟩ o₁ o₂ ∧ GMove ⟨Δ₂, Δ₃, ρ'⟩ o₂ o₃ := by
  intro M
  cases M with
  | @both e₁ e₃ h₁ h₃ hb R =>
      obtain ⟨κ, hb₁, hb₂⟩ := hb
      obtain ⟨v, R₁, R₂⟩ := R.split
      have hm : ⊢[Δ₂] (κ ↦ v) ⦂Event := h₁.renames h hb₁ R₁
      exact ⟨some (κ ↦ v), .both h₁ hm hb₁ R₁, .both hm h₃ hb₂ R₂⟩
  | @left e h₁ hun hc =>
      obtain ⟨w, R⟩ := hc
      obtain ⟨v, R₁, R₂⟩ := R.split
      by_cases hp : ∃ κ, ρ e.chan κ
      · obtain ⟨κ, hb₁⟩ := hp
        have hm : ⊢[Δ₂] (κ ↦ v) ⦂Event := h₁.renames h hb₁ R₁
        exact ⟨some (κ ↦ v), .both h₁ hm hb₁ R₁,
          .left hm (fun κ' hb₂ => hun κ' ⟨κ, hb₁, hb₂⟩) ⟨w, R₂⟩⟩
      · exact ⟨Option.none, .left h₁ (fun κ hb₁ => hp ⟨κ, hb₁⟩) ⟨v, R₁⟩, .none⟩
  | @right e h₃ hun hc =>
      obtain ⟨w, R⟩ := hc
      -- the swapped composite also goes through the second machine
      have R' : (ρ'.swap.comp ρ.swap).Renames e.val w :=
        R.mono le_rfl fun _ _ ⟨κ, a, b⟩ => ⟨κ, b, a⟩
      obtain ⟨v, R₁, R₂⟩ := R'.split
      by_cases hp : ∃ κ, ρ' κ e.chan
      · obtain ⟨κ, hb₂⟩ := hp
        have hm : ⊢[Δ₂] (κ ↦ v) ⦂Event := h₃.renames h'.swap hb₂ R₁
        exact ⟨some (κ ↦ v), .right hm (fun κ' hb₁ => hun κ' ⟨κ, hb₁, hb₂⟩) ⟨w, R₂⟩,
          .both hm h₃ hb₂ R₁.swap⟩
      · exact ⟨Option.none, .none, .right h₃ (fun κ hb₂ => hp ⟨κ, hb₂⟩) ⟨v, R₁⟩⟩
  | none => exact ⟨Option.none, .none, .none⟩

/-- **A move on one link** takes it from `n + 1` to `n`. -/
theorem Link.gmove {Δ n A} {W : World} {v₁ v₂ : MVal} (L : Link Δ (n + 1) A W v₁ v₂)
    {o₁ o₂ : Option Event} {c₁ c₂ : MVal × Heap × ChanCtx} : GMove W.ch o₁ o₂ →
    Move (v₁, W.ε₁.now, W.Δ₁) o₁ c₁ → Move (v₂, W.ε₂.now, W.Δ₂) o₂ c₂ →
    ∃ W', Link Δ n A W' v₁ v₂ ∧ W.ρ.Le W'.ρ ∧
      c₁ = (v₁, W'.ε₁.now, W'.Δ₁) ∧ c₂ = (v₂, W'.ε₂.now, W'.Δ₂) := by
  intro M S₁ S₂
  cases M with
  | both h₁ h₂ hb R =>
      exact L.move (τ := .both _ _)
        (Chans.EventRel.of_renames L.wf.ch L.over L.closed h₁ h₂ hb R) S₁ S₂
  | left h hun _ => exact L.move (τ := .left _) ⟨h, hun⟩ S₁ S₂
  | right h hun _ => exact L.move (τ := .right _) ⟨h, hun⟩ S₁ S₂
  | none =>
      cases S₁
      cases S₂
      exact ⟨W, L.down (Nat.le_succ n), ChanRen.Le.refl _, rfl, rfl⟩

----------------------------
-- The machines of a chain --
----------------------------

/-- **The machines of a chain of programs**, each `Link`ed to the next, with the composite
of the links' renamings. -/
inductive ChainRel (Δ : ChanCtx) (n : Nat) (A : Typ) :
    ChanRen → MVal × Heap × ChanCtx → MVal × Heap × ChanCtx → Prop
  | single {W : World} {v₁ v₂ : MVal} : Link Δ n A W v₁ v₂ →
      ChainRel Δ n A W.ρ (v₁, W.ε₁.now, W.Δ₁) (v₂, W.ε₂.now, W.Δ₂)
  | step {W : World} {v₁ v : MVal} {ρ : ChanRen} {c₂ : MVal × Heap × ChanCtx} :
      Link Δ n A W v₁ v → ChainRel Δ n A ρ (v, W.ε₂.now, W.Δ₂) c₂ →
      ChainRel Δ n A (W.ρ.comp ρ) (v₁, W.ε₁.now, W.Δ₁) c₂

namespace ChainRel

variable {Δ : ChanCtx} {n : Nat} {A : Typ} {ρ : ChanRen} {c₁ c₂ : MVal × Heap × ChanCtx}

/-- The renaming of a chain is well formed (one to one, type preserving). -/
lemma wf : ChainRel Δ n A ρ c₁ c₂ → Chans.Wf ⟨c₁.2.2, c₂.2.2, ρ⟩ := by
  intro H
  induction H with
  | single L => exact L.wf.ch
  | step L _ ih => exact Chans.Wf.comp L.wf.ch ih

/-- The channels of the two ends extend `Δ` identically. -/
lemma over : ChainRel Δ n A ρ c₁ c₂ → Chans.Over ⟨c₁.2.2, c₂.2.2, ρ⟩ Δ := by
  intro H
  induction H with
  | single L => exact L.over
  | step L _ ih => exact Chans.Over.comp L.over ih

/-- The two ends of a chain show the same up to its renaming. -/
lemma obsEq : ChainRel Δ n A ρ c₁ c₂ →
    ObsEqρ ρ A (c₁.1.val.heapSub c₁.2.1) (c₂.1.val.heapSub c₂.2.1) := by
  intro H
  induction H with
  | single L => exact L.obsEq
  | step L _ ih => exact ObsEqρ.trans (fun _ κ _ h h' => ⟨κ, h, h'⟩) L.obsEq ih

/-- **A move on a chain** takes it from `n + 1` to `n`, under an extended renaming; the move
is routed through the chain (`GMove.route`). -/
theorem move : ChainRel Δ (n + 1) A ρ c₁ c₂ →
    ∀ {o₁ o₂ : Option Event} {c₁' c₂' : MVal × Heap × ChanCtx},
      GMove ⟨c₁.2.2, c₂.2.2, ρ⟩ o₁ o₂ → Move c₁ o₁ c₁' → Move c₂ o₂ c₂' →
      ∃ ρ', ρ.Le ρ' ∧ ChainRel Δ n A ρ' c₁' c₂' := by
  intro H
  induction H with
  | single L =>
      intro o₁ o₂ c₁' c₂' M S₁ S₂
      obtain ⟨W', L', hb, rfl, rfl⟩ := L.gmove M S₁ S₂
      exact ⟨_, hb, .single L'⟩
  | @step W v₁ v ρ c₂ L rest ih =>
      intro o₁ o₂ c₁' c₂' M S₁ S₂
      obtain ⟨om, M₁, M₂⟩ := GMove.route L.wf.ch rest.wf M
      obtain ⟨cm, Sm⟩ := Move.exists (v := v) L.wf.nowR
        (fun e he => (he ▸ M₁ : GMove _ o₁ (some e)).wf₂)
      obtain ⟨W', L', hb, rfl, rfl⟩ := L.gmove M₁ S₁ Sm
      obtain ⟨ρ', hb', rest'⟩ := ih M₂ Sm S₂
      exact ⟨_, hb.comp hb', .step L' rest'⟩

/-- **A chain wins the game** under its renaming. -/
theorem runRel : ∀ {n : Nat} {ρ : ChanRen} {c₁ c₂ : MVal × Heap × ChanCtx},
    ChainRel Δ n A ρ c₁ c₂ → RunRel n A ρ c₁ c₂
  | 0, ρ, (v₁, η₁, Δ₁), (v₂, η₂, Δ₂), H => by rw [RunRel]; exact ⟨H.wf, H.obsEq⟩
  | n + 1, ρ, (v₁, η₁, Δ₁), (v₂, η₂, Δ₂), H => by
      rw [RunRel]
      refine ⟨H.wf, H.obsEq, fun e₁ e₂ c₁ c₂ h₁ h₂ hb hv S₁ S₂ => ?_,
        fun e₁ c₁ h hun hv S₁ => ?_, fun e₂ c₂ h hun hv S₂ => ?_⟩
      · obtain ⟨ρ', hle, H'⟩ := H.move (.both h₁ h₂ hb hv) (.step S₁) (.step S₂)
        exact ⟨ρ', hle, runRel H'⟩
      · obtain ⟨ρ', hle, H'⟩ := H.move (.left h hun hv) (.step S₁) .idle
        exact ⟨ρ', hle, runRel H'⟩
      · obtain ⟨ρ', hle, H'⟩ := H.move (.right h hun hv) .idle (.step S₂)
        exact ⟨ρ', hle, runRel H'⟩

end ChainRel

---------------------------
-- The runs of a chain   --
---------------------------

/-- The start world: empty stores, `Δ` paired with itself, no islands. -/
def World.start (Δ : ChanCtx) : World := ⟨∅, ∅, Chans.id Δ, []⟩
lemma World.Wf.start {i Δ} : (World.start Δ).Wf i := by
  have hε : ⊢ ((∅ : Store) ⧸ Δ) ⦂Env := ⟨IsHeap.nil, IsEarlierHeap.nil⟩
  exact World.WfAt.mk hε hε (Chans.Wf.id Δ) (fun _ h => by simp [World.start] at h)
    (fun _ h => by simp [World.start] at h) (fun _ h => by simp [World.start] at h)
    (fun _ h => by simp [World.start] at h)

lemma World.Over.start {Δ} : (World.start Δ).Over Δ := Chans.Over.id Δ

/-- **The init step** of two programs related at `i` gives a `Link` at `i`. -/
theorem LogEq.init {Δ i s t A} (h : LogEq Δ [] i s t A) (Ts : ⊢[Δ] s ⦂ A) {v₁ η₁ Δ₁ v₂ η₂ Δ₂} :
    (s, Δ) init⟹ (v₁, η₁, Δ₁) → (t, Δ) init⟹ (v₂, η₂, Δ₂) →
    ∃ W, Link Δ i A W v₁ v₂ ∧ W.ε₁.now = η₁ ∧ W.Δ₁ = Δ₁ ∧ W.ε₂.now = η₂ ∧ W.Δ₂ = Δ₂ := by
  intro I₁ I₂
  have hcl := InitStep.closedOver Ts I₁
  cases I₁ with | init E₁ =>
  cases I₂ with | init E₂ =>
  obtain ⟨u₁, u₂, W, E₁', E₂', X, V⟩ :=
    (h i le_rfl _ World.Wf.start World.Over.start [] [] .nil).elim
  rw [Subs.empty] at E₁' E₂'
  obtain ⟨rfl, h₁⟩ := Prod.mk.inj (Eval.determ E₁' E₁)
  obtain ⟨rfl, h₂⟩ := Prod.mk.inj (Eval.determ E₂' E₂)
  have hΔ₁ : W.Δ₁ = Δ₁ := congrArg Env.chans h₁
  exact ⟨W, ⟨X.wf, World.Over.mono World.Over.start X.toLe, hΔ₁ ▸ hcl, by rw [h₁], by rw [h₂],
      V⟩,
    by rw [h₁], hΔ₁, by rw [h₂], congrArg Env.chans h₂⟩

/-- **The init steps of a chain** give a chain of machines. -/
theorem LogEq.Plus.chainRel {Δ i s t A} : LogEq.Plus Δ [] i s t A →
    (⊢[Δ] s ⦂ A) → ∀ {c₁ c₂ : MVal × Heap × ChanCtx}, (s, Δ) init⟹ c₁ → (t, Δ) init⟹ c₂ →
      ∃ ρ, ChainRel Δ i A ρ c₁ c₂ := by
  intro h
  induction h with
  | single h =>
      intro Ts c₁ c₂ I₁ I₂
      obtain ⟨v₁, η₁, Δ₁⟩ := c₁
      obtain ⟨v₂, η₂, Δ₂⟩ := c₂
      obtain ⟨W, L, rfl, rfl, rfl, rfl⟩ := h.init Ts I₁ I₂
      exact ⟨_, .single L⟩
  | step h Tm _ ih =>
      intro Ts c₁ c₂ I₁ I₂
      obtain ⟨v₁, η₁, Δ₁⟩ := c₁
      obtain ⟨v, η, Δ', I⟩ := InitStep.productivity Tm
      obtain ⟨W, L, rfl, rfl, rfl, rfl⟩ := h.init Ts I₁ I
      obtain ⟨ρ, H⟩ := ih Tm I I₂
      exact ⟨_, .step L H⟩

/-- **The machines of a chain in lockstep**: after `n ≤ i` events of `Δ`, a chain at
`i - n` (an event of `Δ` is its own renaming). -/
theorem LogEq.Plus.lockstep {Δ i s t A} : LogEq.Plus Δ [] i s t A → ⊢[Δ] s ⦂ A →
    ∀ {τ : Events}, Events.Wf Δ τ → τ.length ≤ i →
    ∀ {c₁ c₂ : MVal × Heap × ChanCtx}, (s, Δ) [τ]⟹+ c₁ → (t, Δ) [τ]⟹+ c₂ →
      ∃ ρ, ChainRel Δ (i - τ.length) A ρ c₁ c₂ := by
  intro h Ts
  intro τ
  induction τ with
  | nil =>
      intro _ _ c₁ c₂ R₁ R₂
      cases R₁ with | init I₁ =>
      cases R₂ with | init I₂ =>
      exact h.chainRel Ts I₁ I₂
  | cons e τ ih =>
      intro hτ hlen c₁ c₂ R₁ R₂
      cases R₁ with | react R₁ _ S₁ =>
      cases R₂ with | react R₂ _ S₂ =>
      have he := hτ e (List.mem_cons_self ..)
      obtain ⟨ρ, H⟩ := ih (fun e' h => hτ e' (List.mem_cons_of_mem _ h)) (by simp at hlen; omega)
        R₁ R₂
      have hi : i - τ.length = (i - (e :: τ).length) + 1 := by simp at hlen ⊢; omega
      rw [hi] at H
      have ho := H.over
      obtain ⟨B, -, Te⟩ := id he
      obtain ⟨ρ', -, H'⟩ := H.move
        (.both (he.le ho.le₁) (he.le ho.le₂) (ho.bij _ he.chan_mem) (.refl Te ho.bij))
        (.step S₁) (.step S₂)
      exact ⟨ρ', H'⟩

/-- **Adequacy as the game**: `i` steps, under a renaming that is the identity on `Δ`. -/
theorem LogEq.Plus.runRel {Δ i s t A} (h : LogEq.Plus Δ [] i s t A) (Ts : ⊢[Δ] s ⦂ A)
    {c₁ c₂ : MVal × Heap × ChanCtx} : (s, Δ) init⟹ c₁ → (t, Δ) init⟹ c₂ →
    ∃ ρ, (ChanRen.id Δ).Le ρ ∧ RunRel i A ρ c₁ c₂ := by
  intro I₁ I₂
  obtain ⟨ρ, H⟩ := h.chainRel Ts I₁ I₂
  exact ⟨ρ, H.over.id_le, H.runRel⟩

---------------
-- Adequacy  --
---------------

/-- **Adequacy.** Programs related by a chain at `i` show the same after at most `i` events
of `Δ`, up to the names of allocated channels. -/
theorem LogEq.Plus.adequacy {Δ i s t A} (h : LogEq.Plus Δ [] i s t A) (Ts : ⊢[Δ] s ⦂ A)
    {τ : Events} (hτ : Events.Wf Δ τ) (hlen : τ.length ≤ i) {r₁ r₂ : Term × ChanCtx} :
    (s, Δ) [τ]⤳ r₁ → (t, Δ) [τ]⤳ r₂ → ObsEqν Δ A r₁ r₂ := by
  intro R₁ R₂
  cases R₁ with | reacts S₁ =>
  cases R₂ with | reacts S₂ =>
  obtain ⟨ρ, H⟩ := h.lockstep Ts hτ hlen S₁ S₂
  exact ⟨ρ, H.over.id_le, H.wf, H.obsEq⟩

---------------
-- Soundness --
---------------

/-- **Soundness for observations.** Closed programs the theory equates show the same after
any events, up to the names of allocated channels. -/
theorem EqJ.sound_obs {Δ s t A} (hst : ⊢[Δ] s = t ⦂ A) {τ} (hτ : Events.Wf Δ τ)
    {r₁ r₂ : Term × ChanCtx} : (s, Δ) [τ]⤳ r₁ → (t, Δ) [τ]⤳ r₂ → ObsEqν Δ A r₁ r₂ :=
  LogEq.Plus.adequacy (hst.logEq Ctx.Closed.nil τ.length) hst.presupposition.1 hτ le_rfl

/-- At a value type equated programs give equal results (a sanity check). -/
theorem EqJ.sound_value {Δ s t A} (hst : ⊢[Δ] s = t ⦂ A) (hA : A.IsValueType) {τ} (hτ : Events.Wf Δ τ)
    {r₁ r₂ : Term × ChanCtx} : (s, Δ) [τ]⤳ r₁ → (t, Δ) [τ]⤳ r₂ → r₁.1 = r₂.1 :=
  fun R₁ R₂ => (EqJ.sound_obs hst hτ R₁ R₂).eq hA

/-- A *closed* equation may be plugged (`Term.inst`) into any well-typed term. -/
theorem EqJ.congr_inst {Δ A s t} : ⊢[Δ] s = t ⦂ A →
    ∀ {k : Term} {Γ₁ Γ₂ : Ctx} {G : Typ}, ((Γ₁ ++ A :: Γ₂) ⊢[Δ] k ⦂ G) →
      ((Γ₁ ++ Γ₂) ⊢[Δ] k.inst Γ₁.length s = k.inst Γ₁.length t ⦂ G) := by
  intro hst
  obtain ⟨Ts, Tt⟩ := hst.presupposition
  have hs : s.Closed := Ts.closedAt
  have ht : t.Closed := Tt.closedAt
  have Ts' : ∀ {Γ : Ctx}, Γ ⊢[Δ] s ⦂ A := fun {Γ} => by simpa using Ts.weaken (Γ' := Γ)
  intro k
  induction k with
  | unit => intro Γ₁ Γ₂ G T; cases T; exact .refl .unit
  | never => intro Γ₁ Γ₂ G T; cases T with | never W => exact .refl (.never W)
  | chan => intro Γ₁ Γ₂ G T; cases T with | chan M => exact .refl (.chan M)
  | loc => intro Γ₁ Γ₂ G T; cases T with | loc M => exact absurd M (by simp)
  | newchan => intro Γ₁ Γ₂ G T; cases T with | newchan W => exact .refl (.newchan W)
  | cons _ _ ih =>
      intro Γ₁ Γ₂ G T
      cases T with | cons W T' => exact .cons W (ih T')
  | var x =>
      intro Γ₁ Γ₂ G T
      by_cases h : x = Γ₁.length
      · subst h
        cases T with | var L =>
        rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero] at L
        cases L
        simpa [Term.inst] using EqJ.weaken (Γ' := Γ₁ ++ Γ₂) hst
      · have he : (Term.var x).inst Γ₁.length t = (Term.var x).inst Γ₁.length s := by
          simp [Term.inst, h]
        rw [he]
        exact .refl (HasType.inst T Ts')
  | lam b ih =>
      intro Γ₁ Γ₂ G T
      cases T with | lam W T' =>
      simp only [Term.inst, hs.shift, ht.shift]
      exact .lam W (ih (Γ₁ := _ :: Γ₁) T')
  | fix b ih =>
      intro Γ₁ Γ₂ G T
      cases T with | fix W T' =>
      simp only [Term.inst, hs.shift, ht.shift]
      exact .fix W (ih (Γ₁ := _ :: Γ₁) T')
  | case t₀ b₁ b₂ ih₀ ih₁ ih₂ =>
      intro Γ₁ Γ₂ G T
      cases T with | case W₁ W₂ T₀ T₁ T₂ =>
      simp only [Term.inst, hs.shift, ht.shift]
      exact .case W₁ W₂ (ih₀ T₀) (ih₁ (Γ₁ := _ :: Γ₁) T₁) (ih₂ (Γ₁ := _ :: Γ₁) T₂)
  | recur F B b₁ b₂ ih₁ ih₂ =>
      intro Γ₁ Γ₂ G T
      cases T with | recur W₁ W₂ T₁ T₂ =>
      simp only [Term.inst, hs.shift, ht.shift]
      exact .recur W₁ W₂ (ih₁ (Γ₁ := _ :: Γ₁) T₁) (ih₂ T₂)
  | delay b ih =>
      intro Γ₁ Γ₂ G T
      cases T with | delay T' =>
      exact .delay (ih T')
  | in1 _ ih => intro Γ₁ Γ₂ G T; cases T with | in1 W T' => exact .in1 W (ih T')
  | in2 _ ih => intro Γ₁ Γ₂ G T; cases T with | in2 W T' => exact .in2 W (ih T')
  | pr1 _ ih => intro Γ₁ Γ₂ G T; cases T with | pr1 T' => exact .pr1 (ih T')
  | pr2 _ ih => intro Γ₁ Γ₂ G T; cases T with | pr2 T' => exact .pr2 (ih T')
  | wait _ ih => intro Γ₁ Γ₂ G T; cases T with | wait T' => exact .wait (ih T')
  | head _ ih => intro Γ₁ Γ₂ G T; cases T with | head T' => exact .head (ih T')
  | tail _ ih => intro Γ₁ Γ₂ G T; cases T with | tail T' => exact .tail (ih T')
  | watch _ ih => intro Γ₁ Γ₂ G T; cases T with | watch T' => exact .watch (ih T')
  | pair _ _ ih₁ ih₂ =>
      intro Γ₁ Γ₂ G T
      cases T with | pair T₁ T₂ => exact .pair (ih₁ T₁) (ih₂ T₂)
  | app _ _ ih₁ ih₂ =>
      intro Γ₁ Γ₂ G T
      cases T with | app T₁ T₂ => exact .app (ih₁ T₁) (ih₂ T₂)
  | appA _ _ ih₁ ih₂ =>
      intro Γ₁ Γ₂ G T
      cases T with | appA T₁ T₂ => exact .appA (ih₁ T₁) (ih₂ T₂)
  | appE _ _ ih₁ ih₂ =>
      intro Γ₁ Γ₂ G T
      cases T with | appE T₁ T₂ => exact .appE (ih₁ T₁) (ih₂ T₂)
  | sig _ _ _ ih₁ ih₂ =>
      intro Γ₁ Γ₂ G T
      cases T with | sig T₁ T₂ => exact .sig_eq (ih₁ T₁) (ih₂ T₂)
  | select _ _ ih₁ ih₂ =>
      intro Γ₁ Γ₂ G T
      cases T with
      | select W₁ W₂ T₁ T₂ => exact .select W₁ W₂ (ih₁ T₁) (ih₂ T₂)

/-- **A closed equation in a context** with one hole. -/
theorem EqJ.plug {Δ s t A} (hst : ⊢[Δ] s = t ⦂ A) {k G} : [A] ⊢[Δ] k ⦂ G →
    ⊢[Δ] k.sub s = k.sub t ⦂ G := by
  intro Tk
  obtain ⟨Ts, Tt⟩ := hst.presupposition
  have h : ⊢[Δ] k.inst 0 s = k.inst 0 t ⦂ G := EqJ.congr_inst hst (Γ₁ := []) (Γ₂ := []) Tk
  have hk : k.ClosedAt 1 := Tk.closedAt
  have e₁ : k.inst 0 s = k.sub s := Term.inst_eq_subs Ts.closedAt hk
  have e₂ : k.inst 0 t = k.sub t := Term.inst_eq_subs Tt.closedAt hk
  rw [e₁, e₂] at h
  exact h

/-- **Soundness for substitution.** No program with a free variable tells the two sides of a
closed equation apart when they are substituted for it, after any events. -/
theorem EqJ.sound_sub {Δ s t A} (hst : ⊢[Δ] s = t ⦂ A) {k G} (Tk : [A] ⊢[Δ] k ⦂ G) {τ}
    (hτ : Events.Wf Δ τ) {r₁ r₂ : Term × ChanCtx} :
    (k.sub s, Δ) [τ]⤳ r₁ → (k.sub t, Δ) [τ]⤳ r₂ → ObsEqν Δ G r₁ r₂ :=
  EqJ.sound_obs (EqJ.plug hst Tk) hτ

/-- **Soundness for contextual equivalence.** No closed program with a hole tells the two sides
of an equation apart, after any events; the context may bind the equation's variables. -/
theorem EqJ.sound_ctx {Δ Γ s t A} (hst : Γ ⊢[Δ] s = t ⦂ A) {C G}
    (TC : ⊢[Δ] C ⦂ (Γ ⊢ A) ⇾ ([] ⊢ G)) {τ} (hτ : Events.Wf Δ τ) {r₁ r₂ : Term × ChanCtx} :
    (C.plug s, Δ) [τ]⤳ r₁ → (C.plug t, Δ) [τ]⤳ r₂ → ObsEqν Δ G r₁ r₂ :=
  EqJ.sound_obs (EqJ.plug_ctx hst TC) hτ

/-- **Soundness as the game.** Closed programs the theory equates win the game for any number
of steps, also against events on (or mentioning) allocated channels. -/
theorem EqJ.sound_run {Δ s t A} (hst : ⊢[Δ] s = t ⦂ A) (n : Nat) {c₁ c₂ : MVal × Heap × ChanCtx} :
    (s, Δ) init⟹ c₁ → (t, Δ) init⟹ c₂ → ∃ ρ, (ChanRen.id Δ).Le ρ ∧ RunRel n A ρ c₁ c₂ :=
  fun I₁ I₂ => LogEq.Plus.runRel (hst.logEq Ctx.Closed.nil n) hst.presupposition.1 I₁ I₂

/-- **Soundness for substitution as the game.** -/
theorem EqJ.sound_sub_run {Δ s t A} (hst : ⊢[Δ] s = t ⦂ A) {k G} (Tk : [A] ⊢[Δ] k ⦂ G) (n : Nat)
    {c₁ c₂ : MVal × Heap × ChanCtx} : (k.sub s, Δ) init⟹ c₁ → (k.sub t, Δ) init⟹ c₂ →
    ∃ ρ, (ChanRen.id Δ).Le ρ ∧ RunRel n G ρ c₁ c₂ :=
  fun I₁ I₂ => EqJ.sound_run (EqJ.plug hst Tk) n I₁ I₂

/-- **Contextual equivalence as the game.** -/
theorem EqJ.sound_ctx_run {Δ Γ s t A} (hst : Γ ⊢[Δ] s = t ⦂ A) {C G}
    (TC : ⊢[Δ] C ⦂ (Γ ⊢ A) ⇾ ([] ⊢ G)) (n : Nat) {c₁ c₂ : MVal × Heap × ChanCtx} :
    (C.plug s, Δ) init⟹ c₁ → (C.plug t, Δ) init⟹ c₂ →
    ∃ ρ, (ChanRen.id Δ).Le ρ ∧ RunRel n G ρ c₁ c₂ :=
  fun I₁ I₂ => EqJ.sound_run (EqJ.plug_ctx hst TC) n I₁ I₂

end Equality
