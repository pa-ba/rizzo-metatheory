import Rizzo.Util.Reflect

/-!
Proof by reflection for whole machine runs (init step, updates, reactive
steps) via the evaluators of `Rizzo/Util/Reflect.lean`, so a run is checked
by `rfl`. `runF` accepts only events carrying `unit` on a channel of type `𝟭`.
The channels a run shows and strategies of the environment are checked here too.
-/

open Term

namespace Reflect

-----------------------------------
-- Tails of advanced signals     --
-----------------------------------

/-- `Heap.tailOf` by structural recursion on the entries, for the kernel. -/
def tailOfL : List (Σ _ : Loc, Sig) → Loc → MVal
  | [], l => MVal.tail l
  | ⟨k, s⟩ :: η', l =>
    if k = l then
      match s.tail.val with
      | .tail (.loc l') => tailOfL η' l'
      | _ => MVal.tail l
    else tailOfL η' l

theorem tailOf_eq (η : Heap) (l : Loc) : η.tailOf l = tailOfL η.entries l := by
  obtain ⟨es, N⟩ := η
  induction es generalizing l with
  | nil =>
    rw [Heap.tailOf_not_tail (fun s l' hs => by simp [AList.lookup] at hs)]
    rfl
  | cons e es ih =>
    obtain ⟨k, s⟩ := e
    have N' := List.nodupKeys_of_nodupKeys_cons N
    by_cases hk : k = l
    · subst hk
      have hs : AList.lookup k ⟪⟨k, s⟩ :: es, N⟫ = some s := by simp [AList.lookup]
      have hb : Heap.below ⟪⟨k, s⟩ :: es, N⟫ k = ⟪es, N'⟫ := by
        rw [AList.ext_iff]; exact afterLoc_cons_self
      rw [tailOfL, ite_eq_left rfl]
      split
      · rename_i l' ht
        rw [Heap.tailOf_tail hs (Subtype.ext ht), hb]
        exact ih l' N'
      · rename_i hn
        rw [Heap.tailOf_not_tail]
        intro s' l' hs' ht
        rw [hs, Option.some.injEq] at hs'
        subst hs'
        exact hn l' (congrArg Subtype.val ht)
    · have hl : AList.lookup l ⟪⟨k, s⟩ :: es, N⟫ = AList.lookup l ⟪es, N'⟫ :=
        List.dlookup_cons_ne es ⟨k, s⟩ (fun h => hk h.symm)
      have hb : Heap.below ⟪⟨k, s⟩ :: es, N⟫ l = Heap.below ⟪es, N'⟫ l := by
        rw [AList.ext_iff]; exact afterLoc_cons_ne hk
      rw [tailOfL, ite_eq_right hk, Heap.tailOf_congr hl hb]
      exact ih l N'

/-- `Sig.tickAt`, with `tailOfL` in place of `Heap.tailOf`. -/
def tickAtL (s : Sig) (η : Heap) (l : Loc) : Sig :=
  { s with ticked := true, tail := tailOfL η.entries l }

theorem tickAt_eq (s : Sig) (η : Heap) (l : Loc) : s.tickAt η l = tickAtL s η l := by
  simp only [Sig.tickAt, tickAtL, tailOf_eq]

-----------------------------------
-- Updates                       --
-----------------------------------

/-- One update step: process the last signal of the earlier heap. -/
def updateF (fuel : Nat) (e : Event) : Env → Option Env
  | ⟨⟨ηN, ηE, D⟩, Δ⟩ =>
    match ηE.entries.getLast? with
    | none => none
    | some ⟨l, s⟩ =>
      if s.tail.ticked ηN e.chan then
        match advF fuel s.tail e ⟨⟨ηN, ηE, D⟩, Δ⟩ with
        | some (⟨.loc l', _⟩, ⟨⟨ηN', _, _⟩, Δ'⟩) =>
          match ηN'.lookup l' with
          | some s' => put ηN' ηE.dropLast l (tickAtL s' ηN' l') Δ'
          | none => none
        | _ => none
      else put ηN ηE.dropLast l ⟨s.type, s.head, false, s.tail⟩ Δ
where
  /-- The store `η` with `l ↦ s` added, beside `ηE`. -/
  put (η ηE : Heap) (l : Loc) (s : Sig) (Δ : ChanCtx) : Option Env :=
    if h : l ∈ η.keys then none else
    if hD : AList.disjointB (η.cons l s (fun hm => h (AList.mem_keys.mpr hm))) ηE = true then
      some ⟨⟨η.cons l s (fun hm => h (AList.mem_keys.mpr hm)), ηE, AList.disjointB_sound hD⟩, Δ⟩
    else none

theorem updateF.put_some {η ηE l s Δ ε'} : updateF.put η ηE l s Δ = some ε' →
    ∃ p D, ε' = ⟨⟨η.cons l s p, ηE, D⟩, Δ⟩ := by
  intro h
  simp only [updateF.put] at h
  split at h
  next => simp at h
  next =>
    split at h
    next => simp only [Option.some.injEq] at h; exact ⟨_, _, h.symm⟩
    next => simp at h

/-- `Update.skip` for a heap given as a last entry and the rest. -/
theorem Update.skip_of {Δ : ChanCtx} {e : Event} {ηN ηE ηE' : Heap} {l : Loc} {s : Sig}
    {p : l ∉ ηE'} {D : ηN.Disjoint ηE} {p' : l ∉ ηN}
    {D' : (ηN.cons l ⟨s.type, s.head, false, s.tail⟩ p').Disjoint ηE'} :
    ηE = ηE'.concat l s p → ¬ s.tail.ticked ηN e.chan →
    Update (ηN ✓[D] ηE ⧸ Δ) e (ηN.cons l ⟨s.type, s.head, false, s.tail⟩ p' ✓[D'] ηE' ⧸ Δ) := by
  intro hE ht
  subst hE
  obtain ⟨A, hd, b, tl⟩ := s
  exact Update.skip ht

/-- `Update.adv` for a heap given as a last entry and the rest, and any
signal equal to the one the rule stores. -/
theorem Update.adv_of {Δ Δ' : ChanCtx} {e : Event} {ηN ηN' ηE ηE' : Heap} {l l' : Loc}
    {s s' s'' : Sig} {p : l ∉ ηE'} {D : ηN.Disjoint ηE} {D' : ηN'.Disjoint ηE} {p' : l ∉ ηN'}
    {D'' : (ηN'.cons l s'' p').Disjoint ηE'} {h : IsMValue (loc l')} :
    ηE = ηE'.concat l s p → s.tail.ticked ηN e.chan →
    (s.tail, ηN ✓[D] ηE ⧸ Δ) [e]⇘ (⟨loc l', h⟩, ηN' ✓[D'] ηE ⧸ Δ') → s' ∈ ηN'.lookup l' →
    s'' = s'.tickAt ηN' l' →
    Update (ηN ✓[D] ηE ⧸ Δ) e (ηN'.cons l s'' p' ✓[D''] ηE' ⧸ Δ') := by
  intro hE ht R hs hs''
  subst hE hs''
  exact Update.adv ht R hs

/-- `Update.adv` with the stored signal computed by `tickAtL`, for the kernel. -/
theorem Update.adv_L {Δ Δ' : ChanCtx} {e : Event} {ηN ηN' ηE : Heap} {l l' : Loc}
    {s s' : Sig} {p : l ∉ ηE} {D : ηN.Disjoint (ηE.concat l s p)}
    {D' : ηN'.Disjoint (ηE.concat l s p)} {p' : l ∉ ηN'}
    {D'' : (ηN'.cons l (tickAtL s' ηN' l') p').Disjoint ηE} :
    s.tail.ticked ηN e.chan →
    (s.tail, ηN ✓[D] ηE.concat l s p ⧸ Δ) [e]⇘ (.loc l', ηN' ✓[D'] ηE.concat l s p ⧸ Δ') →
    s' ∈ ηN'.lookup l' →
    Update (ηN ✓[D] ηE.concat l s p ⧸ Δ) e (ηN'.cons l (tickAtL s' ηN' l') p' ✓[D''] ηE ⧸ Δ') :=
  fun ht R hs => Update.adv_of rfl ht R hs (tickAt_eq s' ηN' l').symm

theorem updateF_sound {fuel e ε ε'} : updateF fuel e ε = some ε' → ε [e]⇒ ε' := by
  obtain ⟨⟨ηN, ηE, D⟩, Δ⟩ := ε
  intro h
  simp only [updateF] at h
  split at h
  next => simp at h
  next l s hlast =>
    obtain ⟨p, hE⟩ := AList.dropLast_concat hlast
    split at h
    next htick =>
      split at h
      next l' _ ηN' ηE₂ _ Δ' hadv =>
        split at h
        next s' hs' =>
          obtain ⟨_, _, rfl⟩ := updateF.put_some h
          have R := advF_sound _ _ _ _ _ _ hadv
          have hE₂ : ηE₂ = ηE := (Adv.incr R).store.earlier.symm
          subst hE₂
          exact Update.adv_of hE htick R hs' (tickAt_eq s' ηN' l').symm
        next => simp at h
      next => simp at h
    next htick =>
      obtain ⟨_, _, rfl⟩ := updateF.put_some h
      exact Update.skip_of hE htick

/-- The updates run to the end, processing at most `n` signals. -/
def updatesF (fuel : Nat) (e : Event) : Nat → Env → Option Env
  | 0, _ => none
  | n + 1, ε =>
    if ε.earlier.entries.isEmpty then some ε else
    match updateF fuel e ε with
    | some ε' => updatesF fuel e n ε'
    | none => none

theorem updatesF_sound {fuel e} : ∀ {n ε ε'}, updatesF fuel e n ε = some ε' → ε [e]⇒* ε'
  | 0, _, _, h => by simp [updatesF] at h
  | n + 1, ε, ε', h => by
    simp only [updatesF] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; exact Updates.nil
    · split at h
      · rename_i ε'' h''
        exact Updates.cons (updateF_sound h'') (updatesF_sound h)
      · simp at h

-----------------------------------
-- Steps                         --
-----------------------------------

/-- The init step. -/
def initF (fuel : Nat) (t : Term) (Δ : ChanCtx) : Option (MVal × Heap × ChanCtx) :=
  match evalF fuel t (∅ ⧸ Δ) with
  | some (v, ⟨⟨η, ηE, _⟩, Δ'⟩) => if ηE.entries.isEmpty then some (v, η, Δ') else none
  | none => none

theorem initF_sound {fuel t Δ r} : initF fuel t Δ = some r → (t, Δ) init⟹ r := by
  intro h
  simp only [initF] at h
  split at h
  · rename_i v η ηE D Δ' hev
    split at h
    · rename_i hE
      simp only [Option.some.injEq] at h
      subst h
      have hE' : ηE = ∅ := by
        rw [AList.ext_iff]; simpa using hE
      subst hE'
      exact InitStep.init (evalF_sound _ _ _ _ _ hev)
    · simp at h
  · simp at h

/-- A reactive step. -/
def reactF (fuel : Nat) (e : Event) : MVal × Heap × ChanCtx → Option (MVal × Heap × ChanCtx)
  | (v, η, Δ) =>
    match updatesF fuel e (η.entries.length + 1)
        ⟨⟨∅, η, by simp [AList.Disjoint]⟩, Δ⟩ with
    | some ⟨⟨η', ηE, _⟩, Δ'⟩ => if ηE.entries.isEmpty then some (v, η', Δ') else none
    | none => none

theorem reactF_sound {fuel e p r} : reactF fuel e p = some r → p [e]⟹ r := by
  obtain ⟨v, η, Δ⟩ := p
  intro h
  simp only [reactF] at h
  split at h
  · rename_i η' ηE D Δ' hup
    split at h
    · rename_i hE
      simp only [Option.some.injEq] at h
      subst h
      have hE' : ηE = ∅ := by
        rw [AList.ext_iff]; simpa using hE
      subst hE'
      exact ReactStep.react (updatesF_sound hup)
    · simp at h
  · simp at h

/-- The events `runF` accepts: `unit` on a channel of type `𝟭`. -/
def unitEvent (Δ : ChanCtx) (e : Event) : Bool :=
  Δ.lookup e.chan == some 𝟭 && e.val == Term.unit

theorem unitEvent_sound {Δ e} : unitEvent Δ e = true → ⊢[Δ] e ⦂Event := by
  intro h
  simp only [unitEvent, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h
  exact ⟨𝟭, h1, by rw [h2]; exact HasType.unit⟩

/-- A run on the events `τ` (newest first). -/
def runF (fuel : Nat) (t : Term) (Δ : ChanCtx) : Events → Option (MVal × Heap × ChanCtx)
  | [] => initF fuel t Δ
  | e :: τ =>
    match runF fuel t Δ τ with
    | some p => if unitEvent p.2.2 e then reactF fuel e p else none
    | none => none

theorem runF_sound {fuel t Δ} : ∀ {τ r}, runF fuel t Δ τ = some r → (t, Δ) [τ]⟹+ r
  | [], r, h => Steps.init (initF_sound h)
  | e :: τ, r, h => by
    simp only [runF] at h
    split at h
    · rename_i p hp
      split at h
      · rename_i hev
        obtain ⟨v, η, Δ'⟩ := p
        exact Steps.react (runF_sound hp) (unitEvent_sound hev) (reactF_sound h)
      · simp at h
    · simp at h

/-- What a run shows: the result with the heap substituted in. -/
def reactsF (fuel : Nat) (t : Term) (Δ : ChanCtx) (τ : Events) : Option (Term × ChanCtx) :=
  (runF fuel t Δ τ).map fun (v, η, Δ') => (locListSub v.val η.entries, Δ')

theorem reactsF_sound {fuel t Δ τ r} : reactsF fuel t Δ τ = some r → (t, Δ) [τ]⤳ r := by
  intro h
  simp only [reactsF, Option.map_eq_some_iff] at h
  obtain ⟨⟨v, η, Δ'⟩, hrun, rfl⟩ := h
  rw [← heapSub_eq_locListSub]
  exact Reacts.reacts (runF_sound hrun)

/-- The head of what a run shows, when it shows a signal. -/
def runHeadF (fuel : Nat) (t : Term) (Δ : ChanCtx) (τ : Events) : Option Term :=
  match reactsF fuel t Δ τ with
  | some (.sig _ h _, _) => some h
  | _ => none

theorem runHeadF_sound {fuel t Δ τ h} :
    runHeadF fuel t Δ τ = some h → ∃ B tl Δ', (t, Δ) [τ]⤳ (Term.sig B h tl, Δ') := by
  intro H
  simp only [runHeadF] at H
  split at H
  · rename_i B h' tl Δ' hr
    simp only [Option.some.injEq] at H
    subst H
    exact ⟨B, tl, Δ', reactsF_sound hr⟩
  · simp at H

end Reflect

-----------------------------------
-- The channels a result shows   --
-----------------------------------

/-- The channels of a tuple, each on its own or at a signal's head, left to right. -/
def Term.chansShown : Term → List Chan
  | pair a b => a.chansShown ++ b.chansShown
  | sig _ h _ => h.chansShown
  | chan κ => [κ]
  | _ => []

/-- Which channels of a list are the same: each is replaced by the index of its first occurrence. -/
def chanPattern (l : List Chan) : List Nat := l.map fun κ => l.idxOf κ

/-- A one-to-one renaming keeps the pattern. -/
theorem chanPattern_eq {ρ : Chan → Chan → Prop} (hf : ∀ ⦃a b b' : Chan⦄, ρ a b → ρ a b' → b = b')
    (hi : ∀ ⦃a a' b : Chan⦄, ρ a b → ρ a' b → a = a') {l₁ l₂ : List Chan} :
    List.Forall₂ ρ l₁ l₂ → chanPattern l₁ = chanPattern l₂ := by
  intro h
  -- related channels first occur at the same position
  have idx : ∀ {a b : Chan}, ρ a b → l₁.idxOf a = l₂.idxOf b := by
    intro a b hab
    induction h with
    | nil => rfl
    | @cons x y xs ys hxy _ ih =>
        have e : (x == a) = (y == b) := by
          rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
          exact ⟨fun e => hf (e ▸ hxy) hab, fun e => hi hxy (e ▸ hab)⟩
        simp only [List.idxOf_cons, e, ih]
  have map : ∀ {m₁ m₂ : List Chan}, List.Forall₂ ρ m₁ m₂ →
      (m₁.map fun κ => l₁.idxOf κ) = m₂.map fun κ => l₂.idxOf κ := by
    intro m₁ m₂ hm
    induction hm with
    | nil => rfl
    | cons hab _ ih => simp only [List.map_cons, idx hab, ih]
  exact map h

namespace Reflect

/-- The pattern of the channels that a run shows. -/
def shownF (fuel : Nat) (t : Term) (Δ : ChanCtx) (τ : Events) : Option (List Nat) :=
  (reactsF fuel t Δ τ).map fun r => chanPattern r.1.chansShown

end Reflect

-----------------------------------
-- The pairs known of a renaming  --
-----------------------------------

/-- Whether a list of pairs of channels is one to one. -/
def oneToOneB (P : List (Chan × Chan)) : Bool :=
  P.all fun p => P.all fun q => (p.1 == q.1) == (p.2 == q.2)

/-- The pairs of a one-to-one renaming are one to one. -/
theorem oneToOneB_of {ρ : Chan → Chan → Prop} (hf : ∀ ⦃a b b' : Chan⦄, ρ a b → ρ a b' → b = b')
    (hi : ∀ ⦃a a' b : Chan⦄, ρ a b → ρ a' b → a = a') {P : List (Chan × Chan)} :
    (∀ p ∈ P, ρ p.1 p.2) → oneToOneB P = true := by
  intro hP
  simp only [oneToOneB, List.all_eq_true]
  intro p hp q hq
  rw [beq_iff_eq, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact ⟨fun e => hf (e ▸ hP p hp) (hP q hq), fun e => hi (hP p hp) (e ▸ hP q hq)⟩

/-- The pairs known at a game state: `P` and the shown channels zipped; `none` if these
cannot be one to one, so no renaming containing `P` relates the two machines. -/
def knownF (P : List (Chan × Chan)) (c₁ c₂ : MVal × Heap × ChanCtx) :
    Option (List (Chan × Chan)) :=
  let l₁ := (locListSub c₁.1.val c₁.2.1.entries).chansShown
  let l₂ := (locListSub c₂.1.val c₂.2.1.entries).chansShown
  if l₁.length == l₂.length && oneToOneB (l₁.zip l₂ ++ P) then some (l₁.zip l₂ ++ P) else none

/-- Whether the environment may send the channel `d` on `κ`. -/
def chanChan (Δ : ChanCtx) (κ d : Chan) : Bool :=
  match Δ.lookup d with
  | some B => Δ.lookup κ == some (Typ.chan B)
  | none => false

/-- The channel `d` on such a channel is an event of the machine. -/
theorem chanChan_wf {Δ κ d} : chanChan Δ κ d = true → ⊢[Δ] (κ ↦ Term.chan d) ⦂Event := by
  intro h
  simp only [chanChan] at h
  split at h
  · rename_i B hd
    exact ⟨Typ.chan B, by simpa using h, .chan hd⟩
  · simp at h

-----------------------------------
-- Strategies of the environment --
-----------------------------------

/-- A strategy of the environment in the game of `RunRel`. -/
inductive Strategy : Type where
  /-- What the two machines show cannot be paired one to one. -/
  | stop : Strategy
  /-- An event for both machines on related channels, carrying `unit` or the paired `d₁`, `d₂`. -/
  | move (κ₁ κ₂ : Chan) (sent : Option (Chan × Chan)) (next : Strategy) : Strategy
  /-- An event on the left machine's `κ` alone if `κ` is unpaired; `paired κ'` if paired with `κ'`. -/
  | left (κ : Chan) (alone : Strategy) (paired : Chan → Strategy) : Strategy
  /-- The same for a channel `κ` of the right machine. -/
  | right (κ : Chan) (alone : Strategy) (paired : Chan → Strategy) : Strategy

/-- An event for both machines that carries `unit`. -/
abbrev Strategy.both (κ₁ κ₂ : Chan) (next : Strategy) : Strategy := .move κ₁ κ₂ none next

/-- An event for both machines that carries the channels `d₁` and `d₂`. -/
abbrev Strategy.send (κ₁ κ₂ d₁ d₂ : Chan) (next : Strategy) : Strategy :=
  .move κ₁ κ₂ (some (d₁, d₂)) next

/-- The values that the two events of a move carry. -/
def Strategy.sentVal : Option (Chan × Chan) → Term × Term
  | none => (Term.unit, Term.unit)
  | some (d₁, d₂) => (Term.chan d₁, Term.chan d₂)

/-- The two events of a move are well-typed, and the channels sent are known to be paired. -/
def Strategy.moveOk (P : List (Chan × Chan)) (Δ₁ Δ₂ : ChanCtx) (a b : Chan) :
    Option (Chan × Chan) → Bool
  | none => Reflect.unitEvent Δ₁ (a ↦ Term.unit) && Reflect.unitEvent Δ₂ (b ↦ Term.unit)
  | some (d₁, d₂) => P.contains (d₁, d₂) && chanChan Δ₁ a d₁ && chanChan Δ₂ b d₂

/-- Every path of the strategy, within `n` moves, ends where no renaming extending `P`
relates the machines; at a renaming question every eligible channel is tried. -/
def Strategy.wins (fuel : Nat) :
    Strategy → Nat → List (Chan × Chan) → MVal × Heap × ChanCtx → MVal × Heap × ChanCtx → Bool
  | .stop, _, P, c₁, c₂ => (knownF P c₁ c₂).isNone
  | .move a b d σ, n, P, c₁, c₂ =>
    match knownF P c₁ c₂ with
    | none => true
    | some P' =>
      match n with
      | 0 => false
      | m + 1 =>
        P'.contains (a, b) && Strategy.moveOk P' c₁.2.2 c₂.2.2 a b d &&
        match Reflect.reactF fuel (a ↦ (Strategy.sentVal d).1) c₁,
            Reflect.reactF fuel (b ↦ (Strategy.sentVal d).2) c₂ with
        | some c₁', some c₂' => σ.wins fuel m P' c₁' c₂'
        | _, _ => false
  | .left a σ σs, n, P, c₁, c₂ =>
    match knownF P c₁ c₂ with
    | none => true
    | some P' =>
      (match n with
        | 0 => false
        | m + 1 =>
          Reflect.unitEvent c₁.2.2 (a ↦ Term.unit) &&
          match Reflect.reactF fuel (a ↦ Term.unit) c₁ with
          | some c₁' => σ.wins fuel m P' c₁' c₂
          | none => false) &&
      c₂.2.2.keys.all fun b =>
        c₁.2.2.lookup a != c₂.2.2.lookup b || !oneToOneB ((a, b) :: P') ||
          (σs b).wins fuel n ((a, b) :: P') c₁ c₂
  | .right b σ σs, n, P, c₁, c₂ =>
    match knownF P c₁ c₂ with
    | none => true
    | some P' =>
      (match n with
        | 0 => false
        | m + 1 =>
          Reflect.unitEvent c₂.2.2 (b ↦ Term.unit) &&
          match Reflect.reactF fuel (b ↦ Term.unit) c₂ with
          | some c₂' => σ.wins fuel m P' c₁ c₂'
          | none => false) &&
      c₁.2.2.keys.all fun a =>
        c₁.2.2.lookup a != c₂.2.2.lookup b || !oneToOneB ((a, b) :: P') ||
          (σs a).wins fuel n ((a, b) :: P') c₁ c₂

namespace Reflect

/-- A strategy checked from the init steps of two programs, each channel of `Δ` paired with itself. -/
def gameF (fuel : Nat) (σ : Strategy) (n : Nat) (t₁ t₂ : Term) (Δ : ChanCtx) : Bool :=
  match initF fuel t₁ Δ, initF fuel t₂ Δ with
  | some c₁, some c₂ => σ.wins fuel n (Δ.keys.map fun κ => (κ, κ)) c₁ c₂
  | _, _ => false

end Reflect
