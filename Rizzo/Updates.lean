import Rizzo.Clocks
import Rizzo.Deterministic

/-!
How one reactive step processes the signals of the earlier heap: each update step moves
the oldest signal to the now heap, either unchanged (flag cleared) or advanced
(`Sig.tickAt`). A stored tail `tail b` behaves like every tail it reaches through such
references (`Heap.Reaches`). `RTick` packages a partial reaction to an event, for
clients that line up their own construction with one Rizzo update step.
-/

/-- Every update step processes the oldest signal of the earlier heap. -/
lemma Update.source (R : ε [e]⇒ ε') :
    ∃ ηN ηE l s p D Δ, ε = (ηN ✓[D] ηE.concat l s p ⧸ Δ) ∧ ε'.earlier = ηE ∧ l ∈ ε'.now := by
  cases R with
  | skip | adv => exact ⟨_, _, _, _, _, _, _, rfl, rfl, mem_now_of_lookup (by apply AList.lookup_cons; assumption)⟩

/-- A signal that leaves the earlier heap during a sequence of update steps is processed by
one of them. -/
theorem Updates.find {ε₀ ε₁ : Env} (U : ε₀ [e]⇒* ε₁) (h₀ : L ∈ ε₀.earlier) (h₁ : L ∉ ε₁.earlier) :
    ∃ ηN ηE : Heap, ∃ s p D Δ ε₂, ε₀ [e]⇒* (ηN ✓[D] ηE.concat L s p ⧸ Δ) ∧
      (ηN ✓[D] ηE.concat L s p ⧸ Δ) [e]⇒ ε₂ ∧ ε₂ [e]⇒* ε₁ := by
  induction U with
  | nil => exact absurd h₀ h₁
  | cons R Rs IH =>
    obtain ⟨ηN, ηE, l, s, p, D, Δ, rfl, E, -⟩ := R.source
    by_cases hL : L = l
    · subst hL
      exact ⟨_, _, _, _, _, _, _, .nil, R, Rs⟩
    · have h₀' : L ∈ ηE := by simpa [Env.earlier, AList.mem_concat, hL] using h₀
      obtain ⟨_, _, _, _, _, _, _, U', R', Rs'⟩ := IH (E ▸ h₀') h₁
      exact ⟨_, _, _, _, _, _, _, .cons R U', R', Rs'⟩

/-- A signal of `η` in the now heap after (part of) a reaction was processed by an update
step. -/
theorem Updates.processed {η : Heap} {D Δ} (U : (∅ ✓[D] η ⧸ Δ) [e]⇒* ε₁) (X : Extend ε₁ ε')
    (hL : L ∈ η) (hL' : L ∈ ε'.now) :
    ∃ ηN ηE : Heap, ∃ s p D' Δ' ε₂, (∅ ✓[D] η ⧸ Δ) [e]⇒* (ηN ✓[D'] ηE.concat L s p ⧸ Δ') ∧
      η.lookup L = some s ∧
      (ηN ✓[D'] ηE.concat L s p ⧸ Δ') [e]⇒ ε₂ ∧ ε₂ [e]⇒* ε₁ ∧
      ε₂.chans.le ε'.chans ∧ ε'.now.lookup L = ε₂.now.lookup L := by
  have h₁ : L ∉ ε₁.earlier := by
    show L ∉ ε₁.store.earlier
    rw [X.incr.store.earlier]
    exact fun h => ε'.store.disjoint L (AList.mem_keys.mpr hL') (AList.mem_keys.mpr h)
  obtain ⟨ηN, ηE, s, p, D', Δ', ε₂, U₁, R, U₂⟩ := Updates.find U hL h₁
  refine ⟨ηN, ηE, s, p, D', Δ', ε₂, U₁, ?_, R, U₂, U₂.incr_chans.trans X.incr.chans, ?_⟩
  · have hs : s ∈ (ηE.concat L s p).lookup L := Heap.lookup_concat_self p
    exact (NowInv.preserves U₁ NowInv.start).1 L s hs
  · obtain ⟨_, _, _, _, _, _, _, E, -, hL₂⟩ := R.source
    obtain ⟨-, E, -⟩ := Env.eq_inv E
    obtain ⟨-, rfl, -⟩ := AList.concat_inj E
    have le : ε₂.now.le ε'.now := U₂.incr_now.trans X.incr.store.now
    exact AList.lookup_eq_of_le_mem le hL₂

/-- The update step processing `L` and the shape of the now heap it produces. -/
theorem Update.processed_shape {ηN ηE : Heap} {L : Loc} {s : Sig} {p D Δ} {e : Event} {ε₂ : Env}
    (R : (ηN ✓[D] ηE.concat L s p ⧸ Δ) [e]⇒ ε₂) :
    (s.tail.ticked ηN e.chan = false ∧ ∃ p', ε₂.now = ηN.cons L { s with ticked := false } p') ∨
    (s.tail.ticked ηN e.chan = true ∧ ∃ l' ηN' D' Δ' s' p',
      (s.tail, ηN ✓[D] ηE.concat L s p ⧸ Δ) [e]⇘ (MVal.loc l', ηN' ✓[D'] ηE.concat L s p ⧸ Δ') ∧
      ηN'.lookup l' = some s' ∧ ε₂.now = ηN'.cons L (s'.tickAt ηN' l') p' ∧ ε₂.chans = Δ') := by
  obtain ⟨A, hd, b, tl⟩ := s
  by_cases Ch : tl.ticked ηN e.chan
  · obtain ⟨ηN', l', Δ', s', p', D', D'', Adv, L', rfl⟩ := Update.adv_inv R Ch
    exact .inr ⟨Ch, l', ηN', D', Δ', s', p', Adv, L', rfl, rfl⟩
  · obtain ⟨p', D', rfl⟩ := Update.skip_inv R Ch
    exact .inl ⟨by simpa using Ch, p', rfl⟩

/-- The possible outcomes of the update step processing the signal `L`. -/
theorem Update.processed_inv {ηN ηE : Heap} {s : Sig} {p D Δ}
    (R : (ηN ✓[D] ηE.concat L s p ⧸ Δ) [e]⇒ ε₂) :
    (s.tail.ticked ηN e.chan = false ∧ ε₂.now.lookup L = some { s with ticked := false }) ∨
    (s.tail.ticked ηN e.chan ∧ ∃ l' ηN' D' Δ' s',
      (s.tail, ηN ✓[D] ηE.concat L s p ⧸ Δ) [e]⇘ (MVal.loc l', ηN' ✓[D'] ηE.concat L s p ⧸ Δ') ∧
      ηN'.lookup l' = some s' ∧ ε₂.now.lookup L = some (s'.tickAt ηN' l') ∧ ηN'.le ε₂.now ∧
      ε₂.chans = Δ') := by
  rcases Update.processed_shape R with ⟨nt, p', hN⟩ | ⟨tk, l', ηN', D', Δ', s', p', A, hs', hN, hΔ⟩
  · exact .inl ⟨nt, by rw [hN]; exact AList.lookup_cons _ _ _ _⟩
  · exact .inr ⟨tk, l', ηN', D', Δ', s', A, hs', by rw [hN]; exact AList.lookup_cons _ _ _ _,
      by rw [hN]; exact AList.le.cons _ _ _ _, hΔ⟩

/-- When `L` is processed, all locations its tail refers to have been processed. -/
theorem Updates.tail_locs_now {η ηN ηE : Heap} {s : Sig} {p : L ∉ ηE}
    {D' : ηN.Disjoint (ηE.concat L s p)} {D Δ Δ₀} (Tη : ⊢[Δ₀] η ⦂now)
    (U : (∅ ✓[D] η ⧸ Δ) [e]⇒* (ηN ✓[D'] ηE.concat L s p ⧸ Δ')) :
    ∀ l ∈ s.tail.val.locs, l ∈ ηN := by
  intro l hl
  have hs : η.lookup L = some s :=
    (NowInv.preserves U NowInv.start).1 L s (Heap.lookup_concat_self p)
  have hpre := EarlierPrefix.preserves U EarlierPrefix.start
  have htc := TickConsistent.preserves Tη U EarlierPrefix.start TickConsistent.start (e := e)
  have T := (Tη.below_inv L s hs).2
  exact TickConsistent.below_now hpre htc l (Heap.type_fresh.mp (T.locs_sub l hl))

/-- Update steps lose no signal. -/
lemma Updates.mem_store {ε ε' : Env} {e : Event} (U : ε [e]⇒* ε') :
    ∀ x, x ∈ ε.now ∨ x ∈ ε.earlier → x ∈ ε'.now ∨ x ∈ ε'.earlier := by
  induction U with
  | nil => exact fun _ h => h
  | cons R _ ih =>
      intro x hx
      obtain ⟨ηN, ηE, l₀, s, p, D, Δ, rfl, hE, hmem⟩ := R.source
      refine ih x ?_
      rcases hx with hx | hx
      · exact .inl (AList.le.mem R.incr_now hx)
      · rcases (AList.mem_concat (p := p)).mp hx with hx | rfl
        · exact .inr (hE ▸ hx)
        · exact .inl hmem

/-- A complete sequence of update steps moves every location into the now heap. -/
lemma Updates.mem_now {ε ε' : Env} {e} (U : ε [e]⇒* ε') (h : ε'.earlier = ∅) :
    ∀ l, l ∈ ε.now ∨ l ∈ ε.earlier → l ∈ ε'.now :=
  fun l hl => (U.mem_store l hl).resolve_right fun h' => AList.notMem_empty _ (h ▸ h')

-------------------------------------------
-- Stored tails that refer to other tails --
-------------------------------------------

/-- `Heap.tailOf` always refers to the tail of a signal. -/
lemma Heap.tailOf_eq_tail (η : Heap) (l : Loc) : ∃ c, η.tailOf l = MVal.tail c := by
  induction η, l using Heap.tailOf.induct with
  | case1 η l A hd b l' _ hlook ih => rw [Heap.tailOf_tail hlook rfl]; exact ih
  | case2 η l hn =>
      refine ⟨l, Heap.tailOf_not_tail fun s l' hs ht => ?_⟩
      obtain ⟨A, hd, b, tl⟩ := s
      simp only at ht; subst ht
      exact hn A hd b l' _ hs

/-- `t` reaches `u` in `η` by following stored tails of the form `tail b`. As a stored
tail, `t` behaves like every `u` it reaches. -/
inductive Heap.Reaches (η : Heap) : MVal → MVal → Prop
  | refl (t : MVal) : Heap.Reaches η t t
  | step {a b : Loc} {s : Sig} {u : MVal} : η.lookup a = some s → s.tail = MVal.tail b →
      Heap.Reaches η (MVal.tail b) u → Heap.Reaches η (MVal.tail a) u

lemma Heap.Reaches.mono {η η' : Heap} {t u : MVal} : η.le η' → η.Reaches t u → η'.Reaches t u := by
  intro h R
  induction R with
  | refl => exact .refl _
  | step hs ht _ ih => exact .step (AList.le.lookup h hs) ht ih

lemma Heap.Reaches.trans {η : Heap} {t u v : MVal} :
    η.Reaches t u → η.Reaches u v → η.Reaches t v := by
  intro R R'
  induction R with
  | refl => exact R'
  | step hs ht _ ih => exact .step hs ht (ih R')

/-- A stored tail that reaches another is that one, or the tail of a signal of the heap. -/
lemma Heap.Reaches.eq_or_mem {η : Heap} {t u : MVal} :
    η.Reaches t u → t = u ∨ ∀ l ∈ t.val.locs, l ∈ η := by
  intro R
  cases R with
  | refl => exact .inl rfl
  | step hs _ _ =>
      refine .inr fun l hl => ?_
      simp only [MVal.tail, Term.locs, Finset.mem_singleton] at hl
      subst hl
      exact AList.mem_of_lookup_eq_some hs

/-- The tail of a signal reaches the tail `Heap.tailOf` finds for it. -/
lemma Heap.Reaches.tailOf (η : Heap) (a : Loc) : η.Reaches (MVal.tail a) (η.tailOf a) := by
  induction η, a using Heap.tailOf.induct with
  | case1 η l A hd b l' _ hlook ih =>
      rw [Heap.tailOf_tail hlook rfl]
      exact .step hlook rfl (ih.mono Heap.below_le)
  | case2 η l hn =>
      rw [Heap.tailOf_not_tail fun s l' hs ht => by
        obtain ⟨A, hd, b, tl⟩ := s
        simp only at ht; subst ht
        exact hn A hd b l' _ hs]
      exact .refl _

/-- In a well-typed heap, a stored tail `tail l'` of `l` refers to a signal below `l`. -/
lemma IsHeap.tail_mem_below {Δ} {η : Heap} {l l' : Loc} {s : Sig} :
    (⊢[Δ] η ⦂now) → η.lookup l = some s → s.tail = MVal.tail l' → l' ∈ η.below l := by
  intro T hs ht
  have Tt := (T.below_inv l s (Option.mem_def.mpr hs)).2
  rw [ht] at Tt
  cases Tt with | tail Tt =>
  cases Tt with | loc M =>
  exact Heap.type_fresh.mp (AList.mem_of_lookup_eq_some M)

/-- In a well-typed heap, `Heap.tailOf` ends at a signal whose stored tail is no reference. -/
lemma Heap.tailOf_end {Δ} {η : Heap} {l c : Loc} :
    (⊢[Δ] η ⦂now) → l ∈ η → η.tailOf l = MVal.tail c →
    ∃ sc, η.lookup c = some sc ∧ ∀ b, sc.tail ≠ MVal.tail b := by
  induction η, l using Heap.tailOf.induct with
  | case1 η l A hd b l' _ hlook ih =>
      intro T _ hc
      rw [Heap.tailOf_tail hlook rfl] at hc
      obtain ⟨sc, hsc, hn⟩ := ih (T.below_inv l _ (Option.mem_def.mpr hlook)).1
        (T.tail_mem_below hlook rfl) hc
      exact ⟨sc, AList.le.lookup Heap.below_le hsc, hn⟩
  | case2 η l hn =>
      intro _ hl hc
      have hn' : ∀ s l', η.lookup l = some s → s.tail ≠ MVal.tail l' := fun s l' hs ht => by
        obtain ⟨A, hd, b, tl⟩ := s
        simp only at ht; subst ht
        exact hn A hd b l' _ hs
      rw [Heap.tailOf_not_tail hn'] at hc
      obtain rfl : l = c := by simpa [MVal.tail] using hc
      obtain ⟨s, hs⟩ := AList.exists_lookup_of_mem hl
      exact ⟨s, hs, fun b => hn' s b hs⟩

/-- A tail reached from the tail of a signal is itself the tail of a signal. -/
lemma Heap.Reaches.eq_tail {η : Heap} {a : Loc} {u : MVal} :
    η.Reaches (MVal.tail a) u → ∃ c, u = MVal.tail c := by
  intro R
  generalize e : MVal.tail a = t at R
  induction R generalizing a with
  | refl => exact ⟨a, e.symm⟩
  | step _ _ _ ih => exact ih rfl

/-- `c`'s stored tail refers to a signal of `η` whose own stored tail is no reference (as
the contents an update stores, `Sig.Settled.tickAt`). -/
def Sig.Settled (η : Heap) (c : Sig) : Prop :=
  ∃ r sr, c.tail = MVal.tail r ∧ η.lookup r = some sr ∧ ∀ b, sr.tail ≠ MVal.tail b

lemma Sig.Settled.mono {η η' : Heap} {c : Sig} : η.le η' → c.Settled η → c.Settled η' :=
  fun h ⟨r, sr, h₁, h₂, h₃⟩ => ⟨r, sr, h₁, AList.le.lookup h h₂, h₃⟩

lemma Sig.Settled.tickAt {Δ} {η : Heap} {s : Sig} {l : Loc} :
    (⊢[Δ] η ⦂now) → l ∈ η → (s.tickAt η l).Settled η := by
  intro T hl
  obtain ⟨c, hc⟩ := η.tailOf_eq_tail l
  obtain ⟨sc, hsc, hn⟩ := Heap.tailOf_end T hl hc
  exact ⟨c, sc, hc, hsc, hn⟩

/-- `Heap.tailOf` finds a settled signal's own stored tail. -/
lemma Heap.tailOf_settled {Δ} {η : Heap} {x : Loc} {c : Sig} :
    (⊢[Δ] η ⦂now) → η.lookup x = some c → c.Settled η → η.tailOf x = c.tail := by
  intro T hx ⟨r, sr, hr, hsr, hn⟩
  rw [Heap.tailOf_tail hx hr, hr]
  have hrb : r ∈ η.below x := T.tail_mem_below hx hr
  have hsr' : (η.below x).lookup r = some sr :=
    (AList.lookup_eq_of_le_mem Heap.below_le hrb).symm.trans hsr
  exact Heap.tailOf_not_tail fun s b hs => by
    rw [hsr', Option.some.injEq] at hs; subst hs; exact hn b

/-- Storing an updated signal's contents again by `Sig.tickAt` changes nothing. -/
lemma Sig.tickAt_self {η : Heap} {x : Loc} {c : Sig} :
    c.ticked = true → η.tailOf x = c.tail → c.tickAt η x = c := by
  intro h₁ h₂
  obtain ⟨A, hd, b, tl⟩ := c
  simp only at h₁ h₂
  simp [Sig.tickAt, h₁, h₂]

----------------------------------------------
-- The environments reached during one tick --
----------------------------------------------

/-- `ε'` is reached during the reaction to `e` from `ε` of the previous time step, by a
(partial) sequence of update steps and allocations from a well-typed heap extending
`ε`'s now heap. -/
def RTick (ε : Env) (e : Event) (ε' : Env) : Prop :=
  ∃ η Δ D ε₁, ε.now.le η ∧ ε.chans.le Δ ∧ (⊢[Δ] η ⦂now) ∧ (⊢[Δ] e ⦂Event) ∧
    (∅ ✓[D] η ⧸ Δ) [e]⇒* ε₁ ∧ Extend ε₁ ε'

/-- All locations of `r` are in `ε`'s now heap (for a delayed computation: processed). -/
def Valid (r : Term) (ε : Env) : Prop := ∀ l ∈ r.locs, l ∈ ε.now

lemma RTick.of_le : ε.now.le ε'.now → ε.chans.le ε'.chans → RTick ε' e ε'' → RTick ε e ε'' :=
  fun h₁ h₂ ⟨η, Δ, D, ε₁, h₃, h₄, T, He, U, X⟩ =>
    ⟨η, Δ, D, ε₁, h₁.trans h₃, h₂.trans h₄, T, He, U, X⟩

lemma RTick.chans_le {ε ε' : Env} {e : Event} : RTick ε e ε' → ε.chans.le ε'.chans :=
  fun ⟨_, _, _, _, _, h, _, _, U, X⟩ => h.trans (U.incr_chans.trans X.incr.chans)

lemma RTick.extend : RTick ε e ε' → Extend ε' ε'' → RTick ε e ε'' :=
  fun ⟨η, Δ, D, ε₁, h₁, h₂, T, He, U, X⟩ X' => ⟨η, Δ, D, ε₁, h₁, h₂, T, He, U, X.trans X'⟩

lemma RTick.adv : RTick ε e ε' → (v, ε') [e']⇘ (v', ε'') → RTick ε e ε'' :=
  fun h R => h.extend R.extend

lemma Valid.mono : ε.now.le ε'.now → Valid r ε → Valid r ε' :=
  fun h V l hl => AList.le.mem h (V l hl)

/-- A tick of an environment is a tick of the whole, well-typed previous heap. -/
lemma RTick.prev {ε ε' : Env} {e : Event} (T : RTick ε e ε') :
    ∃ η : Heap, ∃ Δ D, ε.now.le η ∧ ε.chans.le Δ ∧ (⊢[Δ] η ⦂now) ∧
      RTick (η ✓[D] ∅ ⧸ Δ) e ε' := by
  obtain ⟨η, Δ, D, ε₁, hη, hΔ, Tη, He, U, X⟩ := T
  exact ⟨η, Δ, by simp [AList.Disjoint], hη, hΔ, Tη,
    ⟨η, Δ, D, ε₁, AList.refl _, AList.refl _, Tη, He, U, X⟩⟩

/-- If `L` is processed by `ε'`, the environment of the same tick at which it was processed,
with the facts that hold there and the step that determines `L`'s contents. -/
theorem RTick.processed {ε ε' : Env} (T : RTick ε e ε') (hL : ε.now.lookup L = some s)
    (hL' : L ∈ ε'.now) :
    ∃ ηN ηE : Heap, ∃ p D Δ ε₂, RTick ε e (ηN ✓[D] ηE.concat L s p ⧸ Δ) ∧
      (⊢ (ηN ✓[D] ηE.concat L s p ⧸ Δ) ⦂Env) ∧ (⊢[Δ] e ⦂Event) ∧
      Valid s.tail (ηN ✓[D] ηE.concat L s p ⧸ Δ) ∧ (∀ l ∈ ε.now.below L, l ∈ ηN) ∧
      (ηN ✓[D] ηE.concat L s p ⧸ Δ) [e]⇒ ε₂ ∧
      ε₂.now.le ε'.now ∧ ε₂.chans.le ε'.chans ∧ ε'.now.lookup L = ε₂.now.lookup L := by
  obtain ⟨η, Δ, D, ε₁, hη, hΔ, Tη, He, U, X⟩ := T
  have hLη : η.lookup L = some s := AList.le.lookup hη hL
  obtain ⟨ηN, ηE, s', p, D', Δ', ε₂, U₁, hs', R, U₂, hchans, E⟩ :=
    Updates.processed U X (AList.lookup_isSome.mp (by simp [hLη])) hL'
  rw [hLη] at hs'
  cases hs'
  have henv₀ : ⊢ (∅ ✓[D] η ⧸ Δ) ⦂Env := IsEnv.start Tη
  have hpre := EarlierPrefix.preserves U₁ EarlierPrefix.start
  have htc := TickConsistent.preserves Tη U₁ EarlierPrefix.start TickConsistent.start (e := e)
  exact ⟨ηN, ηE, p, D', Δ', ε₂, ⟨η, Δ, D, _, hη, hΔ, Tη, He, U₁, .done⟩,
    Updates.preserve He henv₀ U₁, IsEvent.le U₁.incr_chans He, Updates.tail_locs_now Tη U₁,
    fun l hl => TickConsistent.below_now hpre htc l (AList.le.mem (Heap.below_mono hη) hl),
    R, U₂.incr_now.trans X.incr.store.now, hchans, E⟩

/-- Once a signal is processed, so are all older ones, still below it. -/
lemma RTick.below_after {ε ε' : Env} {e : Event} {a : Loc}
    (T : RTick ε e ε') (ha : a ∈ ε.now) (ha' : a ∈ ε'.now) :
    ∀ l ∈ ε.now.below a, l ∈ ε'.now.below a := by
  obtain ⟨s, hs⟩ := AList.exists_lookup_of_mem ha
  obtain ⟨ηN, ηE, p, D, Δ, ε₂, -, -, -, -, below, R, le, -, -⟩ := RTick.processed T hs ha'
  intro l hl
  rcases Update.processed_shape R with ⟨-, p', hN⟩ | ⟨-, l', ηN', D', Δ', s', p', A, -, hN, -⟩
  · have h : ηN.le (ε'.now.below a) := Heap.le_below_of_cons (hN ▸ le)
    exact AList.le.mem h (below l hl)
  · have h : ηN'.le (ε'.now.below a) := Heap.le_below_of_cons (hN ▸ le)
    exact AList.le.mem ((A.incr.store.now).trans h) (below l hl)

/-- The tail of a processed signal ticks exactly when its old stored tail does. -/
lemma RTick.tail_ticked {ε P : Env} {e : Event} {a : Loc} {s : Sig}
    (T : RTick ε e P) (ha : ε.now.lookup a = some s) (ha' : a ∈ P.now) :
    (MVal.tail a).ticked P.now e.chan = s.tail.ticked P.now e.chan := by
  obtain ⟨η, Δ, D, ε₁, hη, -, Tη, -, U, X⟩ := T
  have htc : TickConsistent η P e.chan :=
    (TickConsistent.preserves Tη U EarlierPrefix.start TickConsistent.start).extend X
  obtain ⟨sa, hsa⟩ := AList.exists_lookup_of_mem ha'
  have h1 : (MVal.tail a).ticked P.now e.chan = sa.ticked := by
    simp [MVal.ticked, MVal.tail, Term.ticked, hsa]
  rw [h1]
  rcases htc a s (AList.le.lookup hη ha) with hE | ⟨-, -, hc⟩
  · exact absurd (AList.lookup_isSome.mp (Option.isSome_iff_exists.mpr ⟨s, hE⟩))
      (P.store.disjoint a ha')
  · refine Bool.eq_iff_iff.mpr ⟨fun h => hc.mp ⟨sa, hsa, h⟩, fun h => ?_⟩
    obtain ⟨s', hs', ht⟩ := hc.mpr h
    rw [hsa] at hs'; cases hs'; exact ht

/-- The contents of a processed signal: kept (flag cleared), or what its tail advanced to by
`Sig.tickAt`; a stored tail `tail b` advanced to `b` itself. -/
theorem RTick.lookup_processed {ε P : Env} {e : Event} {a : Loc} {s : Sig} {Δ₀ : ChanCtx}
    (T : RTick ε e P) (Tε : ⊢[Δ₀] ε.now ⦂now)
    (ha : ε.now.lookup a = some s) (ha' : a ∈ P.now) :
    (P.now.lookup a = some { s with ticked := false } ∧ s.tail.ticked P.now e.chan = false) ∨
    (∃ l' η' s' Δ', P.now.lookup a = some (s'.tickAt η' l') ∧ η'.lookup l' = some s' ∧
      (⊢[Δ'] η' ⦂now) ∧ η'.le (P.now.below a) ∧ s.tail.ticked P.now e.chan = true ∧
      ∀ b, s.tail = MVal.tail b → l' = b ∧ η'.lookup b = P.now.lookup b) := by
  obtain ⟨ηN, ηE, p, D, Δ, ε₂, -, Tenv, He, -, below, R, le, -, E⟩ := RTick.processed T ha ha'
  have Tε₂ : ⊢ ε₂ ⦂Env := Update.preserve He Tenv R
  have htk := RTick.tail_ticked T ha ha'
  rcases Update.processed_shape R with ⟨-, p', hN⟩ | ⟨-, l', ηN', D', Δ', s', p', A, hs', hN, -⟩
  · have lk : P.now.lookup a = some { s with ticked := false } := by
      rw [E, hN]; exact AList.lookup_cons _ _ _ _
    refine .inl ⟨lk, ?_⟩
    rw [← htk]; simp [MVal.ticked, MVal.tail, Term.ticked, lk]
  · have lk : P.now.lookup a = some (s'.tickAt ηN' l') := by
      rw [E, hN]; exact AList.lookup_cons _ _ _ _
    have hb : ηN'.le (P.now.below a) := Heap.le_below_of_cons (hN ▸ le)
    have Tη' : ⊢[ε₂.chans] ηN' ⦂now := by
      have hN' : ε₂.store.now = ηN'.cons a (s'.tickAt ηN' l') p' := hN
      have h := (Tε₂.1.below_inv a (s'.tickAt ηN' l') (by rw [hN']; exact AList.lookup_cons _ _ _ _)).1
      rw [hN', Heap.below_cons] at h
      exact h
    refine .inr ⟨l', ηN', s', ε₂.chans, lk, hs', Tη', hb, ?_, fun b hb' => ?_⟩
    · rw [← htk]; simp [MVal.ticked, MVal.tail, Term.ticked, lk, Sig.tickAt]
    · rw [hb'] at A
      obtain ⟨h₁, h₂⟩ := Adv.tail_inv A
      have hl' : l' = b := by simpa [MVal.loc] using h₁
      obtain ⟨rfl, -, -⟩ := Env.eq_inv h₂
      refine ⟨hl', ?_⟩
      have hbN : b ∈ ηN' := below b (Tε.tail_mem_below ha hb')
      exact (AList.lookup_eq_of_le_mem
        ((AList.le.cons _ _ _ _).trans (hN ▸ le : (ηN'.cons a (s'.tickAt ηN' l') p').le P.now))
        hbN).symm

/-- `ticked` agrees along `Heap.Reaches` through processed signals. -/
lemma RTick.reaches_ticked {ε P : Env} {e : Event} {η : Heap} {t u : MVal}
    (T : RTick ε e P) (hη : η.le ε.now) (hP : ∀ l ∈ η, l ∈ P.now) (hr : η.Reaches t u) :
    t.ticked P.now e.chan = u.ticked P.now e.chan := by
  induction hr with
  | refl => rfl
  | @step a b s' u' hs ht _ ih =>
      rw [RTick.tail_ticked T (AList.le.lookup hη hs)
        (hP a (AList.mem_of_lookup_eq_some hs)), ht]
      exact ih

/-- Reaching through processed, not updated signals is preserved by the tick. -/
lemma RTick.reaches_kept {ε P : Env} {e : Event} {η : Heap} {t u : MVal} {Δ₀ : ChanCtx}
    (T : RTick ε e P) (Tε : ⊢[Δ₀] ε.now ⦂now)
    (hη : η.le ε.now) (hP : ∀ l ∈ η, l ∈ P.now) (hr : η.Reaches t u)
    (hu : u.ticked P.now e.chan = false) : P.now.Reaches t u := by
  induction hr with
  | refl => exact .refl _
  | @step a b s' u' hs ht hr' ih =>
      have ha' : a ∈ P.now := hP a (AList.mem_of_lookup_eq_some hs)
      have hs₀ := AList.le.lookup hη hs
      rcases RTick.lookup_processed T Tε hs₀ ha' with ⟨lk, -⟩ | ⟨-, -, -, -, -, -, -, -, tk, -⟩
      · exact .step lk ht (ih hu)
      · have hb : (MVal.tail b).ticked P.now e.chan = false :=
          (RTick.reaches_ticked T hη hP hr').trans hu
        rw [ht, hb] at tk; cases tk

/-- A processed, updated signal with old stored tail `tail b` holds what `b` holds. -/
lemma RTick.lookup_link {ε P : Env} {e : Event} {a b : Loc} {s : Sig} {Δ₀ : ChanCtx}
    (T : RTick ε e P) (Tε : ⊢[Δ₀] ε.now ⦂now)
    (ha : ε.now.lookup a = some s) (hab : s.tail = MVal.tail b) (ha' : a ∈ P.now)
    (htk : s.tail.ticked P.now e.chan = true) :
    ∃ c, P.now.lookup a = some c ∧ P.now.lookup b = some c ∧ c.ticked = true ∧
      c.Settled P.now := by
  have haε : a ∈ ε.now := AList.mem_of_lookup_eq_some ha
  have hbε : b ∈ ε.now.below a := Tε.tail_mem_below ha hab
  have hb' : b ∈ P.now := AList.le.mem Heap.below_le (RTick.below_after T haε ha' b hbε)
  obtain ⟨sb, hsb⟩ := Option.isSome_iff_exists.mp
    (AList.lookup_isSome.mpr (AList.le.mem Heap.below_le hbε))
  rcases RTick.lookup_processed T Tε ha ha' with ⟨-, nt⟩ |
    ⟨l', η', s', Δ', lk, hs', Tη', hle', -, hlink⟩
  · rw [htk] at nt; cases nt
  · obtain ⟨hl'b, hη'b⟩ := hlink b hab
    subst hl'b
    have tkb : sb.tail.ticked P.now e.chan = true := by
      rw [← RTick.tail_ticked T hsb hb', ← hab]; exact htk
    rcases RTick.lookup_processed T Tε hsb hb' with ⟨-, ntb⟩ |
      ⟨l'', η'', s'', Δ'', lkb, hs'', Tη'', hle'', -, -⟩
    · rw [tkb] at ntb; cases ntb
    · have hmem'' : l'' ∈ η'' := AList.mem_of_lookup_eq_some hs''
      have hset : (s''.tickAt η'' l'').Settled P.now :=
        (Sig.Settled.tickAt Tη'' hmem'').mono (hle''.trans Heap.below_le)
      have hcb : η'.lookup l' = some (s''.tickAt η'' l'') := hη'b.trans lkb
      rw [hs', Option.some.injEq] at hcb
      subst hcb
      have hset' : (s''.tickAt η'' l'').Settled η' := by
        obtain ⟨r, sr, hr, hsr, hn⟩ := hset
        have hrη' : r ∈ η' := AList.le.mem Heap.below_le (Tη'.tail_mem_below hs' hr)
        exact ⟨r, sr, hr, (AList.lookup_eq_of_le_mem (hle'.trans Heap.below_le) hrη').symm.trans hsr,
          hn⟩
      have hself := Sig.tickAt_self (η := η') (x := l') rfl (Heap.tailOf_settled Tη' hs' hset')
      exact ⟨_, lk.trans (congrArg some hself), lkb, rfl, hset⟩

/-- Along `Heap.Reaches` through processed, updated signals, all hold the same settled
contents. -/
lemma RTick.reaches_updated {ε P : Env} {e : Event} {η : Heap} {a c : Loc} {Δ₀ : ChanCtx}
    (T : RTick ε e P) (Tε : ⊢[Δ₀] ε.now ⦂now)
    (hη : η.le ε.now) (hP : ∀ l ∈ η, l ∈ P.now) (hc : c ∈ ε.now) (hc' : c ∈ P.now)
    (hr : η.Reaches (MVal.tail a) (MVal.tail c)) (htk : (MVal.tail c).ticked P.now e.chan = true) :
    ∃ C, P.now.lookup a = some C ∧ P.now.lookup c = some C ∧ C.ticked = true ∧
      C.Settled P.now := by
  generalize ea : MVal.tail a = ta at hr
  generalize ec : MVal.tail c = tc at hr
  induction hr generalizing a with
  | refl =>
      subst ec
      have hac : a = c := by simpa [MVal.tail] using ea
      subst hac
      obtain ⟨sa, hsa⟩ := AList.exists_lookup_of_mem hc
      rw [RTick.tail_ticked T hsa hc'] at htk
      rcases RTick.lookup_processed T Tε hsa hc' with ⟨-, nt⟩ |
        ⟨l', η', s', Δ', lk, hs', Tη', hle', -, -⟩
      · rw [htk] at nt; cases nt
      · have hmem : l' ∈ η' := AList.mem_of_lookup_eq_some hs'
        exact ⟨_, lk, lk, rfl, (Sig.Settled.tickAt Tη' hmem).mono (hle'.trans Heap.below_le)⟩
  | @step a₀ b s₀ u hs ht hr' ih =>
      have e₀ : a = a₀ := by simpa [MVal.tail] using ea
      subst e₀
      have ha' : a ∈ P.now :=
        hP a (AList.mem_of_lookup_eq_some hs)
      have hs₀ := AList.le.lookup hη hs
      have tk₀ : s₀.tail.ticked P.now e.chan = true := by
        rw [ht, RTick.reaches_ticked T hη hP hr', ← ec]; exact htk
      obtain ⟨C, lka, lkb, hC, hset⟩ := RTick.lookup_link T Tε hs₀ ht ha' tk₀
      obtain ⟨C', lkb', lkc, hC', hset'⟩ := ih rfl ec
      rw [lkb, Option.some.injEq] at lkb'
      subst lkb'
      exact ⟨C, lka, lkc, hC, hset⟩

/-- The step processing `L`, seen from a stored tail `t` reaching `L`'s stored tail: `t`
ticks iff it does; if not, `L` is kept and `t` still reaches it; if so, `L` holds what
`t` advances to. -/
theorem RTick.update_reach {ε ε₂ ε' : Env} {e : Event} {L : Loc} {s : Sig} {t : MVal}
    {ηN ηE : Heap} {p D Δ} {Δ₀ : ChanCtx}
    (RT : RTick ε e (ηN ✓[D] ηE.concat L s p ⧸ Δ)) (Tε : ⊢[Δ₀] ε.now ⦂now)
    (TN : ⊢[Δ] ηN ⦂now) (below : ∀ l ∈ ε.now.below L, l ∈ ηN)
    (hL : ε.now.lookup L = some s) (hr : (ε.now.below L).Reaches t s.tail)
    (R : (ηN ✓[D] ηE.concat L s p ⧸ Δ) [e]⇒ ε₂) (le : ε₂.now.le ε'.now)
    (E : ε'.now.lookup L = ε₂.now.lookup L) :
    ηN.le (ε'.now.below L) ∧
      ((t.ticked ηN e.chan = false ∧ ε'.now.lookup L = some { s with ticked := false } ∧
          ηN.Reaches t s.tail) ∨
       (t.ticked ηN e.chan = true ∧ ∃ z ηN' D' Z,
          (t, ηN ✓[D] ηE.concat L s p ⧸ Δ) [e]⇘
            (MVal.loc z, ηN' ✓[D'] ηE.concat L s p ⧸ ε₂.chans) ∧
          ηN'.lookup z = some Z ∧ ε'.now.lookup L = some (Z.tickAt ηN' z) ∧
          ηN'.le (ε'.now.below L))) := by
  have hbelow : (ε.now.below L).le ε.now := Heap.below_le
  have hflag : t.ticked ηN e.chan = s.tail.ticked ηN e.chan :=
    RTick.reaches_ticked RT hbelow below hr
  rcases Update.processed_shape R with ⟨nt, p', hN⟩ | ⟨tk, l', ηN', D', Δ', s', p', A, hs', hN, hΔ'⟩
  · -- not ticked: `L` is kept
    have hle : ηN.le (ε'.now.below L) := Heap.le_below_of_cons (hN ▸ le)
    refine ⟨hle, .inl ⟨hflag.trans nt, ?_, ?_⟩⟩
    · rw [E, hN]; exact AList.lookup_cons _ _ _ _
    · exact RTick.reaches_kept RT Tε hbelow below hr nt
  · -- ticked: `L` holds what it advanced to
    subst hΔ'
    have hle' : ηN'.le (ε'.now.below L) := Heap.le_below_of_cons (hN ▸ le)
    have hle : ηN.le (ε'.now.below L) := A.incr.store.now.trans hle'
    have lk : ε'.now.lookup L = some (s'.tickAt ηN' l') := by
      rw [E, hN]; exact AList.lookup_cons _ _ _ _
    refine ⟨hle, .inr ⟨hflag.trans tk, ?_⟩⟩
    cases hr with
    | refl => exact ⟨l', ηN', D', s', A, hs', lk, hle'⟩
    | @step a₀ b s₀ u hs ht hr' =>
        obtain ⟨c, hcs⟩ := Heap.Reaches.eq_tail (Heap.Reaches.step hs ht hr')
        have A' := A
        rw [hcs] at A'
        obtain ⟨h₁, h₂⟩ := Adv.tail_inv A'
        have hl' : l' = c := by simpa [MVal.loc] using h₁
        subst hl'
        obtain ⟨hη', -, hΔ⟩ := Env.eq_inv h₂
        subst hη'
        rw [hΔ]
        have hcε : l' ∈ ε.now.below L := Tε.tail_mem_below hL hcs
        have tkc : (MVal.tail l').ticked ηN' e.chan = true := by rw [← hcs]; exact tk
        have hr₀ : (ε.now.below L).Reaches (MVal.tail a₀) (MVal.tail l') :=
          hcs ▸ Heap.Reaches.step hs ht hr'
        obtain ⟨C, lka, lkc, hC, hset⟩ := RTick.reaches_updated RT Tε hbelow below
          (AList.le.mem hbelow hcε) (below l' hcε) hr₀ tkc
        rw [hs', Option.some.injEq] at lkc
        subst lkc
        rw [Sig.tickAt_self (x := l') hC (Heap.tailOf_settled TN hs' hset)] at lk
        refine ⟨a₀, ηN', D, s', Adv.tail, lka, ?_, hle⟩
        rw [Sig.tickAt_self (x := a₀) hC (Heap.tailOf_settled TN lka hset)]
        exact lk

/-- `RTick.update_reach` at the environment of the tick at which `L` is processed. -/
theorem RTick.processed_reach {ε ε' : Env} {e : Event} {L : Loc} {s : Sig} {t : MVal}
    (T : RTick ε e ε') (hL : ε.now.lookup L = some s) (hL' : L ∈ ε'.now)
    (hr : (ε.now.below L).Reaches t s.tail) :
    ∃ ηN ηE : Heap, ∃ p D Δ,
      RTick ε e (ηN ✓[D] ηE.concat L s p ⧸ Δ) ∧ Valid s.tail (ηN ✓[D] ηE.concat L s p ⧸ Δ) ∧
      (∀ l ∈ ε.now.below L, l ∈ ηN) ∧ ηN.le (ε'.now.below L) ∧
      ((t.ticked ηN e.chan = false ∧ ε'.now.lookup L = some { s with ticked := false } ∧
          ηN.Reaches t s.tail) ∨
       (t.ticked ηN e.chan = true ∧ ∃ z ηN' D' Δ' Z,
          (t, ηN ✓[D] ηE.concat L s p ⧸ Δ) [e]⇘ (MVal.loc z, ηN' ✓[D'] ηE.concat L s p ⧸ Δ') ∧
          ηN'.lookup z = some Z ∧ ε'.now.lookup L = some (Z.tickAt ηN' z) ∧
          ηN'.le (ε'.now.below L) ∧ Δ'.le ε'.chans)) := by
  obtain ⟨η, Δ₀, D₀, hη, hΔ₀, Tη, T'⟩ := T.prev
  have hLη : η.lookup L = some s := AList.le.lookup hη hL
  obtain ⟨ηN, ηE, p, D, Δ, ε₂, RT, Tenv, -, hvalid, below, R, le, hc, E⟩ :=
    RTick.processed T' hLη hL'
  have hbelow : (ε.now.below L).le (η.below L) := Heap.below_mono hη
  obtain ⟨hle, H⟩ := RTick.update_reach RT Tη Tenv.1 below hLη (hr.mono hbelow) R le E
  refine ⟨ηN, ηE, p, D, Δ, RTick.of_le hη hΔ₀ RT, hvalid,
    fun l hl => below l (AList.le.mem hbelow hl), hle, ?_⟩
  rcases H with h | ⟨h₁, z, ηN', D', Z, A, hZ, lk, hle'⟩
  · exact .inl h
  · exact .inr ⟨h₁, z, ηN', D', ε₂.chans, Z, A, hZ, lk, hle', hc⟩

---------------------------------------------
-- Stored tails, signals and update steps  --
---------------------------------------------

/-- `t` reaches the tail of a signal whose stored tail is `never`: it is never updated. -/
def Heap.Static (η : Heap) (t : MVal) : Prop :=
  ∃ c s, η.Reaches t (MVal.tail c) ∧ η.lookup c = some s ∧ s.tail = MVal.never

lemma Heap.Static.mono {η η' : Heap} {t : MVal} : η.le η' → η.Static t → η'.Static t :=
  fun h ⟨c, s, r, hc, hs⟩ => ⟨c, s, r.mono h, AList.le.lookup h hc, hs⟩

/-- The stored tails that a stored tail leads to form a chain. -/
lemma Heap.Reaches.linear {η : Heap} {t u v : MVal} :
    η.Reaches t u → η.Reaches t v → η.Reaches u v ∨ η.Reaches v u := by
  intro R R'
  induction R generalizing v with
  | refl => exact .inl R'
  | @step a b s u hs ht R₀ ih =>
      generalize ea : MVal.tail a = ta at R'
      cases R' with
      | refl => subst ea; exact .inr (.step hs ht R₀)
      | @step a' b' s' v' hs' ht' R₀' =>
          obtain rfl : a = a' := by simpa [MVal.tail] using ea
          rw [hs, Option.some.injEq] at hs'
          subst hs'
          obtain rfl : b = b' := by simpa [MVal.tail] using ht.symm.trans ht'
          exact ih R₀'

/-- The tail of a signal whose stored tail is no reference reaches nothing else. -/
lemma Heap.Reaches.end_eq {η : Heap} {r : Loc} {sr : Sig} {v : MVal} (hr : η.lookup r = some sr)
    (hn : ∀ b, sr.tail ≠ MVal.tail b) : η.Reaches (MVal.tail r) v → v = MVal.tail r := by
  intro R
  generalize er : MVal.tail r = tr at R
  cases R with
  | refl => rfl
  | @step a b s u hs ht _ =>
      obtain rfl : r = a := by simpa [MVal.tail] using er
      rw [hr, Option.some.injEq] at hs
      subst hs
      exact absurd ht (hn b)

/-- `Heap.tailOf l` is the end of the reference chain from `tail l`: everything on it reaches
it. -/
lemma Heap.Reaches.of_tailOf {Δ : ChanCtx} {η : Heap} {l c : Loc} (T : ⊢[Δ] η ⦂now) (hl : l ∈ η)
    (R : η.Reaches (MVal.tail l) (MVal.tail c)) :
    ∃ r sr, η.tailOf l = MVal.tail r ∧ η.lookup r = some sr ∧ (∀ b, sr.tail ≠ MVal.tail b) ∧
      η.Reaches (MVal.tail c) (MVal.tail r) := by
  obtain ⟨r, hr⟩ := η.tailOf_eq_tail l
  obtain ⟨sr, hsr, hn⟩ := Heap.tailOf_end T hl hr
  have R₀ : η.Reaches (MVal.tail l) (MVal.tail r) := hr ▸ Heap.Reaches.tailOf η l
  refine ⟨r, sr, hr, hsr, hn, ?_⟩
  rcases Heap.Reaches.linear R R₀ with h | h
  · exact h
  · rw [Heap.Reaches.end_eq hsr hn h]
    exact .refl _

/-- A reactive step keeps the types of the signals it processes. -/
theorem RTick.type_lookup {ε ε' : Env} {e : Event} (T : RTick ε e ε') :
    ∀ l ∈ ε.now, l ∈ ε'.now → ε'.now.type.lookup l = ε.now.type.lookup l := by
  intro l hl hl'
  obtain ⟨η, Δ, D, ε₁, hη, -, Tη, he, U, X⟩ := T
  have henv : ⊢ (∅ ✓[D] η ⧸ Δ) ⦂Env := IsEnv.start Tη
  have hle := (Updates.incr_heap_type (ε := ∅ ✓[D] η ⧸ Δ) he henv U).trans
    (Store.le_type X.incr.store)
  have hlη : l ∈ η := AList.le.mem hη hl
  have e₁ : ((∅ ✓[D] η).type).lookup l = η.type.lookup l := by
    simp [Store.type, AList.append, AList.lookup, Heap.type, List.entryMap]
  have e₂ : (ε'.store.type).lookup l = ε'.now.type.lookup l := by
    have hE : l ∉ ε'.earlier := fun h => ε'.store.disjoint l (AList.mem_keys.mpr hl')
      (AList.mem_keys.mpr h)
    have hE' : (ε'.earlier.type).lookup l = none := by
      rw [AList.lookup_eq_none]; exact fun h => hE (Heap.type_fresh.mp h)
    simp only [Store.type, AList.append, AList.lookup, List.dlookup_append] at hE' ⊢
    rw [hE']; rfl
  have hmem : l ∈ (∅ ✓[D] η).type := by
    rw [← AList.lookup_isSome, e₁, AList.lookup_isSome]; exact Heap.type_fresh.mpr hlη
  rw [← e₂, AList.lookup_eq_of_le_mem hle hmem, e₁]
  exact AList.lookup_eq_of_le_mem (Heap.le.type _ _ hη) (Heap.type_fresh.mpr hl)

/-- A tail reaching the tail of a signal of the heap is itself one. -/
lemma Heap.Reaches.mem_of_mem {η : Heap} {a c : Loc} :
    η.Reaches (MVal.tail a) (MVal.tail c) → c ∈ η → a ∈ η := by
  intro R hc
  rcases R.eq_or_mem with e | h
  · obtain rfl : a = c := by simpa [MVal.tail] using e
    exact hc
  · exact h a (by simp [MVal.tail, Term.locs])

/-- Update sequences from one environment are linear. -/
lemma Updates.linear {ε A B : Env} {e : Event} :
    ε [e]⇒* A → ε [e]⇒* B → (A [e]⇒* B) ∨ (B [e]⇒* A) := by
  intro UA UB
  induction UA generalizing B with
  | nil => exact .inl UB
  | cons R Rs ih =>
      cases UB with
      | nil => exact .inr (.cons R Rs)
      | cons R' Rs' =>
          obtain rfl := Update.determ R R'
          exact ih Rs'

lemma Updates.eq_or_step {A B : Env} {e : Event} (h : A [e]⇒* B) :
    A = B ∨ ∃ S, (A [e]⇒ S) ∧ (S [e]⇒* B) := by
  cases h with
  | nil => exact .inl rfl
  | cons R Rs => exact .inr ⟨_, R, Rs⟩

/-- `l` is the next signal processed: the oldest of the earlier heap. -/
def Env.Next (M : Env) (l : Loc) : Prop :=
  ∃ (ηN ηE : Heap) (s : Sig) (p : l ∉ ηE) (D : ηN.Disjoint (ηE.concat l s p)) (Δ : ChanCtx),
    M = (ηN ✓[D] ηE.concat l s p ⧸ Δ)

lemma Env.Next.not_mem_now {M : Env} {l : Loc} (h : M.Next l) : l ∉ M.now := by
  obtain ⟨ηN, ηE, s, p, D, Δ, rfl⟩ := h
  intro hl
  exact D l (AList.mem_keys.mpr hl)
    (AList.mem_keys.mpr ((AList.mem_concat (p := p)).mpr (.inr rfl)))

/-- An environment has one next signal. -/
lemma Env.Next.unique {M : Env} {l l' : Loc} (h : M.Next l) (h' : M.Next l') : l = l' := by
  obtain ⟨ηN, ηE, s, p, D, Δ, rfl⟩ := h
  obtain ⟨ηN', ηE', s', p', D', Δ', E⟩ := h'
  obtain ⟨-, E', -⟩ := Env.eq_inv E
  exact (AList.concat_inj E').2.1

/-- An environment in which `l` has been processed comes after the step processing `l`. -/
lemma Updates.after {ε₀ M B S : Env} {e : Event} {l : Loc} (UM : ε₀ [e]⇒* M) (hM : M.Next l)
    (R : M [e]⇒ S) (UB : ε₀ [e]⇒* B) (hB : l ∈ B.now) : S [e]⇒* B := by
  rcases Updates.linear UM UB with h | h
  · cases h with
    | nil => exact absurd hB hM.not_mem_now
    | cons R' Rs =>
        obtain rfl := Update.determ R R'
        exact Rs
  · exact absurd (AList.le.mem h.incr_now hB) hM.not_mem_now

/-- **What the update step processing `l` does**, from `M` to `S`; `A` is where `l`'s stored
tail has just advanced (`M` if it did not tick). -/
structure StepFacts (η : Heap) (e : Event) (l : Loc) (M A S : Env) : Prop where
  next : M.Next l
  step : M [e]⇒ S
  mem : l ∈ S.now
  nowA : A.now.le (S.now.below l)
  chansA : A.chans.le S.chans
  growN : M.now.le A.now
  growC : M.chans.le A.chans
  disj : ∀ x, x ∈ A.now → x ∉ M.earlier
  kept : ∀ s, η.lookup l = some s → s.tail.ticked M.now e.chan = false →
    S.now.lookup l = some { s with ticked := false }
  upd : ∀ s, η.lookup l = some s → s.tail.ticked M.now e.chan = true →
    ∃ l' s', (s.tail, M) [e]⇘ (MVal.loc l', A) ∧ A.now.lookup l' = some s' ∧
      S.now.lookup l = some (s'.tickAt A.now l')

lemma StepFacts.of_step {η : Heap} {e : Event} {l : Loc} {ηN ηE : Heap} {s : Sig} {p : l ∉ ηE}
    {D : ηN.Disjoint (ηE.concat l s p)} {Δ : ChanCtx} {S : Env} (hs : η.lookup l = some s)
    (R : (ηN ✓[D] ηE.concat l s p ⧸ Δ) [e]⇒ S) :
    ∃ A, StepFacts η e l (ηN ✓[D] ηE.concat l s p ⧸ Δ) A S := by
  obtain ⟨A₀, hd, b, tl⟩ := s
  by_cases Ch : tl.ticked ηN e.chan
  · obtain ⟨ηN', l', Δ', s', p', D', D'', Adv, L', rfl⟩ := Update.adv_inv R Ch
    refine ⟨ηN' ✓[D'] ηE.concat l ⟨A₀, hd, b, tl⟩ p ⧸ Δ', ⟨_, _, _, _, _, _, rfl⟩, R,
      mem_now_of_lookup (AList.lookup_cons l _ ηN' p'), ?_, AList.refl _, Adv.incr.store.now,
      Adv.incr.chans, fun x hx hE => D' x (AList.mem_keys.mpr hx) (AList.mem_keys.mpr hE),
      fun s hs' h => ?_, fun s hs' _ => ?_⟩
    · show ηN'.le (Heap.below (ηN'.cons l _ p') l)
      rw [Heap.below_cons]
    · rw [hs, Option.some.injEq] at hs'
      subst hs'
      simp only [Env.now] at h
      rw [h] at Ch
      exact absurd Ch (by simp)
    · rw [hs, Option.some.injEq] at hs'
      subst hs'
      exact ⟨l', s', Adv, L', AList.lookup_cons l _ ηN' p'⟩
  · obtain ⟨p', D', rfl⟩ := Update.skip_inv R Ch
    refine ⟨ηN ✓[D] ηE.concat l ⟨A₀, hd, b, tl⟩ p ⧸ Δ, ⟨_, _, _, _, _, _, rfl⟩, R,
      mem_now_of_lookup (AList.lookup_cons l _ ηN p'), ?_, AList.refl _, AList.refl _, AList.refl _,
      fun x hx hE => D x (AList.mem_keys.mpr hx) (AList.mem_keys.mpr hE),
      fun s hs' _ => ?_, fun s hs' h => ?_⟩
    · show ηN.le (Heap.below (ηN.cons l _ p') l)
      rw [Heap.below_cons]
    · rw [hs, Option.some.injEq] at hs'
      subst hs'
      exact AList.lookup_cons l _ ηN p'
    · rw [hs, Option.some.injEq] at hs'
      subst hs'
      simp only [Env.now] at h
      exact absurd h Ch
