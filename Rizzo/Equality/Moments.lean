import Rizzo.Equality.Ownership

/-!
One machine's part in a tick, for the construction of tick worlds: the
**moment** `m l` at which signal `l` is next to be processed, and the
environment `a l` after its stored tail advanced.
-/

open Typ

namespace Equality

------------------------------------
-- One machine's part in a tick    --
------------------------------------

/-- **One machine's part in a tick**, by the moments `m` of its signals and
the environments `a` after their stored tails advanced: moments are tick
environments past every older signal, and of two signals one has advanced
when the other is processed. -/
structure Side (ε : Env) (o : Option Event) (m a : Loc → Env) : Prop where
  tick : ∀ l ∈ ε.now, ∀ ε' : Env, ε'.now.le (ε.now.below l) → ε'.chans.le ε.chans →
    MTick ε' o (m l)
  typed : ∀ l ∈ ε.now, ⊢ m l ⦂Env
  older : ∀ l ∈ ε.now, ∀ l' ∈ ε.now.below l, Past ε o m a l' (m l)
  grow : ∀ l ∈ ε.now, (m l).now.le (a l).now ∧ (m l).chans.le (a l).chans
  total : ∀ l ∈ ε.now, ∀ l' ∈ ε.now, l ≠ l' →
    ((a l).now.le (m l').now ∧ (a l).chans.le (m l').chans) ∨
    ((a l').now.le (m l).now ∧ (a l').chans.le (m l).chans)
  old : ∀ l ∈ ε.now, ∀ x ∈ ε.now, x ∈ (a l).now → x ∈ (m l).now
  chans : ∀ l ∈ ε.now, ε.chans.le (m l).chans


/-- An environment reached after the step that processes `l` is past `l`. -/
lemma StepFacts.past {ε : Env} {η e l M A S P₀ P} {m a : Loc → Env} : ε.now.le η →
    StepFacts η e l M A S → m l = M → a l = A → S [e]⇒* P₀ → Extend P₀ P →
    Past ε (some e) m a l P := by
  intro hη F hm ha U X
  have hle : S.now.le P.now := U.incr_now.trans X.incr.store.now
  have hlk : P.now.lookup l = S.now.lookup l := AList.lookup_eq_of_le_mem hle F.mem
  refine ⟨AList.le.mem hle F.mem, ?_, ?_, fun {s} hs => ?_, fun {s} hs h => ?_,
    fun {s e'} hs he h => ?_⟩
  · rw [ha]; exact F.nowA.trans (Heap.below_mono hle)
  · rw [ha]; exact F.chansA.trans (U.incr_chans.trans X.incr.chans)
  · have hs' := AList.le.lookup hη hs
    rw [hm]
    show (MVal.tail l).ticked P.now e.chan = s.tail.ticked M.now e.chan
    cases h : s.tail.ticked M.now e.chan
    · have lk := hlk.trans (F.kept s hs' h)
      simp [MVal.ticked, MVal.tail, Term.ticked, lk]
    · obtain ⟨l', s', -, -, lk'⟩ := F.upd s hs' h
      have lk := hlk.trans lk'
      simp [MVal.ticked, MVal.tail, Term.ticked, lk, Sig.tickAt]
  · rw [hm] at h
    exact ⟨false, hlk.trans (F.kept s (AList.le.lookup hη hs) h)⟩
  · obtain rfl := Option.some.inj he
    rw [hm] at h
    obtain ⟨l', s', Adv, L', lk'⟩ := F.upd s (AList.le.lookup hη hs) h
    rw [hm, ha]
    exact ⟨l', s', Adv, L', hlk.trans lk'⟩

/-- **A machine that reacts to an event has moments**; its final environment
is past each signal. -/
theorem RTick.side {ε εF : Env} {e} : RTick ε e εF → (∀ l ∈ ε.now, l ∈ εF.now) →
    ∃ m a : Loc → Env, Side ε (some e) m a ∧ ∀ l ∈ ε.now, Past ε (some e) m a l εF := by
  intro T hP
  obtain ⟨η, Δ, D, ε₁, hη, hΔ, Tη, He, U, X⟩ := T
  have henv₀ : ⊢ (∅ ✓[D] η ⧸ Δ) ⦂Env := IsEnv.start Tη
  have key : ∀ l, ∃ M A S : Env, l ∈ ε.now →
      ((∅ ✓[D] η ⧸ Δ) [e]⇒* M) ∧ (S [e]⇒* ε₁) ∧ StepFacts η e l M A S := by
    intro l
    by_cases hl : l ∈ ε.now
    · obtain ⟨ηN, ηE, s, p, D', Δ', ε₂, U₁, hs, R, U₂, -, -⟩ :=
        Updates.processed U X (AList.le.mem hη hl) (hP l hl)
      obtain ⟨A, F⟩ := StepFacts.of_step hs R
      exact ⟨_, A, ε₂, fun _ => ⟨U₁, U₂, F⟩⟩
    · exact ⟨∅ ✓[D] η ⧸ Δ, ∅ ✓[D] η ⧸ Δ, ∅ ✓[D] η ⧸ Δ, fun h => absurd h hl⟩
  choose m a st hk using key
  have hold : ∀ l ∈ ε.now, ∀ l' ∈ ε.now.below l, l' ∈ (m l).now := by
    intro l hl l' hl'
    obtain ⟨U₁, -, F⟩ := hk l hl
    obtain ⟨ηN, ηE, s, p, D', Δ', E⟩ := F.next
    rw [E] at U₁ ⊢
    have hpre := EarlierPrefix.preserves U₁ EarlierPrefix.start
    have htc := TickConsistent.preserves Tη U₁ EarlierPrefix.start TickConsistent.start (e := e)
    exact TickConsistent.below_now hpre htc l' (AList.le.mem (Heap.below_mono hη) hl')
  have hord : ∀ l ∈ ε.now, ∀ l' ∈ ε.now, l ≠ l' → ((st l) [e]⇒* (m l')) ∨ ((st l') [e]⇒* (m l)) := by
    intro l hl l' hl' hne
    obtain ⟨U₁, -, F⟩ := hk l hl
    obtain ⟨U₁', -, F'⟩ := hk l' hl'
    rcases Updates.linear U₁ U₁' with h | h
    · rcases Updates.eq_or_step h with E | ⟨S, R, Rs⟩
      · exact absurd (F.next.unique (E ▸ F'.next)) hne
      · obtain rfl := Update.determ R F.step
        exact .inl Rs
    · rcases Updates.eq_or_step h with E | ⟨S, R, Rs⟩
      · exact absurd (F.next.unique (E ▸ F'.next)) hne
      · obtain rfl := Update.determ R F'.step
        exact .inr Rs
  refine ⟨m, a, ⟨fun l hl ε' h hc => ?_, fun l hl => ?_, fun l hl l' hl' => ?_, fun l hl => ?_,
    fun l hl l' hl' hne => ?_, fun l hl x hx hxa => ?_, fun l hl => ?_⟩, fun l hl => ?_⟩
  · exact ⟨η, Δ, D, m l, h.trans (Heap.below_le.trans hη), hc.trans hΔ, Tη, He, (hk l hl).1, .done⟩
  · exact Updates.preserve He henv₀ (hk l hl).1
  · have hl'ε : l' ∈ ε.now := AList.le.mem Heap.below_le hl'
    obtain ⟨U₁', -, F'⟩ := hk l' hl'ε
    exact StepFacts.past hη F' rfl rfl
      (Updates.after U₁' F'.next F'.step (hk l hl).1 (hold l hl l' hl')) .done
  · exact ⟨(hk l hl).2.2.growN, (hk l hl).2.2.growC⟩
  · have F := (hk l hl).2.2
    have F' := (hk l' hl').2.2
    rcases hord l hl l' hl' hne with h | h
    · exact .inl ⟨F.nowA.trans (Heap.below_le.trans h.incr_now), F.chansA.trans h.incr_chans⟩
    · exact .inr ⟨F'.nowA.trans (Heap.below_le.trans h.incr_now), F'.chansA.trans h.incr_chans⟩
  · obtain ⟨U₁, -, F⟩ := hk l hl
    rcases Updates.mem_store U₁ x (.inr (AList.le.mem hη hx)) with h | h
    · exact h
    · exact absurd h (F.disj x hxa)
  · exact hΔ.trans (hk l hl).1.incr_chans
  · obtain ⟨-, U₂, F⟩ := hk l hl
    exact StepFacts.past hη F rfl rfl U₂ X

/-- **A machine that receives no event has moments**: its heap below each signal. -/
theorem Idle.side {ε εF : Env} : Idle ε εF → ⊢ εF ⦂Env →
    ∃ m a : Loc → Env, Side ε none m a ∧ ∀ l ∈ ε.now, Past ε none m a l εF := by
  intro I hF
  have hE : εF.earlier = ∅ := I.earlier
  have hmem : ∀ l ∈ ε.now, l ∈ εF.now := fun l hl => AList.le.mem I.now_le hl
  have hpast : ∀ l' ∈ ε.now, ∀ P : Env, l' ∈ P.now → P.now.le εF.now →
      (εF.now.below l').le (P.now.below l') → εF.chans.le P.chans →
      Past ε none (fun l => εF.store.below l ⧸ εF.chans) (fun l => εF.store.below l ⧸ εF.chans)
        l' P := by
    intro l' hl' P hmP hle hb hc
    refine ⟨hmP, hb, hc, fun _ => rfl, fun {s} hs _ => ⟨s.ticked, ?_⟩, fun _ ho _ => by cases ho⟩
    have h₁ : εF.now.lookup l' = some s := I.lookup hs
    have h₂ : εF.now.lookup l' = P.now.lookup l' := AList.lookup_eq_of_le_mem hle hmP
    rw [← h₂, h₁]
  refine ⟨fun l => εF.store.below l ⧸ εF.chans, fun l => εF.store.below l ⧸ εF.chans,
    ⟨fun l hl ε' h hc => ?_, fun l hl => ?_, fun l hl l' hl' => ?_, fun l hl => ?_,
      fun l hl l' hl' hne => ?_, fun l hl x hx hxa => hxa, fun l hl => I.chans_le⟩,
    fun l hl => ?_⟩
  · obtain ⟨⟨N, E, D₀⟩, Δ₀⟩ := εF
    simp only [Env.earlier] at hE
    subst hE
    exact ⟨N.below l, (Store.below ⟨N, ∅, D₀⟩ l).disjoint, Δ₀,
      h.trans (Heap.below_mono I.now_le), hc.trans I.chans_le, .done⟩
  · obtain ⟨s, hs⟩ := AList.exists_lookup_of_mem ((hmem l hl))
    refine ⟨(hF.1.below_inv l s hs).1, ?_⟩
    show ⊢[εF.chans, (εF.now.below l).type] εF.earlier ⦂earlier
    rw [hE]
    exact IsEarlierHeap.nil
  · have h : l' ∈ εF.now.below l := AList.le.mem (Heap.below_mono I.now_le) hl'
    exact hpast l' (AList.le.mem Heap.below_le hl') _ h Heap.below_le
      (by show (εF.now.below l').le ((εF.now.below l).below l'); rw [Heap.below_below h])
      (AList.refl _)
  · exact ⟨AList.refl _, AList.refl _⟩
  · rcases Heap.below_total (hmem l hl) (hmem l' hl') hne with h | h
    · exact .inl ⟨Heap.below_le_below h, AList.refl _⟩
    · exact .inr ⟨Heap.below_le_below h, AList.refl _⟩
  · exact hpast l hl εF (hmem l hl) (AList.refl _) (AList.refl _) (AList.refl _)

/-- **One machine's part in a tick has moments**, once it has processed every signal. -/
theorem MTick.side {ε εF : Env} {o : Option Event} : MTick ε o εF → (∀ l ∈ ε.now, l ∈ εF.now) →
    ⊢ εF ⦂Env → ∃ m a : Loc → Env, Side ε o m a ∧ ∀ l ∈ ε.now, Past ε o m a l εF := by
  intro T hP hF
  cases o with
  | none => exact Idle.side T hF
  | some e => exact RTick.side T hP

end Equality
