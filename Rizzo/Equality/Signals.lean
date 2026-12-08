import Rizzo.Equality.Subst

/-!
Signals across a tick: the relation is stable, one index down, across every tick world
(`VRel.tick`). The case `Sig` uses that the tick world re-establishes the islands'
holders (`World.Linked`, `Reest`).
-/

open Typ

namespace Equality

----------------------------------------------
-- One machine's part in a tick, and signals --
----------------------------------------------

lemma Idle.type_lookup {ε ε' : Env} : Idle ε ε' →
    ∀ l ∈ ε.now, ε'.now.type.lookup l = ε.now.type.lookup l :=
  fun I =>
    fun _ hl => AList.lookup_eq_of_le_mem (Heap.le.type _ _ I.now_le) (Heap.type_fresh.mpr hl)

/-- A machine's part in a tick keeps the types of the signals it has processed. -/
lemma MTick.type_lookup {ε ε' : Env} {o : Option Event} : MTick ε o ε' →
    ∀ l ∈ ε.now, l ∈ ε'.now → ε'.now.type.lookup l = ε.now.type.lookup l := by
  intro T
  cases o with
  | none => exact fun l hl _ => Idle.type_lookup T l hl
  | some e => exact RTick.type_lookup T

/-- **One machine's tick on a signal `a` that reaches `c`** along references: `a` is
updated iff `c` is; if not, `a` keeps its contents (up to its flag) and still
reaches `c`; if so, `a` and `c` hold the same settled contents. -/
theorem MTick.reaches {ε ε' : Env} {o : Option Event} {a c s} : MTick ε o ε' →
    (∀ l ∈ ε.now, l ∈ ε'.now) → ε.now.lookup a = some s → c ∈ ε.now →
    ε.now.Reaches (MVal.tail a) (MVal.tail c) →
    (MVal.tail a).tickedOn ε'.now o = (MVal.tail c).tickedOn ε'.now o ∧
    ((MVal.tail a).tickedOn ε'.now o = false →
      (∃ b, ε'.now.lookup a = some { s with ticked := b }) ∧
        ε'.now.Reaches (MVal.tail a) (MVal.tail c)) ∧
    ((MVal.tail a).tickedOn ε'.now o = true →
      ∃ C, ε'.now.lookup a = some C ∧ ε'.now.lookup c = some C ∧ C.ticked = true ∧
        C.Settled ε'.now) := by
  intro T hP ha hc hr
  cases o with
  | none =>
      have I : Idle ε ε' := T
      refine ⟨rfl, fun _ => ⟨⟨s.ticked, I.lookup ha⟩, hr.mono I.now_le⟩, fun h => ?_⟩
      simp at h
  | some e =>
      have T₀ : RTick ε e ε' := T
      obtain ⟨η, Δ, D, hη, hΔ, Tη, T₁⟩ := RTick.prev T₀
      have ha' : a ∈ ε'.now := hP a (AList.lookup_isSome.mp (by simp [ha]))
      have htk : (MVal.tail a).ticked ε'.now e.chan = (MVal.tail c).ticked ε'.now e.chan :=
        RTick.reaches_ticked T₁ hη hP hr
      refine ⟨htk, fun hf => ?_, fun ht => ?_⟩
      · have hf' : (MVal.tail a).ticked ε'.now e.chan = false := hf
        have hfc : (MVal.tail c).ticked ε'.now e.chan = false := htk ▸ hf'
        refine ⟨?_, RTick.reaches_kept T₁ Tη hη hP hr hfc⟩
        rcases RTick.lookup_processed T₁ Tη (AList.le.lookup hη ha) ha' with
          ⟨lk, -⟩ | ⟨l', η', s', Δ', lk, -⟩
        · exact ⟨false, lk⟩
        · exfalso
          simp [MVal.ticked, MVal.tail, Term.ticked, lk, Sig.tickAt] at hf'
      · have ht' : (MVal.tail a).ticked ε'.now e.chan = true := ht
        exact RTick.reaches_updated T₁ Tη hη hP (AList.le.mem hη hc) (hP c hc) hr (htk ▸ ht')

/-- A signal whose tail has not ticked, as seen at a heap below the next one, keeps its
contents (up to its flag). -/
lemma MTick.kept {ε ε' : Env} {o : Option Event} {η : Heap} {l s} : MTick ε o ε' →
    (∀ x ∈ ε.now, x ∈ ε'.now) → ε.now.lookup l = some s → η.le ε'.now → l ∈ η →
    (MVal.tail l).tickedOn η o = false → ∃ b, ε'.now.lookup l = some { s with ticked := b } := by
  intro T hP hl hη hm nt
  rw [← MVal.tail_tickedOn_le hη hm] at nt
  exact ((MTick.reaches T hP hl (mem_now_of_lookup hl) (.refl _)).2.1 nt).1

/-- **A signal that is never updated**: one reaching a stored tail `never` keeps its
contents (up to its flag) across a tick, and stays static. -/
theorem MTick.static {ε ε' : Env} {o : Option Event} {a s} : MTick ε o ε' →
    (∀ l ∈ ε.now, l ∈ ε'.now) → ε.now.lookup a = some s → ε.now.Static (MVal.tail a) →
    (MVal.tail a).tickedOn ε'.now o = false ∧
      (∃ b, ε'.now.lookup a = some { s with ticked := b }) ∧ ε'.now.Static (MVal.tail a) := by
  intro T hP ha hs
  obtain ⟨c, sc, r, hc, hn⟩ := hs
  have mc : c ∈ ε.now := AList.lookup_isSome.mp (by simp [hc])
  have tkc : (MVal.tail c).tickedOn ε'.now o = false := by
    cases o with
    | none => rfl
    | some e =>
        have T₀ : RTick ε e ε' := T
        show (MVal.tail c).ticked ε'.now e.chan = false
        rw [RTick.tail_ticked T₀ hc (hP c mc), hn]
        simp [MVal.ticked, MVal.never, Term.ticked]
  obtain ⟨ag, nt, -⟩ := MTick.reaches T hP ha mc r
  obtain ⟨-, ntc, -⟩ := MTick.reaches T hP hc mc (.refl _)
  obtain ⟨lk, r'⟩ := nt (ag.trans tkc)
  obtain ⟨⟨b, lkc⟩, -⟩ := ntc tkc
  exact ⟨ag.trans tkc, lk, c, _, r', lkc, hn⟩

/-- A tick keeps the types of the signals it has processed, on the left… -/
lemma Tick.type_lookup₁ {i} {W W' : World} {τ} : Tick i W τ W' →
    ∀ l ∈ W.ε₁.now, l ∈ W'.ε₁.now → W'.ε₁.now.type.lookup l = W.ε₁.now.type.lookup l :=
  fun T => MTick.type_lookup T.tick₁

/-- …and on the right. -/
lemma Tick.type_lookup₂ {i} {W W' : World} {τ} : Tick i W τ W' →
    ∀ l ∈ W.ε₂.now, l ∈ W'.ε₂.now → W'.ε₂.now.type.lookup l = W.ε₂.now.type.lookup l :=
  fun T => MTick.type_lookup T.tick₂

/-- A term typed in a world is typed in every tick world of it, on the left… -/
lemma Tick.typedL {i} {W W' : World} {τ Γ t A} : Tick i W τ W' → Γ ⊢[W.Δ₁, W.ε₁.now.type] t ⦂ A →
    Γ ⊢[W'.Δ₁, W'.ε₁.now.type] t ⦂ A := by
  intro T Tt
  refine (Tt.le (AList.refl _) T.chans₁).heap_congr fun l hl => ?_
  have hl₁ : l ∈ W.ε₁.now := Heap.type_fresh.mp (Tt.locs_sub l hl)
  exact T.type_lookup₁ l hl₁ (T.valid.1 l hl₁)

/-- …and on the right. -/
lemma Tick.typedR {i} {W W' : World} {τ Γ t A} : Tick i W τ W' → Γ ⊢[W.Δ₂, W.ε₂.now.type] t ⦂ A →
    Γ ⊢[W'.Δ₂, W'.ε₂.now.type] t ⦂ A := by
  intro T Tt
  refine (Tt.le (AList.refl _) T.chans₂).heap_congr fun l hl => ?_
  have hl₂ : l ∈ W.ε₂.now := Heap.type_fresh.mp (Tt.locs_sub l hl)
  exact T.type_lookup₂ l hl₂ (T.valid.2 l hl₂)

--------------------------------
-- Signals across a tick      --
--------------------------------

/-- Related values stay related, one index down, in every tick world. -/
def Rel.TickStable (R : Rel) : Prop :=
  ∀ ⦃i W W' τ⦄ ⦃v₁ v₂ : MVal⦄, R (i + 1) W v₁ v₂ → Tick i W τ W' → R i W' v₁ v₂

/-- **Two linked signals across a tick**: either neither is updated and they keep
their contents and stay linked, or both are, with related heads and linked
tails. By the island's re-establishment (`Reest`) and `MTick.reaches`. -/
lemma World.Linked.tick {B i} {W W' : World} {τ : TickEv} {l₁ l₂ s₁ s₂} :
    W.ε₁.now.lookup l₁ = some s₁ → W.ε₂.now.lookup l₂ = some s₂ →
    W.Linked B (MVal.tail l₁) (MVal.tail l₂) → Tick i W τ W' →
    ((∃ b₁, W'.ε₁.now.lookup l₁ = some { s₁ with ticked := b₁ } ∧
        Sig.tickedOn { s₁ with ticked := b₁ } τ.ev₁ = false) ∧
      (∃ b₂, W'.ε₂.now.lookup l₂ = some { s₂ with ticked := b₂ } ∧
        Sig.tickedOn { s₂ with ticked := b₂ } τ.ev₂ = false) ∧
      W'.Linked B (MVal.tail l₁) (MVal.tail l₂)) ∨
    (∃ c₁ c₂ : Sig, W'.ε₁.now.lookup l₁ = some c₁ ∧ W'.ε₂.now.lookup l₂ = some c₂ ∧
      c₁.tickedOn τ.ev₁ = true ∧ c₂.tickedOn τ.ev₂ = true ∧ c₁.type = B ∧ c₂.type = B ∧
      VRel i B W' c₁.head c₂.head ∧ W'.Linked B (MVal.tail l₁) (MVal.tail l₂)) := by
  intro hl₁ hl₂ hlk T
  rcases hlk with ⟨ι, hι, hB, c₁, c₂, m₁, m₂, r₁, r₁', r₂, r₂'⟩ | ⟨st₁, st₂⟩
  · subst hB
    obtain ⟨mh₁, mh₂, ag, nt, tk⟩ := T.reest ι hι
    obtain ⟨sh₁, hh₁⟩ := Option.isSome_iff_exists.mp
      (AList.lookup_isSome.mpr (r₁'.mem_of_mem m₁))
    obtain ⟨sh₂, hh₂⟩ := Option.isSome_iff_exists.mp
      (AList.lookup_isSome.mpr (r₂'.mem_of_mem m₂))
    obtain ⟨agl₁, ntl₁, tkl₁⟩ := MTick.reaches T.tick₁ T.valid.1 hl₁ m₁ r₁
    obtain ⟨agh₁, nth₁, tkh₁⟩ := MTick.reaches T.tick₁ T.valid.1 hh₁ m₁ r₁'
    obtain ⟨agl₂, ntl₂, tkl₂⟩ := MTick.reaches T.tick₂ T.valid.2 hl₂ m₂ r₂
    obtain ⟨agh₂, nth₂, tkh₂⟩ := MTick.reaches T.tick₂ T.valid.2 hh₂ m₂ r₂'
    have e₁ : (MVal.tail l₁).tickedOn W'.ε₁.now τ.ev₁ = (MVal.tail ι.h₁).tickedOn W'.ε₁.now τ.ev₁ :=
      agl₁.trans agh₁.symm
    have e₂ : (MVal.tail l₂).tickedOn W'.ε₂.now τ.ev₂ = (MVal.tail ι.h₂).tickedOn W'.ε₂.now τ.ev₂ :=
      agl₂.trans agh₂.symm
    cases htk : (MVal.tail ι.h₁).tickedOn W'.ε₁.now τ.ev₁ with
    | false =>
        have f₁ : (MVal.tail l₁).tickedOn W'.ε₁.now τ.ev₁ = false := e₁.trans htk
        have f₂ : (MVal.tail l₂).tickedOn W'.ε₂.now τ.ev₂ = false := e₂.trans (ag.symm.trans htk)
        obtain ⟨⟨b₁, lk₁⟩, rl₁⟩ := ntl₁ f₁
        obtain ⟨⟨b₂, lk₂⟩, rl₂⟩ := ntl₂ f₂
        obtain ⟨-, rh₁⟩ := nth₁ htk
        obtain ⟨-, rh₂⟩ := nth₂ (ag.symm.trans htk)
        obtain ⟨ι', hι', hh₁', hh₂', hB'⟩ := nt htk
        refine .inl ⟨⟨b₁, lk₁, ?_⟩, ⟨b₂, lk₂, ?_⟩, .inl ⟨ι', hι', hB', c₁, c₂, T.valid.1 c₁ m₁,
          T.valid.2 c₂ m₂, rl₁, hh₁' ▸ rh₁, rl₂, hh₂' ▸ rh₂⟩⟩
        · rw [← MVal.tail_tickedOn lk₁]; exact f₁
        · rw [← MVal.tail_tickedOn lk₂]; exact f₂
    | true =>
        have t₁ : (MVal.tail l₁).tickedOn W'.ε₁.now τ.ev₁ = true := e₁.trans htk
        have t₂ : (MVal.tail l₂).tickedOn W'.ε₂.now τ.ev₂ = true := e₂.trans (ag.symm.trans htk)
        obtain ⟨Y, d₁, d₂, hY, -, -, lkh₁, lkh₂, ty₁, ty₂, hhd, hLk⟩ := tk htk
        obtain ⟨C₁, lk₁, lkc₁, -, st₁⟩ := tkl₁ t₁
        obtain ⟨C₁', lkh₁', lkc₁', -, -⟩ := tkh₁ htk
        obtain ⟨C₂, lk₂, lkc₂, -, st₂⟩ := tkl₂ t₂
        obtain ⟨C₂', lkh₂', lkc₂', -, -⟩ := tkh₂ (ag.symm.trans htk)
        obtain rfl : C₁ = C₁' := Option.some.inj (lkc₁.symm.trans lkc₁')
        obtain rfl : C₂ = C₂' := Option.some.inj (lkc₂.symm.trans lkc₂')
        obtain rfl : d₁ = C₁ := Option.some.inj (lkh₁.symm.trans lkh₁')
        obtain rfl : d₂ = C₂ := Option.some.inj (lkh₂.symm.trans lkh₂')
        obtain ⟨q₁, -, hq₁, -, -⟩ := st₁
        obtain ⟨q₂, -, hq₂, -, -⟩ := st₂
        have hLk' : W'.Linked ι.B (MVal.tail q₁) (MVal.tail q₂) := by
          rw [hq₁, hq₂] at hLk; exact hLk.mono hY
        refine .inr ⟨d₁, d₂, lk₁, lk₂, ?_, ?_, ty₁, ty₂, VRel.mono hY hhd,
          World.Linked.stepL lk₁ hq₁ (World.Linked.stepR lk₂ hq₂ hLk')⟩
        · rw [← MVal.tail_tickedOn lk₁]; exact t₁
        · rw [← MVal.tail_tickedOn lk₂]; exact t₂
  · -- neither signal is ever updated
    obtain ⟨f₁, ⟨b₁, lk₁⟩, st₁'⟩ := MTick.static T.tick₁ T.valid.1 hl₁ st₁
    obtain ⟨f₂, ⟨b₂, lk₂⟩, st₂'⟩ := MTick.static T.tick₂ T.valid.2 hl₂ st₂
    refine .inl ⟨⟨b₁, lk₁, ?_⟩, ⟨b₂, lk₂, ?_⟩, .inr ⟨st₁', st₂'⟩⟩
    · rw [← MVal.tail_tickedOn lk₁]; exact f₁
    · rw [← MVal.tail_tickedOn lk₂]; exact f₂

/-- Tick stability at `Sig B`, heads from `RB` to `RB'`; the machines agree on whether
the signals were updated. New heads are related at `B`, which `RB'` must contain. -/
lemma Rel.sig_tick {B} {RB RB' : Rel} {i}
    (hB : ∀ ⦃W W' τ⦄ ⦃v₁ v₂ : MVal⦄, RB (i + 1) W v₁ v₂ → Tick i W τ W' → RB' i W' v₁ v₂)
    (hfull : ∀ ⦃W⦄ ⦃v₁ v₂ : MVal⦄, VRel i B W v₁ v₂ → RB' i W v₁ v₂) {W W' τ l₁ l₂} :
    Rel.sig B RB (i + 1) W (MVal.loc l₁) (MVal.loc l₂) → Tick i W τ W' →
    Rel.sig B RB' i W' (MVal.loc l₁) (MVal.loc l₂) ∧
    ∃ s₁ s₂ : Sig, W'.ε₁.now.lookup l₁ = some s₁ ∧ W'.ε₂.now.lookup l₂ = some s₂ ∧
      s₁.tickedOn τ.ev₁ = s₂.tickedOn τ.ev₂ := by
  intro V T
  obtain ⟨l₁', l₂', s₁, s₂, e₁, e₂, hl₁, hl₂, ht₁, ht₂, hhd, hlk⟩ := V
  cases e₁; cases e₂
  rcases World.Linked.tick hl₁ hl₂ hlk T with
    ⟨⟨b₁, lk₁, nb₁⟩, ⟨b₂, lk₂, nb₂⟩, hlk'⟩ | ⟨c₁, c₂, lk₁, lk₂, tk₁, tk₂, ty₁, ty₂, hhd', hlk'⟩
  · exact ⟨⟨l₁, l₂, _, _, rfl, rfl, lk₁, lk₂, ht₁, ht₂, hB hhd T, hlk'⟩, _, _, lk₁, lk₂,
      nb₁.trans nb₂.symm⟩
  · exact ⟨⟨l₁, l₂, _, _, rfl, rfl, lk₁, lk₂, ty₁, ty₂, hfull hhd', hlk'⟩, _, _, lk₁, lk₂,
      tk₁.trans tk₂.symm⟩

lemma Rel.arr_tickStable {T} {RA RB : Rel} : Rel.TickStable (Rel.arr Frame.std T RA RB) := by
  intro i W W' τ v₁ v₂ V Tk
  rw [Rel.arr_def] at V
  obtain ⟨_, _, _, _, _, _, _, htk⟩ := V
  exact htk i (Nat.lt_succ_self i) τ W' Tk

lemma Rel.laterA_tickStable {A} {R : Rel} : Rel.TickStable (Rel.laterA Frame.std A R) := by
  intro i W W' τ v₁ v₂ V T
  rw [Rel.laterA_def] at V
  obtain ⟨_, _, _, _, _, _, hobl⟩ := V
  exact (hobl i (Nat.lt_succ_self i) τ W' T).2

lemma Rel.laterE_tickStable {A} {R : Rel} : Rel.TickStable (Rel.laterE Frame.std A R) := by
  intro i W W' τ v₁ v₂ V T
  rw [Rel.laterE_def] at V
  exact (V.2.2 i (Nat.lt_succ_self i) τ W' T).2.2

/-- Entrywise: same types, smaller relations, and `i + 1` in `σ` goes to `i` in `σ'`
across every tick. -/
def SemEnv.TickTo (i : Nat) (σ σ' : SemEnv) : Prop :=
  List.Forall₂ (fun E E' : SemTy => E.type = E'.type ∧ Rel.Le E.rel E'.rel ∧
    ∀ ⦃W W' τ⦄ ⦃v₁ v₂ : MVal⦄, E.rel (i + 1) W v₁ v₂ → Tick i W τ W' → E'.rel i W' v₁ v₂) σ σ'

lemma SemEnv.TickTo.le {i} {σ σ' : SemEnv} : SemEnv.TickTo i σ σ' → SemEnv.Le σ σ' := by
  intro h
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hE _ ih => exact List.Forall₂.cons (And.intro hE.1 hE.2.1) ih

lemma SemEnv.TickTo.get {i : Nat} {σ σ' : SemEnv} (h : SemEnv.TickTo i σ σ') {k : Nat} {E : SemTy}
    (hk : σ[k]? = some E) : ∃ E', σ'[k]? = some E' ∧
      ∀ ⦃W W' τ⦄ ⦃v₁ v₂ : MVal⦄, E.rel (i + 1) W v₁ v₂ → Tick i W τ W' → E'.rel i W' v₁ v₂ := by
  induction h generalizing k with
  | nil => simp at hk
  | cons hE _ ih =>
      cases k with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk
          exact ⟨_, rfl, hE.2.2⟩
      | succ k => simpa using ih (by simpa using hk)

/-- **Across a tick, from `σ` into `σ'`** (`SemEnv.TickTo`), where `σ'` is full
(`SemTy.Full`), so it relates the new heads of updated signals. At a μ-type by
Park induction; the source's entry for the μ variable need not be full. -/
theorem VRelE.tick_to {i : Nat} {A : Typ} : ∀ {σ σ' : SemEnv}, A.Wf σ.length →
    SemEnv.TickTo i σ σ' → (∀ T ∈ σ'.types, T.Closed) → SemEnv.All SemTy.Full σ' →
    ∀ ⦃W W' τ⦄ ⦃v₁ v₂ : MVal⦄, VRelE A σ (i + 1) W v₁ v₂ → Tick i W τ W' →
      VRelE A σ' i W' v₁ v₂ := by
  have h0 : ∀ {ρ ρ' : SemEnv}, ∀ k, k < 0 → ρ[k]? = ρ'[k]? :=
    fun k hk => absurd hk (Nat.not_lt_zero k)
  induction A with
  | unit => intro σ σ' _ _ _ _ W W' τ v₁ v₂ V _; rw [VRelE.unit_eq] at V ⊢; exact V
  | chan A _ =>
      intro σ σ' _ h _ _ W W' τ v₁ v₂ V T
      rw [VRelE.chan_eq] at V ⊢
      obtain ⟨κ₁, κ₂, h₁, h₂, hb, hκ₁, hκ₂⟩ := V
      rw [← h.le.types]
      exact ⟨κ₁, κ₂, h₁, h₂, T.bij hb, AList.le.lookup T.chans₁ hκ₁, AList.le.lookup T.chans₂ hκ₂⟩
  | var n =>
      intro σ σ' _ h _ _ W W' τ v₁ v₂ V T
      rw [VRelE.var_def] at V ⊢
      obtain ⟨E, hE, V⟩ := V
      obtain ⟨E', hE', hT⟩ := h.get hE
      exact ⟨E', hE', hT V T⟩
  | prod A B ihA ihB =>
      intro σ σ' hw h hc hf W W' τ v₁ v₂ V T
      cases hw with | prod WA WB =>
      rw [VRelE.prod_eq] at V ⊢
      obtain ⟨a₁, a₂, b₁, b₂, e₁, e₂, VA, VB⟩ := V
      exact ⟨a₁, a₂, b₁, b₂, e₁, e₂, ihA WA h hc hf VA T, ihB WB h hc hf VB T⟩
  | sum A B ihA ihB =>
      intro σ σ' hw h hc hf W W' τ v₁ v₂ V T
      cases hw with | sum WA WB =>
      rw [VRelE.sum_eq] at V ⊢
      rcases V with ⟨a₁, a₂, e₁, e₂, VA⟩ | ⟨b₁, b₂, e₁, e₂, VB⟩
      · exact .inl ⟨a₁, a₂, e₁, e₂, ihA WA h hc hf VA T⟩
      · exact .inr ⟨b₁, b₂, e₁, e₂, ihB WB h hc hf VB T⟩
  | arr A B _ _ =>
      intro σ σ' hw h hc hf W W' τ v₁ v₂ V T
      have hw' : (A ⟶ B).Wf σ'.length := by rw [← h.le.length]; exact hw
      cases hw with | arr WA WB =>
      rw [VRelE.arr_eq] at V
      have V' := Rel.arr_tickStable V T
      rw [h.le.types, VRelE.congr (ρ' := σ') WA h0] at V'
      rw [VRelE.arr_eq]
      exact Rel.arr_le (VRelE.env_mono WB h.le) V'
  | delayA A _ =>
      intro σ σ' hw h hc hf W W' τ v₁ v₂ V T
      cases hw with | delayA WA =>
      rw [VRelE.delayA_eq] at V
      have V' := Rel.laterA_tickStable V T
      rw [h.le.types, VRelE.congr (ρ' := σ') WA h0] at V'
      rw [VRelE.delayA_eq]; exact V'
  | delayE A _ =>
      intro σ σ' hw h hc hf W W' τ v₁ v₂ V T
      cases hw with | delayE WA =>
      rw [VRelE.delayE_eq] at V
      have V' := Rel.laterE_tickStable V T
      rw [h.le.types, VRelE.congr (ρ' := σ') WA h0] at V'
      rw [VRelE.delayE_eq]; exact V'
  | sig B ihB =>
      intro σ σ' hw h hc hf W W' τ v₁ v₂ V T
      cases hw with | sig WB =>
      have WB' : B.Wf σ'.length := by rw [← h.le.length]; exact WB
      rw [VRelE.sig_eq] at V ⊢
      obtain ⟨l₁, l₂, -, -, rfl, rfl, -⟩ := Rel.sig_def.mp V
      rw [← h.le.types]
      refine (Rel.sig_tick (fun _ _ _ _ _ Vh Th => ihB WB h hc hf Vh Th) ?_ V T).1
      intro W₀ u₁ u₂ Vu
      rw [h.le.types] at Vu
      exact VRelE.full WB' hc hf Vu
  | mu F ihF =>
      intro σ σ' hw h hc hf W W' τ v₁ v₂ V T
      have hw' : (μ F).Wf σ'.length := by rw [← h.le.length]; exact hw
      refine VRelE.mu_def.mpr ⟨hw', ?_⟩
      have hF := hw.mu_body
      let L := Rel.lfp (muΦ F σ)
      let L' := Rel.lfp (muΦ F σ')
      -- where a value is after the tick, over the target
      let Q : Rel := fun k W₀ u₁ u₂ => k = i + 1 → ∀ τ' W₁, Tick i W₀ τ' W₁ → L' i W₁ u₁ u₂
      have hLL' : Rel.Le L L' := by
        intro k W₀ u₁ u₂ hu
        exact (VRelE.mu_def.mp (VRelE.env_mono hw h.le (VRelE.mu_def.mpr ⟨hw, hu⟩))).2
      have hT : ((μ F).substAll σ'.types).Closed := Typ.substAll_Wf_closed (by simpa using hw') hc
      refine VRelE.mu_induct (P := Q) (fun _ Ha hk τ' W₁ T' => ?_) V rfl τ W' T
      subst hk
      have hto : SemEnv.TickTo i (⟨(μ F).substAll σ.types, Rel.inf L Q⟩ :: σ)
          (⟨(μ F).substAll σ'.types, L'⟩ :: σ') :=
        .cons ⟨by rw [h.le.types], fun _ _ _ _ x => hLL' x.1,
          fun _ _ _ _ _ x Tx => x.2 rfl _ _ Tx⟩ h
      have hc' : ∀ T ∈ SemEnv.types (⟨(μ F).substAll σ'.types, L'⟩ :: σ'), T.Closed := by
        intro T hT'
        rcases List.mem_cons.mp hT' with rfl | hT'
        · exact hT
        · exact hc T hT'
      have hf' : SemEnv.All SemTy.Full (⟨(μ F).substAll σ'.types, L'⟩ :: σ') := by
        refine SemEnv.All.cons ?_ hf
        intro k W₂ b₁ b₂ Vb
        exact (VRelE.mu_def.mp (VRelE.full hw' hc hf Vb)).2
      have Ha' := ihF (by simpa using hF) hto hc' hf' Ha T'
      rw [h.le.types]
      exact Rel.lfp_fold (muΦ_mono hw'.mu_body) ⟨_, _, rfl, rfl, Ha'⟩

/-- **Tick stability**: related values stay related, one index down, in every tick
world. -/
theorem VRel.tick {A} :
    ∀ {i W W' τ} {v₁ v₂ : MVal},
    VRel (i + 1) A W v₁ v₂ → Tick i W τ W' → VRel i A W' v₁ v₂ := by
  induction A with
  | unit => intro i W W' τ v₁ v₂ V _; rw [VRel.unit_def] at V ⊢; exact V
  | chan A _ =>
      intro i W W' τ v₁ v₂ V T
      rw [VRel.chan_def] at V ⊢
      obtain ⟨κ₁, κ₂, h₁, h₂, hb, hκ₁, hκ₂⟩ := V
      exact ⟨κ₁, κ₂, h₁, h₂, T.bij hb, AList.le.lookup T.chans₁ hκ₁, AList.le.lookup T.chans₂ hκ₂⟩
  | var n => intro i W W' τ v₁ v₂ V _; exact absurd V (by simp)
  | prod A B ihA ihB =>
      intro i W W' τ v₁ v₂ V T
      rw [VRel.prod_def] at V ⊢
      obtain ⟨a₁, a₂, b₁, b₂, e₁, e₂, VA, VB⟩ := V
      exact ⟨a₁, a₂, b₁, b₂, e₁, e₂, ihA VA T, ihB VB T⟩
  | sum A B ihA ihB =>
      intro i W W' τ v₁ v₂ V T
      rw [VRel.sum_def] at V ⊢
      rcases V with ⟨a₁, a₂, e₁, e₂, VA⟩ | ⟨b₁, b₂, e₁, e₂, VB⟩
      · exact .inl ⟨a₁, a₂, e₁, e₂, ihA VA T⟩
      · exact .inr ⟨b₁, b₂, e₁, e₂, ihB VB T⟩
  | arr A B _ _ =>
      intro i W W' τ v₁ v₂ V T
      rw [VRel, VRelE.nil_arr] at V ⊢
      exact Rel.arr_tickStable V T
  | delayA A _ =>
      intro i W W' τ v₁ v₂ V T
      rw [VRel, VRelE.nil_delayA] at V ⊢
      exact Rel.laterA_tickStable V T
  | delayE A _ =>
      intro i W W' τ v₁ v₂ V T
      rw [VRel, VRelE.nil_delayE] at V ⊢
      exact Rel.laterE_tickStable V T
  | sig B ihB =>
      intro i W W' τ v₁ v₂ V T
      rw [VRel, VRelE.nil_sig] at V ⊢
      obtain ⟨l₁, l₂, -, -, rfl, rfl, -⟩ := Rel.sig_def.mp V
      exact (Rel.sig_tick (fun _ _ _ _ _ Vh Th => ihB Vh Th) (fun _ _ _ Vh => Vh) V T).1
  | mu F _ =>
      intro i W W' τ v₁ v₂ V T
      exact VRelE.tick_to (σ := []) (σ' := []) (VRelE.mu_wf V) .nil (by simp) SemEnv.All.nil V T

/-- **Signals across a tick** stay related; the machines agree on whether they were
updated. -/
theorem VRel.sig_tick {B i W W' τ l₁ l₂} :
    VRel (i + 1) (.sig B) W (MVal.loc l₁) (MVal.loc l₂) → Tick i W τ W' →
    VRel i (.sig B) W' (MVal.loc l₁) (MVal.loc l₂) ∧
    ∃ s₁ s₂ : Sig, W'.ε₁.now.lookup l₁ = some s₁ ∧ W'.ε₂.now.lookup l₂ = some s₂ ∧
      s₁.tickedOn τ.ev₁ = s₂.tickedOn τ.ev₂ := by
  intro V T
  rw [VRel, VRelE.nil_sig] at V
  rw [VRel, VRelE.nil_sig]
  exact Rel.sig_tick (fun _ _ _ _ _ Vh Th => VRel.tick Vh Th) (fun _ _ _ Vh => Vh) V T

lemma CRel.tick {i Γ W W' τ γ₁ γ₂} :
    CRel (i + 1) Γ W γ₁ γ₂ → Tick i W τ W' → CRel i Γ W' γ₁ γ₂ := by
  intro C
  induction C with
  | nil => exact fun _ => .nil
  | cons V _ ih => exact fun T => .cons (V.tick T) (ih T)

--------------------------------
-- `tail` and `watch`         --
--------------------------------

/-- Related signals are well typed, at any type. -/
lemma VRel.sig_typed {B i W l₁ l₂} :
    VRel i (.sig B) W (MVal.loc l₁) (MVal.loc l₂) →
    (⊢[W.Δ₁, W.ε₁.now.type] Term.loc l₁ ⦂ .sig B) ∧
      (⊢[W.Δ₂, W.ε₂.now.type] Term.loc l₂ ⦂ .sig B) := by
  intro V
  obtain ⟨m₁, m₂, s₁, s₂, e₁, e₂, hl₁, hl₂, ht₁, ht₂, -⟩ := VRel.sig_def.mp V
  cases e₁; cases e₂
  refine ⟨.loc ?_, .loc ?_⟩ <;> simp [Heap.type_lookup, hl₁, hl₂, ht₁, ht₂]

/-- **The tails of two linked signals**, whatever their heads, are related delayed
computations. -/
theorem VRel.tail_of_linked {B} :
    ∀ {i W} {l₁ l₂ : Loc} {s₁ s₂ : Sig},
    W.ε₁.now.lookup l₁ = some s₁ → W.ε₂.now.lookup l₂ = some s₂ → s₁.type = B → s₂.type = B →
    W.Linked B (MVal.tail l₁) (MVal.tail l₂) →
    VRel i (Ⓔ (.sig B)) W (MVal.tail l₁) (MVal.tail l₂) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
      intro W l₁ l₂ s₁ s₂ hl₁ hl₂ ht₁ ht₂ hlk
      have T₁ : ⊢[W.Δ₁, W.ε₁.now.type] Term.loc l₁ ⦂ .sig B :=
        .loc (by simp [Heap.type_lookup, hl₁, ht₁])
      have T₂ : ⊢[W.Δ₂, W.ε₂.now.type] Term.loc l₂ ⦂ .sig B :=
        .loc (by simp [Heap.type_lookup, hl₂, ht₂])
      refine VRel.delayE_def.mpr ⟨.tail T₁, .tail T₂, fun j hj τ W' T => ?_⟩
      rcases World.Linked.tick hl₁ hl₂ hlk T with
        ⟨⟨b₁, lk₁, nb₁⟩, ⟨b₂, lk₂, nb₂⟩, hlk'⟩ |
        ⟨c₁, c₂, lk₁, lk₂, tk₁, tk₂, ty₁, ty₂, hhd, hlk'⟩
      · have f₁ : (MVal.tail l₁).tickedOn W'.ε₁.now τ.ev₁ = false := by
          rw [MVal.tail_tickedOn lk₁]; exact nb₁
        have f₂ : (MVal.tail l₂).tickedOn W'.ε₂.now τ.ev₂ = false := by
          rw [MVal.tail_tickedOn lk₂]; exact nb₂
        refine ⟨f₁.trans f₂.symm, fun e₁ e₂ hτ h => ?_, ih j hj lk₁ lk₂ ht₁ ht₂ hlk'⟩
        subst hτ
        exact absurd (f₁.symm.trans h) (by decide)
      · refine ⟨by rw [MVal.tail_tickedOn lk₁, MVal.tail_tickedOn lk₂, tk₁, tk₂],
          fun _ _ _ _ => ⟨_, _, W', World.ExtW.refl T.wf, .tail, .tail, ?_⟩,
          ih j hj lk₁ lk₂ ty₁ ty₂ hlk'⟩
        exact VRel.sig_def.mpr ⟨l₁, l₂, c₁, c₂, rfl, rfl, lk₁, lk₂, ty₁, ty₂, hhd, hlk'⟩

/-- **`tail l` of two related signals** are related delayed computations. -/
theorem VRel.tail_loc {B} :
    ∀ {i W} {l₁ l₂ : Loc},
    VRel i (.sig B) W (MVal.loc l₁) (MVal.loc l₂) →
    VRel i (Ⓔ (.sig B)) W (MVal.tail l₁) (MVal.tail l₂) := by
  intro i W l₁ l₂ V
  obtain ⟨_, _, s₁, s₂, e₁, e₂, hl₁, hl₂, ht₁, ht₂, -, hlk⟩ := VRel.sig_def.mp V
  cases e₁; cases e₂
  exact VRel.tail_of_linked hl₁ hl₂ ht₁ ht₂ hlk

/-- **`watch l` of two linked signals**, whatever their heads, are related delayed
computations. -/
theorem VRel.watch_of_linked {B} :
    ∀ {i W} {l₁ l₂ : Loc} {s₁ s₂ : Sig},
    W.ε₁.now.lookup l₁ = some s₁ → W.ε₂.now.lookup l₂ = some s₂ → s₁.type = B ⨁ 𝟭 →
    s₂.type = B ⨁ 𝟭 → W.Linked (B ⨁ 𝟭) (MVal.tail l₁) (MVal.tail l₂) →
    VRel i (Ⓔ B) W (MVal.watch l₁) (MVal.watch l₂) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
      intro W l₁ l₂ s₁ s₂ hl₁ hl₂ ht₁ ht₂ hlk
      have T₁ : ⊢[W.Δ₁, W.ε₁.now.type] Term.loc l₁ ⦂ .sig (B ⨁ 𝟭) :=
        .loc (by simp [Heap.type_lookup, hl₁, ht₁])
      have T₂ : ⊢[W.Δ₂, W.ε₂.now.type] Term.loc l₂ ⦂ .sig (B ⨁ 𝟭) :=
        .loc (by simp [Heap.type_lookup, hl₂, ht₂])
      refine VRel.delayE_def.mpr ⟨.watch T₁, .watch T₂, fun j hj τ W' T => ?_⟩
      rcases World.Linked.tick hl₁ hl₂ hlk T with
        ⟨⟨b₁, lk₁, nb₁⟩, ⟨b₂, lk₂, nb₂⟩, hlk'⟩ |
        ⟨c₁, c₂, lk₁, lk₂, tk₁, tk₂, ty₁, ty₂, hhd, hlk'⟩
      · -- neither is updated
        have f₁ : (MVal.watch l₁).tickedOn W'.ε₁.now τ.ev₁ = false := by
          rw [MVal.watch_tickedOn lk₁, nb₁, Bool.false_and]
        have f₂ : (MVal.watch l₂).tickedOn W'.ε₂.now τ.ev₂ = false := by
          rw [MVal.watch_tickedOn lk₂, nb₂, Bool.false_and]
        refine ⟨f₁.trans f₂.symm, fun e₁ e₂ hτ h => ?_, ih j hj lk₁ lk₂ ht₁ ht₂ hlk'⟩
        subst hτ
        exact absurd (f₁.symm.trans h) (by decide)
      · -- both are, with related heads: both `in1` deliver, both `in2` keep watching
        refine ⟨?_, fun e₁ e₂ hτ htk => ?_, ih j hj lk₁ lk₂ ty₁ ty₂ hlk'⟩
        · rw [MVal.watch_tickedOn lk₁, MVal.watch_tickedOn lk₂, tk₁, tk₂]
          rcases VRel.sum_def.mp hhd with ⟨a₁, a₂, h₁, h₂, -⟩ | ⟨b₁, b₂, h₁, h₂, -⟩ <;>
            simp [h₁, h₂]
        · subst hτ
          have hs₂ : c₂.ticked = true := tk₂
          rcases VRel.sum_def.mp hhd with ⟨a₁, a₂, h₁, h₂, Va⟩ | ⟨b₁, b₂, h₁, h₂, -⟩
          · exact ⟨a₁, a₂, W', World.ExtW.refl T.wf, .watch lk₁ tk₁ h₁, .watch lk₂ hs₂ h₂, Va⟩
          · exfalso
            simp [MVal.ticked, MVal.watch, Term.ticked, lk₁, h₁, MVal.in2, Term.isSome] at htk

/-- **`watch l` of two related signals** are related delayed computations. -/
theorem VRel.watch_loc {B} :
    ∀ {i W} {l₁ l₂ : Loc},
    VRel i (.sig (B ⨁ 𝟭)) W (MVal.loc l₁) (MVal.loc l₂) →
    VRel i (Ⓔ B) W (MVal.watch l₁) (MVal.watch l₂) := by
  intro i W l₁ l₂ V
  obtain ⟨_, _, s₁, s₂, e₁, e₂, hl₁, hl₂, ht₁, ht₂, -, hlk⟩ := VRel.sig_def.mp V
  cases e₁; cases e₂
  exact VRel.watch_of_linked hl₁ hl₂ ht₁ ht₂ hlk

end Equality
