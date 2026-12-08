import AsyncRaTT.Embedding.Properties

/-!
The logical relation at the tail of a signal, which the translation of `out`
produces.
-/

namespace ToRizzo

------------------------------------------------
-- The tail of a signal                       --
------------------------------------------------

/-- A tick processing the signal `L`, for a stored tail `t` reaching the stored
tail of `L`: whether `t` ticks determines what `L` holds afterwards. -/
lemma sig_tail_step {Δ L W W' e} {s : Sig} {t : MVal} :
    Tick Δ (Valid (Term.tail (Term.loc L))) W e W' → W.ε.now.lookup L = some s →
    (W.ε.now.below L).Reaches t s.tail →
    ∃ ηN ηE : Heap, ∃ p D Δ',
      Tick Δ (Valid t.val) W e ⟨W'.σ, ηN ✓[D] ηE.concat L s p ⧸ Δ'⟩ ∧
      ηN.le (W'.ε.now.below L) ∧
      ((t.ticked ηN e.chan = false ∧ W'.ε.now.lookup L = some { s with ticked := false } ∧
          ηN.Reaches t s.tail) ∨
       (t.ticked ηN e.chan = true ∧ ∃ z ηN' D' Δ'' Z,
          (t, ηN ✓[D] ηE.concat L s p ⧸ Δ') [trEvent e]⇘
            (MVal.loc z, ηN' ✓[D'] ηE.concat L s p ⧸ Δ'') ∧
          ηN'.lookup z = some Z ∧ W'.ε.now.lookup L = some (Z.tickAt ηN' z) ∧
          ηN'.le (W'.ε.now.below L) ∧ Δ''.le W'.ε.chans)) := by
  intro T hlook hr
  have hL' : L ∈ W'.ε.now := T.valid L (by simp [Term.locs])
  obtain ⟨ηN, ηE, p, D, Δ', RT, hvalid, below, hle, H⟩ := T.rizzo.processed_reach hlook hL' hr
  -- `t` is the stored tail of `L`, or the tail of a signal older than `L`
  have hvt : Valid t.val (ηN ✓[D] ηE.concat L s p ⧸ Δ') := by
    rcases hr.eq_or_mem with rfl | hmem
    · exact hvalid
    · exact fun l hl => below l (hmem l hl)
  exact ⟨ηN, ηE, p, D, Δ', ⟨T.event, T.async, RT, hvt⟩, hle, H⟩

/-- Along ticks irrelevant for the clock of `b`, `L` is skipped: `t` still
reaches its stored tail, and the relation persists. -/
lemma sig_tail_skip {Δ m B L} {b : AsyncRaTT.Term} {es} {W Wk : World} :
    Ticks Δ (Valid (Term.tail (Term.loc L))) W es Wk →
    ∀ {s : Sig} {t : MVal}, (∀ e' ∈ es, e'.chan ∉ b.clockOf) →
      W.ε.now.lookup L = some s → (W.ε.now.below L).Reaches t s.tail →
      VRel Δ m (.later (.sig B)) W b t →
      ∃ sk : Sig, Wk.ε.now.lookup L = some sk ∧ (Wk.ε.now.below L).Reaches t sk.tail ∧
        VRel Δ m (.later (.sig B)) Wk b t := by
  intro Ts
  intro s t hes hlook hr Vb
  refine Ts.induct_irrelevant (Q := fun W => ∃ sk : Sig, W.ε.now.lookup L = some sk ∧
      (W.ε.now.below L).Reaches t sk.tail ∧ VRel Δ m (.later (.sig B)) W b t)
    (fun T hκ ⟨s, hlook, hr, Vb⟩ => ?_) hes ⟨s, hlook, hr, Vb⟩
  obtain ⟨ηN, ηE, p, D, Δ', TL, hle, H⟩ := sig_tail_step T hlook hr
  rcases H with ⟨-, hlook₂, hr₂⟩ | ⟨htk, -⟩
  · -- `t` does not tick, so `L` is skipped, and the relation persists
    have hvalid := Valid.mono (hle.trans Heap.below_le) TL.valid
    exact ⟨_, hlook₂, hr₂.mono hle, VRel.persist ⟨T.event, T.async, T.rizzo, hvalid⟩ hκ Vb⟩
  · exact absurd ((Vb.later_ticked TL).mp htk) hκ

/-- If `b` is related to a stored tail `t` that reaches the stored tail of
the signal `L`, then `b` is related to `tail L`. -/
theorem VRel.tail_reach {Δ B} : ∀ {m W L} {b : AsyncRaTT.Term} {s : Sig} {t : MVal},
    W.ε.now.lookup L = some s → (W.ε.now.below L).Reaches t s.tail →
    VRel Δ m (.later (.sig B)) W b t → VRel Δ m (.later (.sig B)) W b (MVal.tail L) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro W L b s t hlook hr Vb
  refine VRel.later_iff.mpr ⟨(Vb.later_shape).1, trivial, fun es e Wk W' Ts T hes => ?_⟩
  -- the irrelevant ticks skip `L`, and the relevant one processes it
  obtain ⟨sk, hlookk, hrk, Vbk⟩ := sig_tail_skip Ts hes hlook hr Vb
  obtain ⟨ηN, ηE, p, D, Δ', TL, -, H⟩ := sig_tail_step T hlookk hrk
  have hagree := Vbk.later_ticked TL
  rcases H with ⟨hnt, hlook₂, -⟩ | ⟨htk, z, ηN', D', Δ'', Z, AdvL, hZ, hlook₂, hle', hchans⟩
  · -- `t` did not tick, so neither did `L`
    have hno : e.chan ∉ b.clockOf := fun hκ => by simp [hagree.mpr hκ] at hnt
    exact ⟨by simp [MVal.ticked, MVal.tail, Term.ticked, hlook₂, hno], fun hκ => absurd hκ hno⟩
  · -- `t` ticked: `L` holds the contents of the signal `z` that `t` advanced to
    have hκ : e.chan ∈ b.clockOf := hagree.mp htk
    refine ⟨by simp [MVal.ticked, MVal.tail, Term.ticked, hlook₂, Sig.tickAt, hκ],
      fun _ m' hm => ?_⟩
    subst hm
    obtain ⟨a', σ', r', ε', Ra, Adv', V'⟩ := Vbk.later_adv TL hκ
    -- the Rizzo advance of `t` is the one of the update step
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (AdvL.determ Adv')
    refine ⟨a', σ', MVal.loc L, W'.ε, Ra, .tail, ?_⟩
    obtain ⟨A'', v', b'', L'', Z', ha', hloc, hlookz, htype, Vhead, Vtail⟩ := VRel.sig_def.mp V'
    simp only [MVal.loc] at hloc
    cases hloc
    rw [hZ] at hlookz
    cases hlookz
    have hW : World.le ⟨σ', ηN' ✓[D'] ηE.concat L sk p ⧸ Δ''⟩ ⟨σ', W'.ε⟩ :=
      ⟨.refl _, hle'.trans Heap.below_le, hchans⟩
    refine VRel.sig_def.mpr ⟨A'', v', b'', L, Z.tickAt ηN' z, ha', rfl, hlook₂, htype,
      Vhead.mono hW, ?_⟩
    -- the new stored tail of `L` is reached from the tail of `z`
    exact ih m' (by omega) hlook₂ ((Heap.Reaches.tailOf ηN' z).mono hle')
      (VRel.mono (A := .later (.sig B)) hW Vtail)

end ToRizzo
