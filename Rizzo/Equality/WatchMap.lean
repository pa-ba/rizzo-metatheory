import Rizzo.Equality.Watch
import Rizzo.Equality.Join
import Rizzo.Frame
import Rizzo.Equality.Moments
import Rizzo.Equality.StoredTails

/-!
Naturality of `watch`: as an owned equality under `mkSig`, and as an equation between
`Ⓔ`-values for a function to a value type. That equation fails for an allocating `f`:
several signals may hold the left's `Ⓔ`-value, each applying `f`; under `mkSig` only
one does.
-/

open Typ Term

namespace Equality

/-- **Naturality of `watch` as an owned equality under `mkSig`.** `m₂` holds the updates
of `l₂` mapped by `fmap f₂`, built by the `mkSig` held by `c₂`, which the pair owns;
`delay f` and `l` are related in a world `X` below `c₂`. -/
theorem OwnRel.watch_map {A B : Typ} : B.Closed →
    ∀ {j : Nat} {W X : World} {f₁ f₂ : Term} {l₁ l₂ m₂ c₂ : Loc} {s₂ sc : Sig},
      W.Wf j → X.Wf j → X.le W → X.ε₂.now.le (W.ε₂.now.below c₂) →
      VRel j (Ⓐ (A ⟶ B)) X (MVal.delay f₁) (MVal.delay f₂) →
      VRel j (.sig (A ⨁ 𝟭)) X (MVal.loc l₁) (MVal.loc l₂) → f₂.Closed →
      W.ε₂.now.lookup m₂ = some s₂ → s₂.type = B ⨁ 𝟭 →
      W.ε₂.now.lookup c₂ = some sc → sc.tail = MVal.mkSig (B ⨁ 𝟭) (MVal.fmapTail f₂ l₂) →
      W.ε₂.now.Reaches (MVal.tail m₂) (MVal.tail c₂) →
      OwnRel j (.sig B) W none (some c₂)
        (MVal.mkSig B ((MVal.delay f₁).appE (MVal.watch l₁))) (MVal.mkSig B (MVal.watch m₂)) := by
  intro hB
  have hwc : ∀ {m : Loc}, (MVal.watch m).val.Closed := by
    intro m; simp [MVal.watch, Term.Closed, Term.ClosedAt]
  intro j
  induction j using Nat.strong_induction_on with
  | _ n ih =>
  intro W X f₁ f₂ l₁ l₂ m₂ c₂ s₂ sc hW hX hXW bel Vf Vl hf hm tm hc tc hr
  obtain ⟨Tf₁, -⟩ := Vf.delayA_typed
  obtain ⟨Tl₁, -⟩ := Vl.sig_typed
  have Tev₁ : ⊢[W.Δ₁, W.ε₁.now.type] ((MVal.delay f₁).appE (MVal.watch l₁)).val ⦂ Ⓔ B :=
    hasTypeL_mono hXW (.appE (.delay Tf₁) (.watch Tl₁))
  have Tev₂ : ⊢[W.Δ₂, W.ε₂.now.type] (MVal.watch m₂).val ⦂ Ⓔ B :=
    .watch (.loc (by simp [Heap.type_lookup, hm, tm]))
  have hc₁ : ((MVal.delay f₁).appE (MVal.watch l₁)).val.Closed := Tev₁.closedAt
  have TE₁ : ⊢[W.Δ₁, W.ε₁.now.type]
      (MVal.mkSig B ((MVal.delay f₁).appE (MVal.watch l₁))).val ⦂ Ⓔ (.sig B) :=
    (Eval.preserve ⟨.app (HasType.mkSig hB) Tev₁, hW.nowL⟩ Eval.mkSig_app).term
  have TE₂ : ⊢[W.Δ₂, W.ε₂.now.type] (MVal.mkSig B (MVal.watch m₂)).val ⦂ Ⓔ (.sig B) :=
    (Eval.preserve ⟨.app (HasType.mkSig hB) Tev₂, hW.nowR⟩ Eval.mkSig_app).term
  refine OwnRel_def.mpr ⟨TE₁, TE₂, fun k hk τ P M A₁ A₂ T S => ?_⟩
  obtain ⟨-, XL⟩ := S.own₁
  obtain ⟨pc, gn, -⟩ := S.own₂
  -- the moment of `c₂`, with the left machine where the tick world has it
  have TM : Tick k X τ M := by
    exact S.tick X hXW (by simp) (by simpa using bel) hX.mem
  have XM : World.Ext k M (M.onlyL P.ε₁) := World.Ext.onlyL_of TM.wf XL.incr T.wf.env₁
  have TM' : Tick k X τ (M.onlyL P.ε₁) := Tick.ext TM XM XL .done
  have hMP : (M.onlyL P.ε₁).le P :=
    ⟨AList.refl _, S.le.now₂, AList.refl _, S.le.chans₂, S.bij, S.isl⟩
  have belM : (M.onlyL P.ε₁).ε₂.now.le (P.ε₂.now.below c₂) := gn.trans pc.now
  obtain ⟨Vl', t₁, t₂, lk₁, lk₂, hflag⟩ := (Vl.down hk).sig_tick TM'
  have lk₁' : P.ε₁.now.lookup l₁ = some t₁ := lk₁
  have lk₂' : M.ε₂.now.lookup l₂ = some t₂ := lk₂
  obtain ⟨n₁, n₂, r₁, r₂, e₁, e₂, hn₁, hn₂, -, -, hhd, -⟩ := VRel.sig_def.mp Vl'
  cases e₁; cases e₂
  rw [lk₁] at hn₁; rw [lk₂] at hn₂
  cases hn₁; cases hn₂
  obtain ⟨TRf, Vf'⟩ := Vf.delayA_obl hk τ _ TM'
  have tkL : ∀ o, (MVal.mkSig B ((MVal.delay f₁).appE (MVal.watch l₁))).tickedOn P.ε₁.now o =
      (t₁.tickedOn o && t₁.head.isSome) := by
    intro o; rw [MVal.mkSig, MVal.tickedOn_appE, MVal.tickedOn_appE, MVal.watch_tickedOn lk₁']
  have tkR : ∀ {C : Sig}, P.ε₂.now.lookup m₂ = some C → ∀ o,
      (MVal.mkSig B (MVal.watch m₂)).tickedOn P.ε₂.now o = (C.tickedOn o && C.head.isSome) := by
    intro C h o; rw [MVal.mkSig, MVal.tickedOn_appE, MVal.watch_tickedOn h]
  obtain ⟨kept, upd⟩ := pc.builtBy (Rebuilds.mkSig (MVal.fmapTail_closed hf)) MkSigQ.ne_tail
    T.tick₂ T.valid.2 TM.wf.nowR tc hm hc hr
  have tkc : ∀ o, sc.tail.tickedOn M.ε₂.now o = t₂.tickedOn o := fun o => by
    rw [tc, MVal.mkSig_tickedOn]; exact MVal.appE_tail_tickedOn lk₂' o
  cases htk : t₁.tickedOn τ.ev₁
  · -- `l` not updated
    have ht₂ : t₂.tickedOn τ.ev₂ = false := hflag ▸ htk
    obtain ⟨⟨b, lkm, hb⟩, ⟨b', lkc⟩, hr'⟩ := kept ((tkc _).trans ht₂)
    have wL : (MVal.mkSig B ((MVal.delay f₁).appE (MVal.watch l₁))).tickedOn P.ε₁.now τ.ev₁ =
        false := by rw [tkL, htk]; rfl
    have wR : (MVal.mkSig B (MVal.watch m₂)).tickedOn P.ε₂.now τ.ev₂ = false := by
      rw [tkR lkm, hb]; rfl
    refine ⟨wL.trans wR.symm, fun e₁ e₂ hτ h => ?_, fun _ => ⟨none, some c₂, Pass.refl, ?_⟩⟩
    · subst hτ
      exact absurd (wL.symm.trans h) (by decide)
    · exact ih k hk T.wf XM.wf hMP belM Vf' Vl' hf lkm tm lkc tc hr'
  · -- `l` updated: `c₂` builds a signal, which `m₂` follows
    have ht₂ : t₂.tickedOn τ.ev₂ = true := hflag ▸ htk
    obtain ⟨e₁, he₁⟩ := Sig.tickedOn_some_of htk
    obtain ⟨e₂, he₂⟩ := Sig.tickedOn_some_of ht₂
    obtain rfl := TickEv.eq_both he₁ he₂
    simp only [TickEv.ev₁, TickEv.ev₂, Sig.tickedOn_some] at htk ht₂
    obtain ⟨a, σ₁, _, Aev, rfl, mA, hσA, belP, lkm, lkr, hr'⟩ :=
      upd e₂ rfl ((tkc (some e₂)).trans ht₂)
    have Rev := Adv.appE_tail_inv Aev
    have fr : σ₁.alloc ∉ σ₁.now := Store.alloc_not_mem_now _
    have hAP : A₂.now.le P.ε₂.now := pc.now.trans Heap.below_le
    rcases VRel.sum_def.mp hhd with ⟨a₁, a₂, ha₁, ha₂, Va⟩ | ⟨u₁, u₂, hu₁, hu₂, -⟩
    · -- new head `in1 a`
      obtain ⟨F₁, F₂, Wf, Rf₁, Rf₂, Xf, VF⟩ := TRf.elim
      obtain ⟨g₁, g₂, rfl, rfl, -, -, happ, -⟩ := VRel.arr_def.mp VF
      obtain ⟨c₁, c₂', Y, Rc₁, Rc₂, Xc, Vc⟩ :=
        (happ k le_rfl _ (World.le.refl _) Xf.wf a₁ a₂ (Va.mono Xf.toLe)).elim
      have XY : World.Ext k (M.onlyL P.ε₁) Y := Xf.trans Xc
      have R' : (Term.app (Term.fmapHead f₂) (Term.loc l₂), M.ε₂) ⇓ (c₂'.in1, Y.σ₂ ⧸ Y.Δ₂) :=
        Eval.fmapHead_in1 hf lk₂' ha₂ (.app Rf₂ (.value a₂.property) Rc₂)
      have d := Eval.determ Rev R'
      simp only [Prod.mk.injEq, Env.mk.injEq] at d
      obtain ⟨rfl, rfl, hΔ⟩ := d
      have hYn₂ : Y.ε₂.now.le P.ε₂.now := hσA.trans hAP
      have hYc₂ : Y.Δ₂.le P.Δ₂ := by rw [← hΔ]; exact pc.chans
      have pairP : ∀ {κ₁ κ₂}, P.ρ κ₁ κ₂ → κ₁ ∈ P.Δ₁ := fun h => (T.wf.ch.mem h).1
      obtain ⟨J, eJ₁, eJ₂, hPJ, hYJ, hJ, hJρ, hJi⟩ := World.merge (E₁ := Y.ε₁) (E₂ := P.ε₂)
        T.wf hMP XY XY.now₁ (AList.refl _) XY.chans₁ (AList.refl _) (AList.refl _) hYn₂
        (AList.refl _) hYc₂ XY.wf.env₁ T.wf.env₂
        (fun κ₁ κ₂ hb _ => pairP hb)
        (fun κ₁ κ₂ hb hκ => S.chan₂ hb (by
          have h : κ₂ ∈ Y.Δ₂ := hκ
          rwa [← hΔ] at h))
        (fun ι hι x hx _ => T.wf.mem_locs₁ ι hι x hx)
        (fun ι hι x hx hY => (S.isl₂ ι hι x hx).2 (AList.le.mem hσA hY))
      have lkmJ : J.ε₂.now.lookup m₂ = some ⟨B ⨁ 𝟭, c₂'.in1, true, MVal.tail Y.σ₂.alloc⟩ := by
        rw [eJ₂]; exact lkm
      have lkrJ : J.ε₂.now.lookup Y.σ₂.alloc =
          some ⟨B ⨁ 𝟭, c₂'.in1, false, MVal.mkSig (B ⨁ 𝟭) (MVal.fmapTail f₂ l₂)⟩ := by
        rw [eJ₂]; exact lkr
      have Od : OwnRel k (.sig B) J none (some Y.σ₂.alloc)
          (MVal.mkSig B ((MVal.delay f₁).appE (MVal.watch l₁)))
          (MVal.mkSig B (MVal.watch m₂)) :=
        ih k hk hJ XY.wf hYJ (by rw [eJ₂]; exact belP) (Vf'.mono XY.toLe) (Vl'.mono XY.toLe) hf
          lkmJ rfl lkrJ rfl (by rw [eJ₂]; exact hr')
      have advL : (MVal.mkSig B ((MVal.delay f₁).appE (MVal.watch l₁)), P.ε₁) [e₁]⇘
          (MVal.loc Y.σ₁.alloc, Y.σ₁.insert Y.σ₁.alloc
            ⟨B, c₁, false, MVal.mkSig B ((MVal.delay f₁).appE (MVal.watch l₁))⟩
            Y.σ₁.alloc_fresh ⧸ Y.Δ₁) :=
        .appE (.appE (.watch lk₁' htk ha₁) (.app Rf₁ (.value a₁.property) Rc₁))
          (Eval.mkSigStep hc₁)
      have advR : (MVal.mkSig B (MVal.watch m₂), P.ε₂) [e₂]⇘
          (MVal.loc P.σ₂.alloc, P.σ₂.insert P.σ₂.alloc
            ⟨B, c₂', false, MVal.mkSig B (MVal.watch m₂)⟩ P.σ₂.alloc_fresh ⧸ P.Δ₂) :=
        .appE (.watch lkm rfl rfl) (Eval.mkSigStep hwc)
      have eσ₁ : J.σ₁ = Y.σ₁ := congrArg Env.store eJ₁
      have eσ₂ : J.σ₂ = P.σ₂ := congrArg Env.store eJ₂
      have eL := World.allocO_ε₁ (A := B) (a₁ := c₁) (a₂ := c₂')
        (d₁ := MVal.mkSig B ((MVal.delay f₁).appE (MVal.watch l₁)))
        (d₂ := MVal.mkSig B (MVal.watch m₂)) (o₁ := none) (o₂ := some Y.σ₂.alloc) eJ₁
      have eR := World.allocO_ε₂ (A := B) (a₁ := c₁) (a₂ := c₂')
        (d₁ := MVal.mkSig B ((MVal.delay f₁).appE (MVal.watch l₁)))
        (d₂ := MVal.mkSig B (MVal.watch m₂)) (o₁ := none) (o₂ := some Y.σ₂.alloc) eJ₂
      have mrJ : Y.σ₂.alloc ∈ J.ε₂.now := mem_now_of_lookup lkrJ
      obtain ⟨hwf, V⟩ := Rel.sig_allocO (RB := VRelE B []) (VRelE.mono SemEnv.All.nil) hJ
        (Vc.mono hYJ) Od (fun _ h => by simp at h)
        (fun r hr => by
          obtain rfl : Y.σ₂.alloc = r := by simpa using hr
          refine ⟨mrJ, fun κ hκ hx => ?_⟩
          rcases (hJi κ).mp hκ with h | h
          · exact fr (AList.le.mem XY.now₂ ((S.isl₂ κ h _ hx).2 mA))
          · exact fr (XY.wf.mem_locs₂ κ h _ hx))
        (by rw [eL]; exact IsEnv.adv T.wf.env₁ (T.wf₁ rfl) (T.typedL TE₁) advL)
        (by rw [eR]; exact IsEnv.adv T.wf.env₂ (T.wf₂ rfl) (T.typedR TE₂) advR)
      have wL : (MVal.mkSig B ((MVal.delay f₁).appE (MVal.watch l₁))).tickedOn P.ε₁.now
          (some e₁) = true := by
        rw [tkL, Sig.tickedOn_some, htk, ha₁]; rfl
      have wR : (MVal.mkSig B (MVal.watch m₂)).tickedOn P.ε₂.now (some e₂) = true := by
        rw [tkR lkm]; simp [Sig.tickedOn]
      refine ⟨wL.trans wR.symm, fun e₁' e₂' hτ _ => ?_,
        fun hf => absurd (wL.symm.trans hf) (by decide)⟩
      obtain ⟨rfl, rfl⟩ := TickEv.both.inj hτ
      refine ⟨MVal.loc J.σ₁.alloc, MVal.loc J.σ₂.alloc, _,
        ⟨hPJ.trans World.le_allocO, ⟨fun κ₁ κ₂ hb => ?_, fun ι hι => ?_⟩, hwf⟩,
        by rw [eL, eσ₁]; exact advL, by rw [eR, eσ₂]; exact advR,
        by rw [VRel, VRelE.nil_sig]; exact V⟩
      · rcases (hJρ κ₁ κ₂).mp hb with hb | hb
        · exact .inl hb
        · rcases XY.fresh.chan hb with hm | ⟨n₁, n₂⟩
          · exact .inl (hMP.bij hm)
          · have hκ : κ₂ ∈ Y.Δ₂ := (XY.wf.ch.mem hb).2
            rw [← hΔ] at hκ
            exact .inr ⟨.inl n₁, .inr ⟨hκ, n₂⟩⟩
      · rcases List.mem_cons.mp hι with rfl | h
        · refine .inr ⟨fun x hx => .inl fun m => ?_, fun x hx => ?_⟩
          · obtain rfl : x = J.σ₁.alloc := by simpa [IslandOf.locs₁] using hx
            exact Store.alloc_not_mem_now _ (AList.le.mem hPJ.now₁ m)
          · rcases IslandOf.mem_locs₂.mp hx with rfl | ho
            · exact .inl fun m => Store.alloc_not_mem_now _ (AList.le.mem hPJ.now₂ m)
            · obtain rfl : Y.σ₂.alloc = x := by simpa using ho
              exact .inr (.inr ⟨mA, fun m => fr (AList.le.mem XY.now₂ m)⟩)
        · rcases (hJi ι).mp h with h | h
          · exact .inl h
          · rcases XY.fresh.isl ι h with hm | ⟨n₁, n₂⟩
            · exact .inl (hMP.isl ι hm)
            · exact .inr ⟨fun x hx => .inl (n₁ x hx), fun x hx =>
                .inr (.inr ⟨AList.le.mem hσA (XY.wf.mem_locs₂ ι h x hx), n₂ x hx⟩)⟩
    · -- new head absent: neither `Ⓔ`-value ticks
      have R' : (Term.app (Term.fmapHead f₂) (Term.loc l₂), M.ε₂) ⇓
          (MVal.in2 MVal.unit, M.σ₂ ⧸ M.Δ₂) := Eval.fmapHead_in2 lk₂' hu₂
      have d := Eval.determ Rev R'
      simp only [Prod.mk.injEq, Env.mk.injEq] at d
      obtain ⟨rfl, rfl, -⟩ := d
      have wL : (MVal.mkSig B ((MVal.delay f₁).appE (MVal.watch l₁))).tickedOn P.ε₁.now
          (some e₁) = false := by
        rw [tkL, Sig.tickedOn_some, htk, hu₁]; rfl
      have wR : (MVal.mkSig B (MVal.watch m₂)).tickedOn P.ε₂.now (some e₂) = false := by
        rw [tkR lkm]; simp [Sig.tickedOn]
      refine ⟨wL.trans wR.symm, fun e₁' e₂' hτ h => ?_, fun _ => ⟨none, some M.σ₂.alloc,
        ⟨fun _ h => by simp at h, fun r hr => ?_⟩, ?_⟩⟩
      · obtain ⟨rfl, rfl⟩ := TickEv.both.inj hτ
        exact absurd (wL.symm.trans h) (by decide)
      · obtain rfl : M.σ₂.alloc = r := by simpa using hr
        exact .inr ⟨mA, fr⟩
      · exact ih k hk T.wf XM.wf hMP belP Vf' Vl' hf lkm rfl lkr rfl hr'

/-- **The right side of naturality of `watch`, run**: the right alone allocates `m`,
whose stored tail is `mkSig` of the updates of `v` mapped by `fmap f`. -/
lemma run_watch_fmap {Δ Γ A B f x s} (hA : A.Closed) (hB : B.Closed) (hΓ : Ctx.Closed Γ)
    (Tf : Γ ⊢[Δ] f ⦂ A ⟶ B) (Tv : Γ ⊢[Δ] Term.var x ⦂ .sig (A ⨁ 𝟭)) (Ts : Γ ⊢[Δ] s ⦂ B ⨁ 𝟭)
    {j W γ₁ γ₂} : W.Wf j → W.Over Δ → CRel j Γ W γ₁ γ₂ →
    ∃ l₁ l₂ m u E, (Term.var x).subs γ₁ 0 = Term.loc l₁ ∧
      VRel j (.sig (A ⨁ 𝟭)) W (MVal.loc l₁) (MVal.loc l₂) ∧
      VRel j (Ⓐ (A ⟶ B)) W (MVal.delay (f.subs γ₁ 0)) (MVal.delay (f.subs γ₂ 0)) ∧
      (f.subs γ₂ 0).Closed ∧
      ((Term.watch (Term.sig (B ⨁ 𝟭) s (Term.app (Term.mkSig (B ⨁ 𝟭))
        (Term.appE (Term.delay (Term.fmapHead f)) (Term.tail (Term.var x)))))).subs γ₂ 0,
        W.ε₂) ⇓ (MVal.watch m, E) ∧
      World.Ext j W (W.onlyR E) ∧ m ∉ W.ε₂.now ∧ W.ε₂.now.le (E.now.below m) ∧
      E.now.lookup m =
        some ⟨B ⨁ 𝟭, u, false, MVal.mkSig (B ⨁ 𝟭) (MVal.fmapTail (f.subs γ₂ 0) l₂)⟩ := by
  intro hW hΔ C
  obtain ⟨l₁, l₂, h₁, h₂, Vl⟩ := var_rel_sig Tv hΓ hW hΔ C
  obtain ⟨_, _, Vf⟩ := delay_rel (.delay Tf) hΓ hW hΔ C
  generalize Term.var x = v at Tv h₁ h₂ ⊢
  have hs : (Term.watch (Term.sig (B ⨁ 𝟭) s (Term.app (Term.mkSig (B ⨁ 𝟭))
      (Term.appE (Term.delay (Term.fmapHead f)) (Term.tail v))))).subs γ₂ 0 =
      Term.watch (Term.sig (B ⨁ 𝟭) (s.subs γ₂ 0)
        (Term.app (Term.mkSig (B ⨁ 𝟭)) (MVal.fmapTail (f.subs γ₂ 0) l₂).val)) := by
    simp only [Term.subs, h₂, Term.mkSig_closed.subs, Term.fmapHead_subs C.closedR]; rfl
  obtain ⟨_, u₂, Wu, -, Rs, -, -⟩ := run_refl Ts hΓ hW hΔ C
  have R : (Term.watch (Term.sig (B ⨁ 𝟭) (s.subs γ₂ 0)
      (Term.app (Term.mkSig (B ⨁ 𝟭)) (MVal.fmapTail (f.subs γ₂ 0) l₂).val)), W.ε₂) ⇓ _ :=
    .watch (.sig Rs Eval.mkSig_app)
  rw [← hs] at R
  have T := C.subsR hΓ hΔ (.watch (.sig Ts (.app (HasType.mkSig (.sum hB .unit))
    (.appE (.delay (HasType.fmapHead hA hB Tf)) (.tail Tv)))))
  exact ⟨l₁, l₂, _, u₂, _, h₁, Vl, Vf, (C.subsR hΓ hΔ Tf).closedAt, R, World.Ext.onlyR hW T R,
    fun m => Store.alloc_not_mem_now _ (AList.le.mem Rs.incr.store.now m),
    by rw [Store.insert_now_below]; exact Rs.incr.store.now,
    Store.lookup_insert _ _ _ (Store.alloc_fresh _)⟩

/-- **Naturality of `watch` as an owned equality under `mkSig`**, the right owning `m`. -/
theorem LogEqO.watch_map_mkSig {Δ Γ i A B f x s} : A.Closed → B.Closed → Ctx.Closed Γ →
    Γ ⊢[Δ] f ⦂ A ⟶ B → Γ ⊢[Δ] Term.var x ⦂ .sig (A ⨁ 𝟭) → Γ ⊢[Δ] s ⦂ B ⨁ 𝟭 →
    LogEqO Δ Γ i
      (Term.app (Term.mkSig B) (Term.appE (Term.delay f) (Term.watch (Term.var x))))
      (Term.app (Term.mkSig B) (Term.watch (Term.sig (B ⨁ 𝟭) s
        (Term.app (Term.mkSig (B ⨁ 𝟭))
          (Term.appE (Term.delay (Term.fmapHead f)) (Term.tail (Term.var x)))))))
      (Ⓔ (.sig B)) := by
  intro hA hB hΓ Tf Tv Ts
  intro j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨l₁, l₂, m, u, E, h₁, Vl, Vf, hf₂, R, X, fr, bel, lkm⟩ :=
    run_watch_fmap hA hB hΓ Tf Tv Ts hW hΔ C
  generalize Term.var x = v at Tv h₁ R ⊢
  have Od := OwnRel.watch_map (A := A) hB X.wf hW X.toLe bel Vf Vl hf₂ lkm rfl lkm rfl (.refl _)
  refine ⟨_, _, _, [], [m], ?_, .app ?_ R Eval.mkSigFunBody, X, ?_, .delayE Od⟩
  · simp only [Term.subs, h₁, Term.mkSig_closed.subs]
    exact Eval.mkSig_app (ev := (MVal.delay (f.subs γ₁ 0)).appE (MVal.watch l₁))
  · rw [Term.mkSig_closed.subs]; exact Eval.mkSig
  · refine Owned.ofOption (o₁ := none) (o₂ := some m) (by simp) ?_ (by simp) ?_ (by simp) ?_
    · intro r hr
      obtain rfl := Option.mem_some_iff.mp hr
      exact AList.lookup_isSome.mp (by rw [World.ε₂, World.onlyR]; simp [lkm])
    · intro r hr
      obtain rfl := Option.mem_some_iff.mp hr
      exact fr
    · intro r hr
      obtain rfl := Option.mem_some_iff.mp hr
      exact fun κ hκ hx => fr (hW.mem_locs₂ κ hκ _ hx)

-------------------------------------------------
-- Naturality of `watch`, between `Ⓔ`-values, --
-- for a function to a value type              --
-------------------------------------------------

/-- **Naturality of `watch`, between `Ⓔ`-values, for a function to a value type.** The `Ⓐ`
clause relates the left's application to the right's in the tick world; at a data
type that equals the right's application at the moment of `c₂` (`Eval.frame_value`). -/
theorem VRel.watch_map_value {A B : Typ} : B.Closed → B.IsValueType →
    ∀ {j : Nat} {W : World} {f₁ f₂ : Term} {l₁ l₂ m₂ c₂ : Loc} {s₂ sc : Sig},
      W.Wf j → VRel j (Ⓐ (A ⟶ B)) W (MVal.delay f₁) (MVal.delay f₂) →
      VRel j (.sig (A ⨁ 𝟭)) W (MVal.loc l₁) (MVal.loc l₂) → f₂.Closed →
      W.ε₂.now.lookup m₂ = some s₂ → s₂.type = B ⨁ 𝟭 →
      W.ε₂.now.lookup c₂ = some sc → sc.tail = MVal.mkSig (B ⨁ 𝟭) (MVal.fmapTail f₂ l₂) →
      W.ε₂.now.Reaches (MVal.tail m₂) (MVal.tail c₂) →
      VRel j (Ⓔ B) W ((MVal.delay f₁).appE (MVal.watch l₁)) (MVal.watch m₂) := by
  intro hB hD
  have hBD : (B ⨁ 𝟭).IsValueType := ⟨hD, trivial⟩
  intro j
  induction j using Nat.strong_induction_on with
  | _ n ih =>
  intro W f₁ f₂ l₁ l₂ m₂ c₂ s₂ sc hW Vf Vl hf hm tm hc tc hr
  obtain ⟨Tf₁, -⟩ := Vf.delayA_typed
  obtain ⟨Tl₁, -⟩ := Vl.sig_typed
  have Tev₁ : ⊢[W.Δ₁, W.ε₁.now.type] ((MVal.delay f₁).appE (MVal.watch l₁)).val ⦂ Ⓔ B :=
    .appE (.delay Tf₁) (.watch Tl₁)
  have Tev₂ : ⊢[W.Δ₂, W.ε₂.now.type] (MVal.watch m₂).val ⦂ Ⓔ B :=
    .watch (.loc (by simp [Heap.type_lookup, hm, tm]))
  -- `c₂`'s stored tail mentions `l₂` and `f₂`, which are older than `c₂`
  have mc : c₂ ∈ W.ε₂.now := mem_now_of_lookup hc
  have Tc := (hW.nowR.below_inv c₂ sc (Option.mem_def.mpr hc)).2
  rw [tc] at Tc
  obtain ⟨⟨Cf, Tfh⟩, Tl₂⟩ : (∃ C, ⊢[W.Δ₂, (W.ε₂.now.below c₂).type] Term.fmapHead f₂ ⦂ C) ∧
      l₂ ∈ W.ε₂.now.below c₂ := by
    simp only [MVal.mkSig, MVal.fmapTail, MVal.appE, MVal.delay, MVal.tail] at Tc
    cases Tc with | appE _ Tev =>
    cases Tev with | appE Td Tt =>
    cases Td with | delay Tfh =>
    cases Tt with | tail Tl =>
    cases Tl with | loc M =>
    exact ⟨⟨_, Tfh⟩, Heap.type_fresh.mp (AList.mem_of_lookup_eq_some M)⟩
  refine VRel.delayE_def.mpr ⟨Tev₁, Tev₂, fun k hk τ P T => ?_⟩
  obtain ⟨mo, ad, S₂, F₂⟩ := MTick.side T.tick₂ T.valid.2 T.wf.env₂
  have pc := F₂ c₂ mc
  have gn := S₂.grow c₂ mc
  have hE : ⊢[(mo c₂).chans] (mo c₂).now ⦂now := (S₂.typed c₂ mc).1
  have hMP : (mo c₂).now.le P.ε₂.now := gn.1.trans (pc.now.trans Heap.below_le)
  have older : ∀ l ∈ W.ε₂.now.below c₂, l ∈ (mo c₂).now := fun l hl => (S₂.older c₂ mc l hl).mem
  -- `l₂` holds its new contents at the moment of `c₂` already
  obtain ⟨Vl', t₁, t₂, lk₁, lk₂, hflag⟩ := (Vl.down hk).sig_tick T
  have lk₂M : (mo c₂).now.lookup l₂ = some t₂ := by
    rw [← lk₂]; exact (AList.lookup_eq_of_le_mem hMP (older l₂ Tl₂)).symm
  obtain ⟨n₁, n₂, r₁, r₂, e₁, e₂, hn₁, hn₂, -, -, hhd, -⟩ := VRel.sig_def.mp Vl'
  cases e₁; cases e₂
  rw [lk₁] at hn₁; rw [lk₂] at hn₂
  cases hn₁; cases hn₂
  obtain ⟨TRf, Vf'⟩ := Vf.delayA_obl hk τ P T
  have tkL : ∀ o, ((MVal.delay f₁).appE (MVal.watch l₁)).tickedOn P.ε₁.now o =
      (t₁.tickedOn o && t₁.head.isSome) := by
    intro o; rw [MVal.tickedOn_appE, MVal.watch_tickedOn lk₁]
  have tkR : ∀ {C : Sig}, P.ε₂.now.lookup m₂ = some C → ∀ o,
      (MVal.watch m₂).tickedOn P.ε₂.now o = (C.tickedOn o && C.head.isSome) := by
    intro C h o; rw [MVal.watch_tickedOn h]
  obtain ⟨kept, upd⟩ := pc.builtBy (Rebuilds.mkSig (MVal.fmapTail_closed hf)) MkSigQ.ne_tail
    T.tick₂ T.valid.2 hE tc hm hc hr
  have tkc : ∀ o, sc.tail.tickedOn (mo c₂).now o = t₂.tickedOn o := fun o => by
    rw [tc, MVal.mkSig_tickedOn]; exact MVal.appE_tail_tickedOn lk₂M o
  cases htk : t₁.tickedOn τ.ev₁
  · -- `l` not updated
    have ht₂ : t₂.tickedOn τ.ev₂ = false := hflag ▸ htk
    obtain ⟨⟨b, lkm, hb⟩, ⟨b', lkc⟩, hr'⟩ := kept ((tkc _).trans ht₂)
    have wL : ((MVal.delay f₁).appE (MVal.watch l₁)).tickedOn P.ε₁.now τ.ev₁ = false := by
      rw [tkL, htk]; rfl
    have wR : (MVal.watch m₂).tickedOn P.ε₂.now τ.ev₂ = false := by
      rw [tkR lkm, hb]; rfl
    refine ⟨wL.trans wR.symm, fun e₁ e₂ hτ h => ?_, ih k hk T.wf Vf' Vl' hf lkm tm lkc tc hr'⟩
    subst hτ
    exact absurd (wL.symm.trans h) (by decide)
  · -- `l` updated: `c₂` builds a signal, which `m₂` follows
    have ht₂ : t₂.tickedOn τ.ev₂ = true := hflag ▸ htk
    obtain ⟨e₁, he₁⟩ := Sig.tickedOn_some_of htk
    obtain ⟨e₂, he₂⟩ := Sig.tickedOn_some_of ht₂
    obtain rfl := TickEv.eq_both he₁ he₂
    simp only [TickEv.ev₁, TickEv.ev₂, Sig.tickedOn_some] at htk ht₂
    obtain ⟨a, σ₁, _, Aev, rfl, -, -, -, lkm, lkr, hr'⟩ := upd e₂ rfl ((tkc (some e₂)).trans ht₂)
    have Rev := Adv.appE_tail_inv Aev
    rcases VRel.sum_def.mp hhd with ⟨a₁, a₂, ha₁, ha₂, Va⟩ | ⟨u₁, u₂, hu₁, hu₂, -⟩
    · -- new head `in1 a`
      obtain ⟨F₁, F₂', Wf, Rf₁, Rf₂, Xf, VF⟩ := TRf.elim
      obtain ⟨g₁, g₂, rfl, rfl, -, -, happ, -⟩ := VRel.arr_def.mp VF
      obtain ⟨c₁, c₂', Y, Rc₁, Rc₂, Xc, Vc⟩ :=
        (happ k le_rfl _ (World.le.refl _) Xf.wf a₁ a₂ (Va.mono Xf.toLe)).elim
      have R' : (Term.app (Term.fmapHead f₂) (Term.loc l₂), P.ε₂) ⇓ (c₂'.in1, Y.σ₂ ⧸ Y.Δ₂) :=
        Eval.fmapHead_in1 hf lk₂ ha₂ (.app Rf₂ (.value a₂.property) Rc₂)
      -- equals the machine's application at the moment of `c₂` (frame property)
      have Tc' : ⊢[Y.Δ₂, Y.ε₂.now.type] (MVal.in1 c₂').val ⦂ B ⨁ 𝟭 := .in1 .unit (Vc.typed hB).2
      have ht : Term.Ren (mo c₂).now.idRen (fun a b => a = b)
          (Term.app (Term.fmapHead f₂) (Term.loc l₂)) (Term.app (Term.fmapHead f₂) (Term.loc l₂)) :=
        .app (HasType.ren_refl Tfh (fun l hl => ⟨rfl, older l (Heap.type_fresh.mp hl)⟩)
          (fun _ _ => rfl)) (.loc ⟨rfl, older l₂ Tl₂⟩)
      obtain rfl : a = c₂'.in1 := Eval.frame_value hE hMP ht Rev R' Tc' hBD
      have advL : ((MVal.delay f₁).appE (MVal.watch l₁), P.ε₁) [e₁]⇘ (c₁, Y.ε₁) :=
        .appE (.watch lk₁ htk ha₁) (.app Rf₁ (.value a₁.property) Rc₁)
      have advR : (MVal.watch m₂, P.ε₂) [e₂]⇘ (c₂', P.ε₂) := .watch lkm rfl rfl
      have XL : World.Ext k P (P.onlyL Y.ε₁) :=
        World.Ext.advL T.wf (T.wf₁ rfl) (T.typedL Tev₁) advL
      have wL : ((MVal.delay f₁).appE (MVal.watch l₁)).tickedOn P.ε₁.now (some e₁) = true := by
        rw [tkL, Sig.tickedOn_some, htk, ha₁]; rfl
      have wR : (MVal.watch m₂).tickedOn P.ε₂.now (some e₂) = true := by
        rw [tkR lkm]; simp [Sig.tickedOn]
      refine ⟨wL.trans wR.symm, fun e₁' e₂' hτ _ => ?_,
        ih k hk T.wf Vf' Vl' hf lkm rfl lkr rfl hr'⟩
      obtain ⟨rfl, rfl⟩ := TickEv.both.inj hτ
      exact ⟨c₁, c₂', P.onlyL Y.ε₁, XL, advL, advR, VRel.data_any hD Vc⟩
    · -- new head absent: neither `Ⓔ`-value ticks
      have R' : (Term.app (Term.fmapHead f₂) (Term.loc l₂), mo c₂) ⇓
          (MVal.in2 MVal.unit, mo c₂) := Eval.fmapHead_in2 lk₂M hu₂
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Eval.determ Rev R')
      have wL : ((MVal.delay f₁).appE (MVal.watch l₁)).tickedOn P.ε₁.now (some e₁) = false := by
        rw [tkL, Sig.tickedOn_some, htk, hu₁]; rfl
      have wR : (MVal.watch m₂).tickedOn P.ε₂.now (some e₂) = false := by
        rw [tkR lkm]; simp [Sig.tickedOn]
      refine ⟨wL.trans wR.symm, fun e₁' e₂' hτ h => ?_,
        ih k hk T.wf Vf' Vl' hf lkm rfl lkr rfl hr'⟩
      obtain ⟨rfl, rfl⟩ := TickEv.both.inj hτ
      exact absurd (wL.symm.trans h) (by decide)

/-- **Naturality of `watch`, between `Ⓔ`-values, for a function to a value type**:
`delay f ⧁ watch v = watch (s :: mkSig (delay (λ y . fmap f (head y)) ⧁ tail v))`. -/
theorem LogEq.watch_map_value {Δ Γ i A B f x s} (hA : A.Closed) (hB : B.Closed)
    (hΓ : Ctx.Closed Γ) (Tf : Γ ⊢[Δ] f ⦂ A ⟶ B) (Tv : Γ ⊢[Δ] Term.var x ⦂ .sig (A ⨁ 𝟭))
    (Ts : Γ ⊢[Δ] s ⦂ B ⨁ 𝟭) (hD : B.IsValueType) :
    LogEq Δ Γ i (Term.appE (Term.delay f) (Term.watch (Term.var x)))
      (Term.watch (Term.sig (B ⨁ 𝟭) s (Term.app (Term.mkSig (B ⨁ 𝟭))
        (Term.appE (Term.delay (Term.fmapHead f)) (Term.tail (Term.var x)))))) (Ⓔ B) := by
  intro j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨l₁, l₂, m, u, E, h₁, Vl, Vf, hf₂, R, X, -, -, lkm⟩ :=
    run_watch_fmap hA hB hΓ Tf Tv Ts hW hΔ C
  generalize Term.var x = v at Tv h₁ R ⊢
  have hs₁ : (Term.appE (Term.delay f) (Term.watch v)).subs γ₁ 0 =
      ((MVal.delay (f.subs γ₁ 0)).appE (MVal.watch l₁)).val := by
    simp only [Term.subs, h₁]; rfl
  rw [hs₁]
  exact TRel.intro (W' := W.onlyR E) (.value (Subtype.property _)) R X
    (VRel.watch_map_value hB hD X.wf (Vf.mono X.toLe) (Vl.mono X.toLe) hf₂ lkm rfl lkm rfl
      (.refl _))

end Equality
