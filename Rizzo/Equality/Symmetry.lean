import Rizzo.Equality.Properties

/-!
Symmetry of the logical relation: related values are related the other way round in
the world with its two machines exchanged. By induction on the index (stored tails,
well-formed and tick worlds at an index use the relation only below it), and within an
index on the type; at a μ-type via the least fixed point of the level
(`VRelE.mu_level`), since the one over index-families would need symmetry at every index.
-/

open Typ

namespace Equality

-------------------------------------------------
-- Stored tails, well-formed worlds and ticks  --
-------------------------------------------------

/-- The relation at closed types, by index, with the two machines exchanged. -/
def swapC (relC : Nat → Typ → IRel) : Nat → Typ → IRel := fun j => swapR (relC j)

lemma swapC_swapC (relC : Nat → Typ → IRel) : swapC (swapC relC) = relC := by
  funext j; exact swapR_swapR _

/-- **Stored tails are related the other way round**, by the relation exchanged. -/
theorem Once.swap : ∀ (j : Nat) {relC : Nat → Typ → IRel} {A : Typ} {W : World}
    {o₁ o₂ : Option Loc} {v₁ v₂ : MVal},
    Once relC j A W o₁ o₂ v₁ v₂ → Once (swapC relC) j A W.swap o₂ o₁ v₂ v₁ := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro relC A W o₁ o₂ v₁ v₂ O
    rw [Once_def] at O ⊢
    obtain ⟨T₁, T₂, hobl⟩ := O
    refine ⟨by simpa using T₂, by simpa using T₁, fun k hk τ P M A₁ A₂ T S => ?_⟩
    have hwf' : ∀ {R} Y, WfW R k Y → WfW (swapC R) k Y.swap := by
      intro R Y hY
      refine World.WfAt.mono_once (fun B X p₁ p₂ u₁ u₂ hu => ?_)
        (World.WfAt.swap (once := Once R k) hY)
      have := ih k hk (hu : Once R k B X.swap p₂ p₁ u₂ u₁)
      rwa [World.swap_swap] at this
    have hwf : ∀ Y, WfW (swapC relC) k Y → WfW relC k Y.swap := fun Y hY => by
      simpa only [swapC_swapC] using hwf' Y hY
    have conv : ∀ X Y, TickL (swapC relC) k X τ Y → TickL relC k X.swap τ.swap Y.swap := by
      intro X Y TX
      refine TickW.mono (fun B Z u₁ u₂ hu => ?_) (fun Z hZ => ?_) (TickW.swap TX)
      · have : relC k B Z.swap.swap u₁ u₂ := hu
        rwa [World.swap_swap] at this
      · have := hwf Z.swap hZ
        rwa [World.swap_swap] at this
    have T' : TickL relC k W τ.swap P.swap := by
      have := conv _ _ T
      rwa [World.swap_swap] at this
    have S' : Seen (TickL relC k) W o₁ o₂ τ.swap P.swap M.swap A₂ A₁ := by
      have := Seen.swap conv S
      rwa [World.swap_swap] at this
    obtain ⟨ag, adv, pers⟩ := hobl k hk τ.swap P.swap M.swap A₂ A₁ T' S'
    simp only [World.swap_ε₁, World.swap_ε₂, TickEv.swap_ev₁, TickEv.swap_ev₂] at ag adv pers ⊢
    refine ⟨ag.symm, fun e₁ e₂ hτ ht => ?_, fun hf => ?_⟩
    · subst hτ
      obtain ⟨w₁, w₂, P', X, R₁, R₂, Vw⟩ := adv e₂ e₁ rfl (ag.trans ht)
      refine ⟨w₂, w₁, P'.swap, ?_, by simpa using R₂, by simpa using R₁, ?_⟩
      · have := World.ExtK.swap hwf' X
        simpa using this
      · show relC k A P'.swap.swap w₁ w₂
        rwa [World.swap_swap]
    · obtain ⟨o₁', o₂', hp, O'⟩ := pers (ag.trans hf)
      refine ⟨o₂', o₁', ⟨by simpa using hp.2, by simpa using hp.1⟩, ?_⟩
      have := ih k hk O'
      simpa using this

lemma Once.swap_iff {relC : Nat → Typ → IRel} {j A} {W : World} {o₁ o₂ : Option Loc}
    {v₁ v₂ : MVal} : Once (swapC relC) j A W.swap o₂ o₁ v₂ v₁ ↔ Once relC j A W o₁ o₂ v₁ v₂ := by
  constructor
  · intro h
    have := Once.swap j h
    rwa [swapC_swapC, World.swap_swap] at this
  · exact Once.swap j

/-- Well-formed worlds, seen from the other machine. -/
lemma WfW.swap_iff {relC : Nat → Typ → IRel} {j} {W : World} :
    WfW (swapC relC) j W.swap ↔ WfW relC j W := by
  constructor
  · intro h
    have h' := World.WfAt.swap (once := Once (swapC relC) j) h
    rw [World.swap_swap] at h'
    refine World.WfAt.mono_once (fun B X p₁ p₂ u₁ u₂ hu => ?_) h'
    exact Once.swap_iff.mp hu
  · intro h
    refine World.WfAt.mono_once (fun B X p₁ p₂ u₁ u₂ hu => ?_)
      (World.WfAt.swap (once := Once relC j) h)
    have hu' : Once relC j B X.swap p₂ p₁ u₂ u₁ := hu
    have := Once.swap j hu'
    rwa [World.swap_swap] at this

/-- Tick worlds, seen from the other machine. -/
lemma TickL.swap_iff {relC : Nat → Typ → IRel} {j} {W W' : World} {τ : TickEv} :
    TickL (swapC relC) j W.swap τ.swap W'.swap ↔ TickL relC j W τ W' := by
  constructor
  · intro T
    have h := TickW.swap T
    simp only [World.swap_swap, TickEv.swap_swap] at h
    refine TickW.mono (fun B Y u₁ u₂ hu => ?_) (fun Y hY => ?_) h
    · have : relC j B Y.swap.swap u₁ u₂ := hu
      rwa [World.swap_swap] at this
    · exact WfW.swap_iff.mp hY
  · intro T
    refine TickW.mono (fun B Y u₁ u₂ hu => hu) (fun Y hY => ?_) (TickW.swap T)
    have hY' : WfW relC j Y.swap := hY
    have := (WfW.swap_iff (relC := relC) (W := Y.swap)).mpr hY'
    rwa [World.swap_swap] at this

-------------------------------
-- The clauses are symmetric --
-------------------------------

/-- A relation read with the two machines exchanged. -/
def Rel.swap (R : Rel) : Rel := fun i W v₁ v₂ => R i W.swap v₂ v₁

@[simp] lemma Rel.swap_swap {R : Rel} : R.swap.swap = R := by
  funext i W v₁ v₂; simp [Rel.swap]

/-- A frame read with the two machines exchanged. -/
def Frame.swap (F : Frame) : Frame :=
  ⟨fun j W τ W' => F.tick j W.swap τ.swap W'.swap, fun j W => F.wf j W.swap⟩

@[simp] lemma Frame.swap_swap {F : Frame} : F.swap.swap = F := by
  cases F with | mk tick wf =>
  simp only [Frame.swap, World.swap_swap, TickEv.swap_swap]

lemma Rel.term_swap {F : Frame} {R : Rel} {i W s t} :
    R.term F i W.swap t s → R.swap.term F.swap i W s t := by
  intro ⟨v₁, v₂, W', R₁, R₂, X, V⟩
  refine ⟨v₂, v₁, W'.swap, by simpa using R₂, by simpa using R₁, ?_, ?_⟩
  · have := World.ExtW.swap (wf' := F.swap.wf i) (fun Y hY => by
      show F.wf i Y.swap.swap; rwa [World.swap_swap]) X
    simpa using this
  · show R i W'.swap.swap v₁ v₂
    rwa [World.swap_swap]

/-- A relation exchanged is another once each is below the other exchanged. -/
lemma Rel.swap_eq {X Y : Rel} : (∀ i W v₁ v₂, X.swap i W v₁ v₂ → Y i W v₁ v₂) →
    (∀ i W v₁ v₂, Y.swap i W v₁ v₂ → X i W v₁ v₂) → X.swap = Y := by
  intro h h'
  funext i W v₁ v₂
  refine propext ⟨h i W v₁ v₂, fun V => h' i W.swap v₂ v₁ ?_⟩
  show Y i W.swap.swap v₁ v₂
  rwa [World.swap_swap]

lemma Rel.laterE_swap_le {A} :
    ∀ (F : Frame) (R : Rel) i W (v₁ v₂ : MVal),
    Rel.laterE F A R i W.swap v₂ v₁ → Rel.laterE F.swap A R.swap i W v₁ v₂ := by
  intro F R i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
      intro W v₁ v₂ V
      rw [Rel.laterE] at V ⊢
      refine ⟨by simpa using V.2.1, by simpa using V.1, fun j hj τ W' T => ?_⟩
      obtain ⟨hagree, htrue, hpers⟩ := V.2.2 j hj τ.swap W'.swap T
      simp only [World.swap_ε₁, World.swap_ε₂, TickEv.swap_ev₁, TickEv.swap_ev₂] at hagree htrue
      refine ⟨hagree.symm, fun e₁ e₂ hτ ht => ?_, ih j hj W' v₁ v₂ hpers⟩
      subst hτ
      obtain ⟨w₁, w₂, W'', hle, A₁, A₂, hVV⟩ := htrue e₂ e₁ rfl (hagree.trans ht)
      refine ⟨w₂, w₁, W''.swap, ?_, by simpa using A₂, by simpa using A₁, ?_⟩
      · have := World.ExtW.swap (wf' := F.swap.wf j) (fun Y hY => by
          show F.wf j Y.swap.swap; rwa [World.swap_swap]) hle
        simpa using this
      · show R j W''.swap.swap w₁ w₂
        rwa [World.swap_swap]

lemma Rel.laterE_swap {F : Frame} {A} {R : Rel} :
    Rel.swap (Rel.laterE F A R) = Rel.laterE F.swap A R.swap :=
  Rel.swap_eq (Rel.laterE_swap_le F R) fun i W v₁ v₂ V => by
    have := Rel.laterE_swap_le F.swap R.swap i W v₁ v₂ V
    rwa [Frame.swap_swap, Rel.swap_swap] at this

lemma Rel.laterA_swap_le {A} :
    ∀ (F : Frame) (R : Rel) i W (v₁ v₂ : MVal),
    Rel.laterA F A R i W.swap v₂ v₁ → Rel.laterA F.swap A R.swap i W v₁ v₂ := by
  intro F R i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
      intro W v₁ v₂ V
      rw [Rel.laterA] at V ⊢
      obtain ⟨t₁, t₂, e₁, e₂, c₁, c₂, hobl⟩ := V
      refine ⟨t₂, t₁, e₂, e₁, by simpa using c₂, by simpa using c₁, fun j hj τ W' T => ?_⟩
      obtain ⟨hT, hV⟩ := hobl j hj τ.swap W'.swap T
      exact ⟨Rel.term_swap hT, ih j hj W' v₁ v₂ hV⟩

lemma Rel.laterA_swap {F : Frame} {A} {R : Rel} :
    Rel.swap (Rel.laterA F A R) = Rel.laterA F.swap A R.swap :=
  Rel.swap_eq (Rel.laterA_swap_le F R) fun i W v₁ v₂ V => by
    have := Rel.laterA_swap_le F.swap R.swap i W v₁ v₂ V
    rwa [Frame.swap_swap, Rel.swap_swap] at this

lemma Rel.arr_swap_le {T} :
    ∀ (F : Frame) (RA RB : Rel) i W (v₁ v₂ : MVal),
    Rel.arr F T RA RB i W.swap v₂ v₁ → Rel.arr F.swap T RA.swap RB.swap i W v₁ v₂ := by
  intro F RA RB i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
      intro W v₁ v₂ V
      rw [Rel.arr] at V ⊢
      obtain ⟨t₂, t₁, e₂, e₁, T₂, T₁, hf, htk⟩ := V
      refine ⟨t₁, t₂, e₁, e₂, by simpa using T₁, by simpa using T₂,
        fun k hk W'' h'' hW u₁ u₂ hu => ?_, fun k hk τ W'' T => ?_⟩
      · exact Rel.term_swap (hf k hk W''.swap h''.swap hW u₂ u₁ hu)
      · exact ih k hk W'' v₁ v₂ (htk k hk τ.swap W''.swap T)

lemma Rel.arr_swap {F : Frame} {T} {RA RB : Rel} :
    Rel.swap (Rel.arr F T RA RB) = Rel.arr F.swap T RA.swap RB.swap :=
  Rel.swap_eq (Rel.arr_swap_le F RA RB) fun i W v₁ v₂ V => by
    have := Rel.arr_swap_le F.swap RA.swap RB.swap i W v₁ v₂ V
    rwa [Frame.swap_swap, Rel.swap_swap, Rel.swap_swap] at this

lemma Rel.sig_swap_le {B} (RB : Rel) (i : Nat) (W : World) (v₁ v₂ : MVal) :
    Rel.sig B RB i W.swap v₂ v₁ → Rel.sig B RB.swap i W v₁ v₂ := by
  rintro ⟨l₂, l₁, s₂, s₁, e₂, e₁, hl₂, hl₁, ht₂, ht₁, hhd, hlk⟩
  refine ⟨l₁, l₂, s₁, s₂, e₁, e₂, by simpa using hl₁, by simpa using hl₂, ht₁, ht₂, hhd, ?_⟩
  have := hlk.swap
  rwa [World.swap_swap] at this

lemma Rel.sig_swap {B} {RB : Rel} : Rel.swap (Rel.sig B RB) = Rel.sig B RB.swap :=
  Rel.swap_eq (Rel.sig_swap_le RB) fun i W v₁ v₂ V => by
    have := Rel.sig_swap_le RB.swap i W v₁ v₂ V
    rwa [Rel.swap_swap] at this

/-- An environment entry read with the two machines exchanged. -/
def SemTy.swap (E : SemTy) : SemTy := ⟨E.type, E.rel.swap⟩

@[simp] lemma SemEnv.types_swap {ρ : SemEnv} : SemEnv.types (ρ.map SemTy.swap) = ρ.types := by
  simp [SemEnv.types, SemTy.swap, Function.comp_def]

--------------------------------
-- The relation is symmetric  --
--------------------------------

/-- The relation at a μ-type at one index, as the least fixed point of its level: the
μ's variable interpreted below the index by the relation at the μ-type itself. -/
lemma VRelE.mu_level {F : Typ} {ρ : SemEnv} {i W} {v₁ v₂ : MVal} :
    VRelE (μ F) ρ i W v₁ v₂ ↔ (μ F).Wf ρ.length ∧
      IRel.lfp (fun Z W' u₁ u₂ => ∃ a₁ a₂,
        u₁ = MVal.cons (F.muBody ρ.types) a₁ ∧ u₂ = MVal.cons (F.muBody ρ.types) a₂ ∧
        VRelE F (⟨(μ F).substAll ρ.types, Rel.upto i (VRelE (μ F) ρ) Z⟩ :: ρ) i W' a₁ a₂)
        W v₁ v₂ := by
  rw [VRelE.eq_levelStep]
  simp only [VRelE.levelStepF]
  have hlow : ∀ Z : IRel, Rel.upto i (fun j => VRelE.lower i j (μ F) ρ) Z =
      Rel.upto i (VRelE (μ F) ρ) Z := by
    intro Z; funext j
    rcases Nat.lt_or_ge j i with h | h
    · rw [Rel.upto_lt h, Rel.upto_lt h, VRelE.lower_lt h]
    · rw [Rel.upto_ge h, Rel.upto_ge h]
  have hstep : ∀ (E : SemTy),
      VRelE.levelStepF (VRelE.frame i) i (VRelE.lower i) F (E :: ρ) = VRelE F (E :: ρ) i :=
    fun _ => VRelE.eq_levelStep.symm
  simp only [hlow, hstep]

/-- The least fixed point of an operator at one index, exchanged, is that of the
exchanged operator. -/
lemma IRel.lfp_swap {Φ Φ' : IRel → IRel}
    (h : ∀ (Z : IRel) W (u₁ u₂ : MVal), Φ' (fun W u₁ u₂ => Z W.swap u₂ u₁) W u₁ u₂ ↔
      Φ Z W.swap u₂ u₁) {W : World} {v₁ v₂ : MVal} :
    IRel.lfp Φ W.swap v₂ v₁ ↔ IRel.lfp Φ' W v₁ v₂ := by
  constructor
  · intro hv Z hZ
    have := hv (fun W u₁ u₂ => Z W.swap u₂ u₁) (fun W' u₁ u₂ hu => by
      refine hZ W'.swap u₂ u₁ ?_
      have e : (fun (W : World) (u₁ u₂ : MVal) => (fun W u₁ u₂ => Z W.swap u₂ u₁ : IRel) W.swap u₂ u₁) = Z := by
        funext W u₁ u₂; simp
      have := (h (fun W u₁ u₂ => Z W.swap u₂ u₁) W'.swap u₂ u₁).mpr (by rwa [World.swap_swap])
      rwa [e] at this)
    simpa using this
  · intro hv Z hZ
    have := hv (fun W u₁ u₂ => Z W.swap u₂ u₁) (fun W' u₁ u₂ hu => by
      exact hZ W'.swap u₂ u₁ ((h Z W' u₁ u₂).mp hu))
    exact this

/-- The relation's frame is symmetric up to an index when the relation is below it. -/
lemma Frame.std_swap_eqUpTo {i} :
    (∀ k, k < i → ∀ A W (v₁ v₂ : MVal), VRelE A [] k W.swap v₂ v₁ ↔ VRelE A [] k W v₁ v₂) →
    Frame.EqUpTo i Frame.std.swap Frame.std := by
  intro h
  have hC : ∀ k, k < i → swapC relStd k = relStd k := by
    intro k hk; funext A W v₁ v₂; exact propext (h k hk A W v₁ v₂)
  constructor
  · intro j hj
    funext W τ W'
    show TickL relStd j W.swap τ.swap W'.swap = TickL relStd j W τ W'
    have e : TickL (swapC relStd) j = TickL relStd j := TickL_congr fun k hk => hC k (by omega)
    have h := TickL.swap_iff (relC := relStd) (j := j) (W := W) (τ := τ) (W' := W')
    rw [e] at h; exact propext h
  · intro j hj
    funext W
    show WfW relStd j W.swap = WfW relStd j W
    have e : WfW (swapC relStd) j = WfW relStd j := WfW_congr fun k hk => hC k (by omega)
    have h := WfW.swap_iff (relC := relStd) (j := j) (W := W)
    rw [e] at h; exact propext h

/-- **Symmetry** at one index. -/
theorem VRelE.swap_at : ∀ (i : Nat) {A : Typ} {ρ : SemEnv},
    (VRelE A ρ).swap i = VRelE A (ρ.map SemTy.swap) i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ihi =>
  have hF : Frame.EqUpTo i Frame.std.swap Frame.std :=
    Frame.std_swap_eqUpTo fun k hk A W v₁ v₂ => by
      have := congrFun (congrFun (congrFun (ihi k hk (A := A) (ρ := [])) W) v₁) v₂
      simp only [Rel.swap, List.map_nil] at this
      rw [this]
  intro A
  induction A with
  | unit =>
      intro ρ; funext W v₁ v₂; simp only [Rel.swap, VRelE.unit_eq]; exact propext And.comm
  | chan =>
      intro ρ; funext W v₁ v₂
      simp only [Rel.swap, VRelE.chan_eq, SemEnv.types_swap, World.swap_Δ₁, World.swap_Δ₂]
      exact propext ⟨fun ⟨κ₂, κ₁, h₂, h₁, hb, hκ₂, hκ₁⟩ =>
          ⟨κ₁, κ₂, h₁, h₂, World.swap_ρ.mp hb, hκ₁, hκ₂⟩,
        fun ⟨κ₁, κ₂, h₁, h₂, hb, hκ₁, hκ₂⟩ => ⟨κ₂, κ₁, h₂, h₁, World.swap_ρ.mpr hb, hκ₂, hκ₁⟩⟩
  | var n =>
      intro ρ; funext W v₁ v₂
      simp only [Rel.swap]
      rw [VRelE.var_def, VRelE.var_def]
      simp only [List.getElem?_map, Option.map_eq_some_iff]
      exact propext ⟨fun ⟨E, hE, V⟩ => ⟨E.swap, ⟨E, hE, rfl⟩, V⟩,
        fun ⟨_, ⟨E, hE, e⟩, V⟩ => by subst e; exact ⟨E, hE, V⟩⟩
  | prod A B ihA ihB =>
      intro ρ; funext W v₁ v₂
      have hA := congrFun (ihA (ρ := ρ)) W
      have hB := congrFun (ihB (ρ := ρ)) W
      simp only [Rel.swap, VRelE.prod_eq]
      apply propext
      constructor
      · rintro ⟨a₂, a₁, b₂, b₁, e₂, e₁, VA, VB⟩
        exact ⟨a₁, a₂, b₁, b₂, e₁, e₂, by rw [← hA]; exact VA, by rw [← hB]; exact VB⟩
      · rintro ⟨a₁, a₂, b₁, b₂, e₁, e₂, VA, VB⟩
        exact ⟨a₂, a₁, b₂, b₁, e₂, e₁, by rw [← hA] at VA; exact VA, by rw [← hB] at VB; exact VB⟩
  | sum A B ihA ihB =>
      intro ρ; funext W v₁ v₂
      have hA := congrFun (ihA (ρ := ρ)) W
      have hB := congrFun (ihB (ρ := ρ)) W
      simp only [Rel.swap, VRelE.sum_eq]
      apply propext
      constructor
      · rintro (⟨a₂, a₁, e₂, e₁, VA⟩ | ⟨b₂, b₁, e₂, e₁, VB⟩)
        · exact .inl ⟨a₁, a₂, e₁, e₂, by rw [← hA]; exact VA⟩
        · exact .inr ⟨b₁, b₂, e₁, e₂, by rw [← hB]; exact VB⟩
      · rintro (⟨a₁, a₂, e₁, e₂, VA⟩ | ⟨b₁, b₂, e₁, e₂, VB⟩)
        · exact .inl ⟨a₂, a₁, e₂, e₁, by rw [← hA] at VA; exact VA⟩
        · exact .inr ⟨b₂, b₁, e₂, e₁, by rw [← hB] at VB; exact VB⟩
  | arr A B ihA ihB =>
      intro ρ
      rw [VRelE.arr_eq, VRelE.arr_eq, Rel.arr_swap, SemEnv.types_swap]
      refine Rel.arr_congr hF (fun j hj => ?_) (fun j hj => ?_)
      · rcases Nat.lt_or_ge j i with h | h
        · exact ihi j h
        · obtain rfl : j = i := by omega
          exact ihA
      · rcases Nat.lt_or_ge j i with h | h
        · exact ihi j h
        · obtain rfl : j = i := by omega
          exact ihB
  | delayA A _ =>
      intro ρ
      rw [VRelE.delayA_eq, VRelE.delayA_eq, Rel.laterA_swap, SemEnv.types_swap]
      exact Rel.laterA_congr hF fun j hj => ihi j hj
  | delayE A _ =>
      intro ρ
      rw [VRelE.delayE_eq, VRelE.delayE_eq, Rel.laterE_swap, SemEnv.types_swap]
      exact Rel.laterE_congr hF fun j hj => ihi j hj
  | sig B ihB =>
      intro ρ
      rw [VRelE.sig_eq, VRelE.sig_eq, Rel.sig_swap, SemEnv.types_swap]
      exact Rel.sig_congr ihB
  | mu F ihF =>
      intro ρ
      funext W v₁ v₂
      apply propext
      show VRelE (μ F) ρ i W.swap v₂ v₁ ↔ VRelE (μ F) (ρ.map SemTy.swap) i W v₁ v₂
      rw [VRelE.mu_level, VRelE.mu_level, List.length_map, SemEnv.types_swap]
      refine and_congr_right fun _ => IRel.lfp_swap fun Z W' u₁ u₂ => ?_
      have hE : (⟨(μ F).substAll ρ.types, Rel.upto i (VRelE (μ F) (ρ.map SemTy.swap))
            (fun W u₁ u₂ => Z W.swap u₂ u₁)⟩ :: ρ.map SemTy.swap : SemEnv) =
          (⟨(μ F).substAll ρ.types, Rel.upto i (VRelE (μ F) ρ) Z⟩ :: ρ).map SemTy.swap := by
        simp only [List.map_cons, SemTy.swap]
        congr 2
        funext j W₀ b₁ b₂
        rcases Nat.lt_or_ge j i with h | h
        · have := congrFun (congrFun (congrFun (ihi j h (A := μ F) (ρ := ρ)) W₀) b₁) b₂
          simp only [Rel.swap] at this
          simp only [Rel.upto_lt h, Rel.swap]
          exact this.symm
        · simp only [Rel.upto_ge h, Rel.swap]
      have hb : ∀ (a₁ a₂ : MVal),
          VRelE F ((⟨(μ F).substAll ρ.types, Rel.upto i (VRelE (μ F) ρ) Z⟩ :: ρ).map SemTy.swap)
            i W' a₁ a₂ ↔
          VRelE F (⟨(μ F).substAll ρ.types, Rel.upto i (VRelE (μ F) ρ) Z⟩ :: ρ) i W'.swap a₂ a₁ := by
        intro a₁ a₂
        have := congrFun (congrFun (congrFun
          (ihF (ρ := ⟨(μ F).substAll ρ.types, Rel.upto i (VRelE (μ F) ρ) Z⟩ :: ρ)) W') a₁) a₂
        simp only [Rel.swap] at this
        rw [← this]
      rw [hE]
      exact ⟨fun ⟨a₁, a₂, e₁, e₂, V⟩ => ⟨a₂, a₁, e₂, e₁, (hb a₁ a₂).mp V⟩,
        fun ⟨a₂, a₁, e₂, e₁, V⟩ => ⟨a₁, a₂, e₁, e₂, (hb a₁ a₂).mpr V⟩⟩

/-- The relation is symmetric under exchanging the two machines. -/
lemma VRel.symm {i A W} {v₁ v₂ : MVal} : VRel i A W v₁ v₂ → VRel i A W.swap v₂ v₁ := by
  intro V
  have h := congrFun (congrFun (congrFun (VRelE.swap_at i (A := A) (ρ := [])) W.swap) v₂) v₁
  simp only [Rel.swap, World.swap_swap, List.map_nil] at h
  unfold VRel at V ⊢
  exact h ▸ V

lemma VRel.symm_iff {i A W} {v₁ v₂ : MVal} : VRel i A W.swap v₂ v₁ ↔ VRel i A W v₁ v₂ :=
  ⟨fun V => by have := V.symm; rwa [World.swap_swap] at this, VRel.symm⟩

/-- The relation at closed types, exchanged, is itself. -/
lemma relStd_swap : swapC relStd = relStd := by
  funext j A W v₁ v₂
  exact propext (VRel.symm_iff (i := j))

lemma OwnRel.symm {i A W o₁ o₂} {v₁ v₂ : MVal} :
    OwnRel i A W o₁ o₂ v₁ v₂ → OwnRel i A W.swap o₂ o₁ v₂ v₁ := by
  intro V
  have := Once.swap i V
  rwa [relStd_swap] at this

/-- A world well formed at an index is, seen from the other machine. -/
lemma World.Wf.swap {i} {W : World} : W.Wf i → W.swap.Wf i := by
  intro h
  have := WfW.swap_iff.mpr h
  rwa [relStd_swap] at this

/-- A result, seen from the other machine. -/
lemma World.Ext.swap {i} {W W' : World} : World.Ext i W W' → World.Ext i W.swap W'.swap :=
  fun X => World.ExtW.swap (fun _ h => World.Wf.swap h) X

lemma TRel.symm {i A W s t} : TRel i A W s t → TRel i A W.swap t s := by
  intro T
  obtain ⟨v₁, v₂, W', R₁, R₂, X, V⟩ := T.elim
  exact TRel.intro (W' := W'.swap) (by simpa using R₂) (by simpa using R₁) X.swap V.symm

lemma CRel.symm {i Γ W γ₁ γ₂} : CRel i Γ W γ₁ γ₂ → CRel i Γ W.swap γ₂ γ₁ := by
  intro C
  induction C with
  | nil => exact .nil
  | cons V _ ih => exact .cons V.symm ih

lemma World.Over.swap {W : World} {Δ} : W.Over Δ → W.swap.Over Δ := by
  intro h
  show W.swap.ch.Over Δ
  rw [World.swap_ch]; exact Chans.Over.swap h

lemma LogEq.symm {Δ Γ i s t A} : LogEq Δ Γ i s t A → LogEq Δ Γ i t s A := by
  intro h j hj W hW hΔ γ₁ γ₂ C
  have := h j hj W.swap hW.swap hΔ.swap γ₂ γ₁ C.symm
  simpa using this.symm

end Equality
