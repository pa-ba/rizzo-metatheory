import Rizzo.Equality.Mu
import Rizzo.Equality.Join

/-!
μ-types for stable entries: a `recur` the left has already evaluated, run by
the right later, in a world reached from the left's (`World.Reach`). At a
polynomial functor the right's fold is related to the left's, by induction on
the type for `fmap` and Park induction for `recur`.
-/

open Typ Term

namespace Equality

------------------------------------
-- The worlds an entry is used in --
------------------------------------

/-- The worlds reached from `W` at index `j` by future worlds, lowering the
index and ticks, in any order. -/
inductive World.Reach : Nat → World → Nat → World → Prop
  | refl {j W} : World.Reach j W j W
  | le {j W W' k W''} : W.le W' → World.Reach j W' k W'' → World.Reach j W k W''
  | down {j j' W k W'} : j' ≤ j → World.Reach j' W k W' → World.Reach j W k W'
  | tick {j W τ W' k W''} : Tick j W τ W' → World.Reach j W' k W'' →
      World.Reach (j + 1) W k W''

namespace World.Reach

lemma trans {j W k W' l W''} : World.Reach j W k W' → World.Reach k W' l W'' →
    World.Reach j W l W'' := by
  intro R R'
  induction R with
  | refl => exact R'
  | le h _ ih => exact .le h (ih R')
  | down h _ ih => exact .down h (ih R')
  | tick T _ ih => exact .tick T (ih R')

/-- A property surviving future worlds, lowering the index and ticks holds in
every world reached. -/
lemma lift {j W k W'} (R : World.Reach j W k W') {P : Nat → World → Prop} :
    (∀ {j W W'}, W.le W' → P j W → P j W') → (∀ {j k W}, k ≤ j → P j W → P k W) →
    (∀ {j W τ W'}, Tick j W τ W' → P (j + 1) W → P j W') → P j W → P k W' := by
  intro hm hd ht h
  induction R with
  | refl => exact h
  | le hle _ ih => exact ih (hm hle h)
  | down hj _ ih => exact ih (hd hj h)
  | tick T _ ih => exact ih (ht T h)

/-- `W.Over Δ` holds in every world reached. -/
lemma over {j W k W' Δ} : World.Reach j W k W' → W.Over Δ → W'.Over Δ :=
  fun R h =>
    R.lift (P := fun _ W => W.Over Δ) (fun hle h => h.mono hle) (fun _ h => h)
      (fun T h => T.over h) h

/-- A left signal with stored tail `never` keeps its contents, up to its flag,
in every world reached. -/
lemma lookup_never {j W k W' l A h b} : World.Reach j W k W' →
    W.ε₁.now.lookup l = some ⟨A, h, b, MVal.never⟩ →
    ∃ b', W'.ε₁.now.lookup l = some ⟨A, h, b', MVal.never⟩ :=
  fun R hl => R.lift (P := fun _ W => ∃ b', W.ε₁.now.lookup l = some ⟨A, h, b', MVal.never⟩)
    (fun hle ⟨b, lk⟩ => ⟨b, AList.le.lookup hle.now₁ lk⟩) (fun _ h => h)
    (fun T ⟨_, lk⟩ => (MTick.static T.tick₁ T.valid.1 lk ⟨_, _, .refl _, lk, rfl⟩).2.1) ⟨b, hl⟩

end World.Reach

-----------------------------------
-- The worlds the left ran in    --
-----------------------------------

/-- Worlds the left evaluates in: well formed at `j`, closed under the left's
evaluation of well-typed terms. -/
structure PastL (j : Nat) (PL : World → Prop) : Prop where
  wf : ∀ {W}, PL W → W.Wf j
  eval : ∀ {W A t v E}, PL W → (⊢[W.Δ₁, W.ε₁.now.type] t ⦂ A) → (t, W.ε₁) ⇓ (v, E) →
    PL (W.onlyL E)

/-- The left evaluates from a `PL` world into a future world. -/
lemma PastL.le {j PL} (hPL : PastL j PL) {W A t v E} : PL W → ⊢[W.Δ₁, W.ε₁.now.type] t ⦂ A →
    (t, W.ε₁) ⇓ (v, E) → W.le (W.onlyL E) :=
  fun hW T R => (World.Ext.onlyL (hPL.wf hW) T R).toLe

-------------------------------
-- The statement of `fmap`   --
-------------------------------

/-- What `fmap_later` asks of the mapped functions besides `FmapFns`: where
the left has applied its function from a `PL` world, the right applying its own
in a world reached from there gives a related result. -/
def FmapLater (jL : Nat) (PL : World → Prop) (d : Nat) (σ σ' : SemEnv) (i : Nat) (W : World)
    (fns₁ fns₂ : List MVal) : Prop :=
  MappedFns (fun E E' f₁ f₂ =>
    ∀ ⦃k W'⦄, k ≤ i → W.le W' → W'.Wf k → ∀ ⦃y₁ y₂ : MVal⦄, E.rel k W' y₁ y₂ →
    ∀ ⦃WL EL⦄ ⦃z₁ : MVal⦄, PL WL → (⊢[WL.Δ₁, WL.ε₁.now.type] y₁.val ⦂ E.type) →
      (f₁.val.app y₁.val, WL.ε₁) ⇓ (z₁, EL) → World.Reach jL (WL.onlyL EL) k W' →
      Rel.runR E'.rel k W' z₁ (f₂.val.app y₂.val)) d σ σ' fns₁ fns₂

namespace FmapLater

variable {jL : Nat} {PL : World → Prop} {d : Nat} {σ σ' : SemEnv} {fns₁ fns₂ : List MVal}

lemma mono {i W W'} : FmapLater jL PL d σ σ' i W fns₁ fns₂ → W.le W' →
    FmapLater jL PL d σ σ' i W' fns₁ fns₂ :=
  fun h hle => MappedFns.imp h fun hf _ _ hk hle' => hf hk (hle.trans hle')

lemma down {i j W} : FmapLater jL PL d σ σ' i W fns₁ fns₂ → j ≤ i →
    FmapLater jL PL d σ σ' j W fns₁ fns₂ :=
  fun h hji => MappedFns.imp h fun hf _ _ hk => hf (hk.trans hji)

/-- The functions of the step at a μ-type: `pr2` in front. -/
lemma mu_step {A' i W} : FmapLater jL PL d σ σ' i W fns₁ fns₂ →
    FmapLater jL PL (d + 1) (SemTy.pairE (SemTy.cap (μ A') σ) (SemTy.cap (μ A') σ') :: σ)
      (SemTy.cap (μ A') σ' :: σ') i W (pr2Fn :: fns₁) (pr2Fn :: fns₂) := by
  intro h
  refine MappedFns.cons (fun k W' _ _ hW' y₁ y₂ hy _ _ _ _ _ Rz _ => ?_) h
  obtain ⟨a₁, a₂, b₁, b₂, rfl, rfl, -, Vb⟩ := hy
  obtain ⟨rfl, rfl⟩ := Eval.pr2Fn_inv Rz
  refine ⟨b₂, W'.ε₂, .app (.value IsMValue.lam) (.value (MVal.pair a₂ b₂).2)
    (.pr2 (.value (MVal.pair a₂ b₂).2)), ?_, ?_⟩ <;> rw [World.onlyR_self]
  · exact World.ExtW.refl hW'
  · exact Vb

end FmapLater

/-- **The `fmap` lemma, the left ahead**, at a polynomial frozen functor: the
left has evaluated `fmap` from a `PL` world; the right's evaluation, in a world
reached from there on a related value, gives a related result. -/
def FmapLaterOK (jL : Nat) (C : Typ) : Prop :=
  ∀ (PL : World → Prop), PastL jL PL →
  ∀ ⦃i d : Nat⦄ ⦃σ σ' : SemEnv⦄ ⦃Ss Cs : List Typ⦄ ⦃body : Term⦄,
    FmapCtx i d σ σ' Ss Cs → C.Wf σ.length →
    (C.freeze d (SemEnv.types (σ.drop d))).Polynomial →
    Term.fmap (C.freeze d (SemEnv.types (σ.drop d))) Ss Cs = Term.nlam Cs.length (Term.lam body) →
    ∀ ⦃W⦄ ⦃fns₁ fns₂ : List MVal⦄ ⦃v₁ v₂ : MVal⦄, W.Wf i →
      FmapFns d σ σ' Ss Cs i W fns₁ fns₂ → FmapLater jL PL d σ σ' i W fns₁ fns₂ →
      VRelE C σ i W v₁ v₂ →
      ∀ ⦃WL : World⦄ ⦃EL : Env⦄ ⦃q₁ : MVal⦄, PL WL →
        (⊢[WL.Δ₁, WL.ε₁.now.type] v₁.val ⦂ (C.freeze d (SemEnv.types (σ.drop d))).substAll Ss) →
        (∀ k (hS : k < Ss.length) (hC : k < Cs.length) (hf : k < fns₁.length),
          ⊢[WL.Δ₁, WL.ε₁.now.type] (fns₁[k]'hf).val ⦂ Ss[k]'hS ⟶ Cs[k]'hC) →
        (body.subs (v₁.val :: fns₁.reverse.map Subtype.val) 0, WL.ε₁) ⇓ (q₁, EL) →
        World.Reach jL (WL.onlyL EL) i W →
        Rel.runR (VRelE C σ') i W q₁ (body.subs (v₂.val :: fns₂.reverse.map Subtype.val) 0)

-------------------------------
-- The `recur` lemma         --
-------------------------------

/-- **The `recur` lemma, the left ahead**, at a polynomial functor: the left has
evaluated a `recur` from a `PL` world; the right's, in a world reached from there
on a related value, is related by `eB`, provided the steps are (`HS`). `Q`
survives ticks and gives `HR`; `P` need not survive ticks. By Park induction
(`recur_park`). -/
theorem recur_later {jL} {PL : World → Prop} (hPL : PastL jL PL) {A B : Typ} {ρ : SemEnv} {i}
    (hfm : FmapLaterOK jL A) (hA : (μ A).Wf ρ.length) (hPoly : (A.muBody ρ.types).Polynomial)
    (hρ : SemEnv.All SemTy.Good ρ) (hρc : SemEnv.All (SemTy.CanonBelow i) ρ) (hB : B.Closed)
    {eB : SemTy} (heB : eB.type = B) (heBg : eB.Good) (heBc : eB.CanonBelow i) {s₁ s₂ : Term}
    (Q P : Nat → World → Prop) (hQL : WorldPred.Later Q)
    (hPm : ∀ {j W W'}, W.le W' → P j W → P j W') (hPd : ∀ {j k W}, k ≤ j → P j W → P k W)
    (hTs : ∀ {j W}, Q j W →
      ([(A.muBody ρ.types).sub ((μ A).substAll ρ.types ⨂ B)] ⊢[W.Δ₁, W.ε₁.now.type] s₁ ⦂ B) ∧
      ([(A.muBody ρ.types).sub ((μ A).substAll ρ.types ⨂ B)] ⊢[W.Δ₂, W.ε₂.now.type] s₂ ⦂ B))
    (hTL : ∀ {W}, PL W →
      [(A.muBody ρ.types).sub ((μ A).substAll ρ.types ⨂ B)] ⊢[W.Δ₁, W.ε₁.now.type] s₁ ⦂ B)
    (HR : ∀ {j W} {c₁ c₂ : MVal}, j ≤ i → Q j W → W.Wf j → VRelE (μ A) ρ j W c₁ c₂ →
      Rel.term Frame.std eB.rel j W (Term.recur (A.muBody ρ.types) B s₁ c₁.val)
        (Term.recur (A.muBody ρ.types) B s₂ c₂.val))
    (HS : ∀ {j W} {w₁ w₂ : MVal}, j ≤ i → Q j W → P j W → W.Wf j →
      VRelE A (SemTy.pairE (SemTy.cap (μ A) ρ) eB :: ρ) j W w₁ w₂ →
      ∀ ⦃WL EL⦄ ⦃r₁ : MVal⦄, PL WL →
        (⊢[WL.Δ₁, WL.ε₁.now.type] w₁.val ⦂
          (A.muBody ρ.types).sub ((μ A).substAll ρ.types ⨂ B)) →
        (s₁.sub w₁.val, WL.ε₁) ⇓ (r₁, EL) → World.Reach jL (WL.onlyL EL) j W →
        Rel.runR eB.rel j W r₁ (s₂.sub w₂.val)) :
    ∀ {W} {c₁ c₂ : MVal}, Q i W → P i W → W.Wf i → VRelE (μ A) ρ i W c₁ c₂ →
      ∀ ⦃WL EL⦄ ⦃r₁ : MVal⦄, PL WL →
        (⊢[WL.Δ₁, WL.ε₁.now.type] c₁.val ⦂ (μ A).substAll ρ.types) →
        (Term.recur (A.muBody ρ.types) B s₁ c₁.val, WL.ε₁) ⇓ (r₁, EL) →
        World.Reach jL (WL.onlyL EL) i W →
        Rel.runR eB.rel i W r₁ (Term.recur (A.muBody ρ.types) B s₂ c₂.val) := by
  have hAc := hA.muBody_closed hρ
  have hF1 : (A.muBody ρ.types).Wf 1 := hAc.mu_body
  let G : Rel := fun j W u₁ u₂ => Q j W → P j W → W.Wf j →
    ∀ ⦃WL EL⦄ ⦃r₁ : MVal⦄, PL WL →
      (⊢[WL.Δ₁, WL.ε₁.now.type] u₁.val ⦂ (μ A).substAll ρ.types) →
      (Term.recur (A.muBody ρ.types) B s₁ u₁.val, WL.ε₁) ⇓ (r₁, EL) →
      World.Reach jL (WL.onlyL EL) j W →
      Rel.runR eB.rel j W r₁ (Term.recur (A.muBody ρ.types) B s₂ u₂.val)
  have hePg : (SemTy.park A ρ G).Good := SemTy.park_good hA hρ
  have Vg := recurFn_rel (i := i) (E := SemTy.park A ρ G) hAc hB hePg rfl heB Q hQL hTs
    fun hj hQ hW hx => HR hj hQ hW (SemTy.park_mu hA hx)
  intro W c₁ c₂ hQ hP hW V
  refine recur_park hA hρ hρc hB heB heBg heBc G
    (fun j W' u₁ u₂ body hj c hfr hbody Hu hQ hP hW' WL EL r₁ hWL TV Rr hR => ?_) V hQ hP hW
  obtain ⟨Ts₁, Ts₂⟩ := hTs hQ
  -- `FmapLater` for `recurFn`: the Park-meet entry carries the induction hypothesis
  have Vl : FmapLater jL PL 1 (SemTy.park A ρ G :: ρ) (SemTy.pairE (SemTy.park A ρ G) eB :: ρ) j W'
      [recurFn (A.muBody ρ.types) B s₁] [recurFn (A.muBody ρ.types) B s₂] :=
    MappedFns.single fun k' W'' hk' hle hW'' y₁ y₂ hy WL EL z₁ hWL Ty Rz hR => by
    obtain ⟨r₁, rfl, Rr⟩ := Eval.recurFn_inv (hTL hWL).closedAt Rz
    obtain ⟨r₂, E₂, R₂, X, Vr⟩ :=
      SemTy.park_sub hy (hQL.mono hle (hQL.down hk' hQ)) (hPm hle (hPd hk' hP)) hW'' hWL Ty Rr hR
    exact ⟨MVal.pair y₂ r₂, E₂, Eval.recurFn_app Ts₂.closedAt R₂, X,
      ⟨y₁, y₂, r₁, r₂, rfl, rfl, hePg.mono X.toLe hy, Vr⟩⟩
  have TV' : ⊢[WL.Δ₁, WL.ε₁.now.type] Term.cons (A.muBody ρ.types) u₁.val ⦂
      μ (A.muBody ρ.types) := TV
  cases TV' with | cons _ Tu =>
  rw [← Typ.substAll_singleton hF1] at Tu
  obtain ⟨w₁, E₁, Rb, R₂⟩ := Eval.recur_cons_inv (hTL hWL).closedAt hbody Rr
  have Tb : ⊢[WL.Δ₁, WL.ε₁.now.type]
      body.subs (u₁.val :: [recurFn (A.muBody ρ.types) B s₁].reverse.map Subtype.val) 0 ⦂
        (A.muBody ρ.types).substAll [μ (A.muBody ρ.types) ⨂ B] :=
    HasType.fmap_body (Ss := [μ (A.muBody ρ.types)]) (by simpa using hF1) rfl c.closedS c.closedC
      hbody rfl
      (HasType.fns_single (HasType.recurFn hAc hB (hTL hWL))) Tu
  obtain ⟨q₂, E₂, Rq, X₁, Vq⟩ :=
    hfm PL hPL c hA.mu_body (by rw [hfr]; exact hPoly) (by rw [hfr]; exact hbody) hW'
      ⟨.single (HasType.recurFn hAc hB Ts₁) (HasType.recurFn hAc hB Ts₂), .single (Vg j hj W' hQ)⟩
      Vl Hu hWL (by rw [hfr]; exact Tu)
      (HasType.fns_single (HasType.recurFn hAc hB (hTL hWL))) Rb
      (.le (World.onlyL_le R₂.incr) hR)
  have Tw := (Eval.preserve ⟨Tb, (hPL.wf hWL).nowL⟩ Rb).term
  rw [Typ.substAll_singleton hF1] at Tw
  obtain ⟨r₂, E₃, Rs, X₂, Vr⟩ :=
    HS hj (hQL.mono X₁.toLe hQ) (hPm X₁.toLe hP) X₁.wf (Vq.park_pairE hA) (hPL.eval hWL Tb Rb) Tw R₂
      (hR.trans (.le X₁.toLe .refl))
  exact ⟨r₂, E₃, Eval.recur_cons Ts₂.closedAt hbody Rq Rs, X₁.trans X₂, Vr⟩

-------------------------------
-- The cases of `fmap`       --
-------------------------------

/-- `fmap` at a closed frozen functor: the identity. -/
private lemma fmapLater_closed {C : Typ} {i d} {σ σ' : SemEnv} {Ss Cs : List Typ} {body : Term}
    (c : FmapCtx i d σ σ' Ss Cs) (hC : C.Wf σ.length)
    (hcl : (C.freeze d (SemEnv.types (σ.drop d))).Closed)
    (hb : Term.fmap (C.freeze d (SemEnv.types (σ.drop d))) Ss Cs =
      Term.nlam Cs.length (Term.lam body)) {W} {fns₁ fns₂ : List MVal} {v₁ v₂ : MVal} (hW : W.Wf i)
    (V : VRelE C σ i W v₁ v₂) {ε EL} {q₁ : MVal} :
    (body.subs (v₁.val :: fns₁.reverse.map Subtype.val) 0, ε) ⇓ (q₁, EL) →
    Rel.runR (VRelE C σ') i W q₁ (body.subs (v₂.val :: fns₂.reverse.map Subtype.val) 0) := by
  intro R
  obtain rfl := Term.fmap_closed_body hcl hb
  simp only [Term.subs_var0] at R ⊢
  obtain ⟨rfl, -⟩ := Eval.value_inv R
  exact Rel.runR.value hW (c.rel_closed hC hcl V)

/-- `FmapLaterOK` from its cases where the frozen functor is open. -/
private lemma FmapLaterOK.of_open {jL} {C : Typ} :
    (∀ (PL : World → Prop), PastL jL PL →
      ∀ ⦃i d : Nat⦄ ⦃σ σ' : SemEnv⦄ ⦃Ss Cs : List Typ⦄ ⦃body : Term⦄,
      FmapCtx i d σ σ' Ss Cs → C.Wf σ.length → ¬ (C.freeze d (SemEnv.types (σ.drop d))).Closed →
      (C.freeze d (SemEnv.types (σ.drop d))).Polynomial →
      Term.fmap (C.freeze d (SemEnv.types (σ.drop d))) Ss Cs = Term.nlam Cs.length (Term.lam body) →
      ∀ ⦃W⦄ ⦃fns₁ fns₂ : List MVal⦄ ⦃v₁ v₂ : MVal⦄, W.Wf i →
        FmapFns d σ σ' Ss Cs i W fns₁ fns₂ → FmapLater jL PL d σ σ' i W fns₁ fns₂ →
        VRelE C σ i W v₁ v₂ →
        ∀ ⦃WL : World⦄ ⦃EL : Env⦄ ⦃q₁ : MVal⦄, PL WL →
          (⊢[WL.Δ₁, WL.ε₁.now.type] v₁.val ⦂ (C.freeze d (SemEnv.types (σ.drop d))).substAll Ss) →
          (∀ k (hS : k < Ss.length) (hC : k < Cs.length) (hf : k < fns₁.length),
            ⊢[WL.Δ₁, WL.ε₁.now.type] (fns₁[k]'hf).val ⦂ Ss[k]'hS ⟶ Cs[k]'hC) →
          (body.subs (v₁.val :: fns₁.reverse.map Subtype.val) 0, WL.ε₁) ⇓ (q₁, EL) →
          World.Reach jL (WL.onlyL EL) i W →
          Rel.runR (VRelE C σ') i W q₁ (body.subs (v₂.val :: fns₂.reverse.map Subtype.val) 0)) →
    FmapLaterOK jL C := by
  intro h
  intro PL hPL i d σ σ' Ss Cs body c hC hF hb W fns₁ fns₂ v₁ v₂ hW F FL V WL EL q₁ hWL TV TF R hR
  by_cases hcl : (C.freeze d (SemEnv.types (σ.drop d))).Closed
  · exact fmapLater_closed c hC hcl hb hW V R
  · exact h PL hPL c hC hcl hF hb hW F FL V hWL TV TF R hR

/-- A type closed wherever well formed (`𝟭`, `Ⓐ A`, `Ⓔ A`, `Chan A`). -/
private lemma fmapLater_of_closed {jL} {C : Typ} : (∀ {n}, C.Wf n → C.Closed) → FmapLaterOK jL C :=
  fun hC => FmapLaterOK.of_open fun _ _ _ _ _ _ _ _ _ _ hw hopen => by
    rw [Typ.freeze_closed (hC hw)] at hopen; exact absurd (hC hw) hopen

/-- A variable: `FmapLater` at a mapped position. -/
private lemma fmapLater_var {jL n} : FmapLaterOK jL (.var n) := by
  refine FmapLaterOK.of_open fun PL hPL i d σ σ' Ss Cs body c _ hopen _ hb W fns₁ fns₂ v₁ v₂ hW F FL
    V WL EL q₁ hWL TV _ R hR => ?_
  obtain ⟨E, hE, V⟩ := VRelE.var_def.mp V
  obtain ⟨hlt, E', f₁, f₂, hE', hf₁, hf₂, e₁, e₂⟩ := c.fmap_var hopen hb hE F.len₁ F.len₂
  rw [e₁] at R
  rw [e₂]
  have hS : (Typ.var n).substAll Ss = E.type := by
    have h := c.typeS n hlt
    rw [hE, Option.map_some] at h
    simp only [Typ.substAll, List.getD_eq_getElem?_getD, h, Option.getD_some]
  rw [Typ.freeze_var_lt hlt, hS] at TV
  exact (FL n hlt E E' f₁ f₂ hE hE' hf₁ hf₂ le_rfl (World.le.refl W) hW V hWL TV R hR).imp
    fun _ _ h => VRelE.var_def.mpr ⟨E', hE', h⟩

/-- A product. -/
private lemma fmapLater_prod {jL A1 A2} : FmapLaterOK jL A1 → FmapLaterOK jL A2 →
    FmapLaterOK jL (A1 ⨂ A2) := by
  intro ih1 ih2
  refine FmapLaterOK.of_open
    fun PL hPL i d σ σ' Ss Cs body c hC hopen hF hb W fns₁ fns₂ v₁ v₂ hW F FL V WL EL q₁ hWL TV TF
      R hR => ?_
  cases hC with | prod hA1 hA2 =>
  rw [Typ.freeze_prod] at hF TV
  rw [Typ.freeze_prod, Term.fmap_prod (by rwa [← Typ.freeze_prod])] at hb
  obtain rfl := (Term.nlam_lam_inj hb).symm
  obtain ⟨body₁, hb₁⟩ := Term.fmap_nlam (A1.freeze d (SemEnv.types (σ.drop d))) Ss Cs
  obtain ⟨body₂, hb₂⟩ := Term.fmap_nlam (A2.freeze d (SemEnv.types (σ.drop d))) Ss Cs
  have hfcl₁ := F.closed₁ c.len
  have hfcl₂ := F.closed₂ c.len
  rw [fmap_prod_subs F.len₁] at R
  rw [fmap_prod_subs F.len₂]
  rw [VRelE.prod_eq] at V
  obtain ⟨a₁, a₂, b₁, b₂, rfl, rfl, Va, Vb⟩ := V
  cases TV with | pair Ta Tb =>
  obtain ⟨r₁, q₁, ε', rfl, Rb₁, Rb₂⟩ := Eval.fmap_pair_inv hb₁ hb₂ F.len₁ hfcl₁ R
  have Tb₁ := HasType.fmap_body (c.wf_freeze hA1) c.len c.closedS c.closedC hb₁ F.len₁ TF Ta
  have hle := hPL.le hWL Tb₁ Rb₁
  obtain ⟨r₂, E₂, S₁, X₁, Vr⟩ :=
    ih1 PL hPL c hA1 hF.1 hb₁ hW F FL Va hWL Ta TF Rb₁ (.le (World.onlyL_le Rb₂.incr) hR)
  obtain ⟨q₂, E₃, S₂, X₂, Vq⟩ :=
    ih2 PL hPL c hA2 hF.2 hb₂ X₁.wf (F.mono X₁.toLe) (FL.mono X₁.toLe)
      (VRelE.mono c.good.mono X₁.toLe Vb) (hPL.eval hWL Tb₁ Rb₁) (hasTypeL_mono hle Tb)
      (fun k hS hC hf => hasTypeL_mono hle (TF k hS hC hf)) Rb₂ (hR.trans (.le X₁.toLe .refl))
  refine ⟨MVal.pair r₂ q₂, E₃, Eval.fmap_pair hb₁ hb₂ F.len₂ hfcl₂ S₁ S₂, X₁.trans X₂, ?_⟩
  rw [VRelE.prod_eq]
  exact ⟨r₁, r₂, q₁, q₂, rfl, rfl, VRelE.mono c.good'.mono X₂.toLe Vr, Vq⟩

/-- A sum. -/
private lemma fmapLater_sum {jL A1 A2} : FmapLaterOK jL A1 → FmapLaterOK jL A2 →
    FmapLaterOK jL (A1 ⨁ A2) := by
  intro ih1 ih2
  refine FmapLaterOK.of_open
    fun PL hPL i d σ σ' Ss Cs body c hC hopen hF hb W fns₁ fns₂ v₁ v₂ hW F FL V WL EL q₁ hWL TV TF
      R hR => ?_
  cases hC with | sum hA1 hA2 =>
  rw [Typ.freeze_sum] at hF TV
  rw [Typ.freeze_sum, Term.fmap_sum (by rwa [← Typ.freeze_sum])] at hb
  obtain rfl := (Term.nlam_lam_inj hb).symm
  obtain ⟨body₁, hb₁⟩ := Term.fmap_nlam (A1.freeze d (SemEnv.types (σ.drop d))) Ss Cs
  obtain ⟨body₂, hb₂⟩ := Term.fmap_nlam (A2.freeze d (SemEnv.types (σ.drop d))) Ss Cs
  have hfcl₁ := F.closed₁ c.len
  have hfcl₂ := F.closed₂ c.len
  rw [fmap_sum_subs F.len₁] at R
  rw [fmap_sum_subs F.len₂]
  rw [VRelE.sum_eq] at V
  rcases V with ⟨a₁, a₂, rfl, rfl, Va⟩ | ⟨b₁, b₂, rfl, rfl, Vb⟩
  · cases TV with | in1 _ Ta =>
    obtain ⟨r₁, rfl, Rb₁⟩ := Eval.fmap_case_in1_inv hb₁ F.len₁ hfcl₁ R
    obtain ⟨r₂, E₂, S, X, Vr⟩ := ih1 PL hPL c hA1 hF.1 hb₁ hW F FL Va hWL Ta TF Rb₁ hR
    refine ⟨MVal.in1 r₂, E₂, Eval.fmap_case_in1 hb₁ F.len₂ hfcl₂ S, X, ?_⟩
    rw [VRelE.sum_eq]; exact .inl ⟨r₁, r₂, rfl, rfl, Vr⟩
  · cases TV with | in2 _ Tb =>
    obtain ⟨r₁, rfl, Rb₂⟩ := Eval.fmap_case_in2_inv hb₂ F.len₁ hfcl₁ R
    obtain ⟨r₂, E₂, S, X, Vr⟩ := ih2 PL hPL c hA2 hF.2 hb₂ hW F FL Vb hWL Tb TF Rb₂ hR
    refine ⟨MVal.in2 r₂, E₂, Eval.fmap_case_in2 hb₂ F.len₂ hfcl₂ S, X, ?_⟩
    rw [VRelE.sum_eq]; exact .inr ⟨r₁, r₂, rfl, rfl, Vr⟩

/-- A function type: a closure, related by `fmap_arr_rel`. -/
private lemma fmapLater_arr {jL T A2} : FmapLaterOK jL (T ⟶ A2) := by
  refine FmapLaterOK.of_open
    fun PL hPL i d σ σ' Ss Cs body c hC hopen _ hb W fns₁ fns₂ v₁ v₂ hW F _ V WL EL q₁ _ _ _ R _ =>
      ?_
  obtain ⟨b₁, b₂, e₁, e₂, V'⟩ := fmap_arr_rel fmap_ok c hC hopen hb F V
  rw [e₁] at R
  rw [e₂]
  obtain ⟨rfl, -⟩ := Eval.value_inv (v := ⟨Term.lam b₁, IsMValue.lam⟩) R
  exact Rel.runR.value (v₂ := ⟨Term.lam b₂, IsMValue.lam⟩) hW V'

/-- A signal type: polynomial only where closed. -/
private lemma fmapLater_sig {jL A'} : FmapLaterOK jL (.sig A') :=
  FmapLaterOK.of_open fun _ _ _ d σ _ _ _ _ _ _ hopen hF _ => by
    have h : (A'.freeze d (SemEnv.types (σ.drop d))).Closed := hF
    exact absurd (Typ.Wf.sig h) hopen

/-- A μ-type: `fmap` runs a `recur`, so `recur_later` with the `fmap` lemma for
the body. -/
private lemma fmapLater_mu {jL A'} : FmapLaterOK jL A' → FmapLaterOK jL (μ A') := by
  intro ih
  refine FmapLaterOK.of_open
    fun PL hPL i d σ σ' Ss Cs body c hC hopen hF hb W fns₁ fns₂ v₁ v₂ hW F FL V WL EL q₁ hWL TV TF
      R hR => ?_
  have hC' : (μ A').Wf σ'.length := by rw [c.len']; exact hC
  have hA'w : A'.Wf (σ.length + 1) := hC.mu_body
  have hS := hC.muBody_closed c.good
  have hT := hC'.muBody_closed c.good'
  obtain ⟨hF', hF1⟩ := c.mu_class (fun h => h) Typ.PolyAt.substAll hC hopen hF
  rw [c.typeS' hC] at TV
  rw [c.fmap_mu_body hC hopen hb F.len₁] at R
  rw [c.fmap_mu_body hC hopen hb F.len₂]
  -- the `PL` worlds where the functions are typed too
  let PL' : World → Prop := fun W => PL W ∧
    ∀ k (hS : k < Ss.length) (hC : k < Cs.length) (hf : k < fns₁.length),
      ⊢[W.Δ₁, W.ε₁.now.type] (fns₁[k]'hf).val ⦂ Ss[k]'hS ⟶ Cs[k]'hC
  have hPL' : PastL jL PL' :=
    ⟨fun h => hPL.wf h.1, fun h T R => ⟨hPL.eval h.1 T R,
      fun k hS hC hf => hasTypeL_mono (hPL.le h.1 T R) (h.2 k hS hC hf)⟩⟩
  refine recur_later hPL' ih hC hF1 c.good c.canon hT (eB := SemTy.cap (μ A') σ') rfl
    (SemTy.cap_good hC' c.good') (SemTy.cap_canonBelow hC' c.good'.closed c.canon')
    (fun j W' => FmapFns d σ σ' Ss Cs j W' fns₁ fns₂)
    (fun j W' => FmapLater jL PL d σ σ' j W' fns₁ fns₂)
    ⟨fun h F => F.mono h, fun h F => F.down h, fun F T => F.tick (Nat.lt_succ_self _) T⟩
    (fun h FL => FL.mono h) (fun h FL => FL.down h)
    (fun F' => c.rebStep_typed₂ hC F'.toFmapTyped)
    (fun hW' => c.rebStep_typed hC F.len₁ hW'.2)
    ?_ ?_ F FL hW V ⟨hWL, TF⟩ TV R hR
  · intro j W' c₁ c₂ hj F' hW' Vc
    have R := fmap_ok (A := μ A') (c.down hj) hC hb hW' F' Vc
    rw [(c.down hj).fmap_mu_body hC hopen hb F'.len₁,
      (c.down hj).fmap_mu_body hC hopen hb F'.len₂] at R
    exact R
  · -- the step: `fmap` of the body with `pr2` at the μ's variable
    intro j W' w₁ w₂ hj F' FL' hW' Vw WL' EL' r₁ hWL' Tw Rw hRw
    obtain ⟨body', hb'⟩ := Term.fmap_nlam (A'.freeze (d + 1) (SemEnv.types (σ.drop d)))
      (((μ A').substAll σ.types ⨂ (μ A').substAll σ'.types) :: Ss)
      ((μ A').substAll σ'.types :: Cs)
    obtain ⟨r, rfl, Rb⟩ := Eval.rebStep_inv hb' F'.len₁ (F'.closed₁ c.len) Rw
    have hsubS : (A'.freeze (d + 1) (SemEnv.types (σ.drop d))).substAll
        (((μ A').substAll σ.types ⨂ (μ A').substAll σ'.types) :: Ss) =
        (A'.muBody σ.types).sub ((μ A').substAll σ.types ⨂ (μ A').substAll σ'.types) := by
      rw [c.freeze_succ_S hA'w, Typ.muBody_sub (by simpa using hA'w) c.good.closed]
    obtain ⟨r₂, E₂, S, X, Vr⟩ :=
      ih PL hPL (c.mu_step hC hj) hA'w hF' hb' hW' (F'.mu_step hS hT) FL'.mu_step Vw hWL'.1
        (hsubS ▸ Tw) (HasType.fns_cons (pr2Fn_typed hS hT) hWL'.2) Rb hRw
    exact ⟨MVal.cons (A'.muBody σ'.types) r₂, E₂, Eval.rebStep hb' F'.len₂ (F'.closed₂ c.len) S, X,
      (VRelE.mu_unfold hC').mpr ⟨r, r₂, rfl, rfl, Vr⟩⟩

/-- **The `fmap` lemma, the left ahead**, for every type. -/
theorem fmap_later {jL} : ∀ {A : Typ}, FmapLaterOK jL A := by
  intro A
  induction A with
  | unit => exact fmapLater_of_closed fun _ => Typ.Wf.unit
  | var k => exact fmapLater_var
  | prod A1 A2 ih1 ih2 => exact fmapLater_prod ih1 ih2
  | sum A1 A2 ih1 ih2 => exact fmapLater_sum ih1 ih2
  | arr T A2 _ _ => exact fmapLater_arr
  | delayA A' _ =>
      exact fmapLater_of_closed fun h => by cases h with | delayA h => exact Typ.Wf.delayA h
  | delayE A' _ =>
      exact fmapLater_of_closed fun h => by cases h with | delayE h => exact Typ.Wf.delayE h
  | chan A' _ => exact fmapLater_of_closed fun h => by cases h with | chan h => exact Typ.Wf.chan h
  | sig A' _ => exact fmapLater_sig
  | mu A' ih => exact fmapLater_mu ih

-----------------------------------------
-- A `recur` over a closed μ-type      --
-----------------------------------------

/-- `recur_later` at a closed μ-type with a polynomial functor. -/
theorem recur_later_closed {jL} {PL : World → Prop} (hPL : PastL jL PL) {A B : Typ} {i}
    (hPoly : A.Polynomial) (hA : (μ A).Closed) (hB : B.Closed) {s₁ s₂ : Term}
    (Q P : Nat → World → Prop) : (∀ {j W W'}, W.le W' → P j W → P j W') →
    (∀ {j k W}, k ≤ j → P j W → P k W) → RecurSteps Q A B s₁ s₂ →
    (∀ {W}, PL W → [A.sub (μ A ⨂ B)] ⊢[W.Δ₁, W.ε₁.now.type] s₁ ⦂ B) →
    (∀ {j W} {w₁ w₂ : MVal}, j ≤ i → Q j W → P j W → W.Wf j →
      VRelE A [SemTy.canon (μ A ⨂ B)] j W w₁ w₂ →
      ∀ ⦃WL EL⦄ ⦃r₁ : MVal⦄, PL WL →
        (⊢[WL.Δ₁, WL.ε₁.now.type] w₁.val ⦂ A.sub (μ A ⨂ B)) →
        (s₁.sub w₁.val, WL.ε₁) ⇓ (r₁, EL) → World.Reach jL (WL.onlyL EL) j W →
        Rel.runR (VRelE B []) j W r₁ (s₂.sub w₂.val)) →
    ∀ {W} {c₁ c₂ : MVal}, Q i W → P i W → W.Wf i → VRel i (μ A) W c₁ c₂ →
      ∀ ⦃WL EL⦄ ⦃r₁ : MVal⦄, PL WL → (⊢[WL.Δ₁, WL.ε₁.now.type] c₁.val ⦂ μ A) →
        (Term.recur A B s₁ c₁.val, WL.ε₁) ⇓ (r₁, EL) → World.Reach jL (WL.onlyL EL) i W →
        Rel.runR (VRelE B []) i W r₁ (Term.recur A B s₂ c₂.val) := by
  intro hPm hPd hS hTL HS
  have hF : A.muBody (SemEnv.types ([] : SemEnv)) = A := Typ.muBody_nil
  have hsub := Typ.muBody_nil_sub (A := A) (B := B)
  intro W c₁ c₂ hQ hP hW V WL EL r₁ hWL Tc Rr hR
  have R := recur_later (ρ := []) (i := i) hPL fmap_later hA (by rw [hF]; exact hPoly)
    SemEnv.All.nil SemEnv.All.nil hB (eB := SemTy.canon B) rfl (SemTy.canon_good hB)
    SemTy.canon_canonBelow Q P hS.toLater hPm hPd (fun hQ => hsub.symm ▸ hS.typed hQ)
    (fun hW => by rw [hsub]; exact hTL hW)
    (fun _ hQ hW Vc => hF.symm ▸ TRel.recur_val hB hS hQ hW Vc)
    (fun hj hQ hP hW Vw _ _ _ hWL Tw Rw hRw =>
      HS hj hQ hP hW (SemTy.pairE_cap_nil ▸ Vw) hWL (by rw [hsub] at Tw; exact Tw) Rw hRw)
    hQ hP hW V
  rw [hF] at R
  exact R hWL (by rw [SemEnv.types_nil, Typ.substAll_nil]; exact Tc) Rr hR

end Equality
