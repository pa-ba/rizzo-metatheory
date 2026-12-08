import Rizzo.Equality.Laws
import Rizzo.Equality.MuStable
import Rizzo.Progress

/-!
β at a stable value `u` (`Term.StableVal`), with `x` used anywhere in the body.
The left evaluates `u` once; the right re-evaluates it wherever `x` is used,
allocating a fresh copy of each `s :: never`. Copies are related to the left's
signal without an island, since neither is ever updated (`World.Linked`).
-/

open Typ Term

namespace Equality

/-- Related values are related in every world reached. -/
lemma VRel.reach {j A W k W'} {v₁ v₂ : MVal} : VRel j A W v₁ v₂ → World.Reach j W k W' →
    VRel k A W' v₁ v₂ :=
  fun V R => R.lift (P := fun j W => VRel j A W v₁ v₂) (fun h V => V.mono h) (fun h V => V.down h)
    (fun T V => V.tick T) V

/-- Related substitutions are related in every world reached. -/
lemma CRel.reach {j Γ W k W' γ₁ γ₂} : CRel j Γ W γ₁ γ₂ → World.Reach j W k W' → CRel k Γ W' γ₁ γ₂ :=
  fun C R => R.lift (P := fun j W => CRel j Γ W γ₁ γ₂) (fun h C => C.mono h) (fun h C => C.down h)
    (fun T C => C.tick T) C

---------------------------------
-- The entry of a stable term  --
---------------------------------

/-- The entry for a stable variable: the left's value `w₁` against the right's
closed term `s₂`, which builds a copy wherever it is evaluated, related part by
part. `case` and `recur` relate the right's continuation at every related
payload/scrutinee in every world reached, since the right computes those later. -/
inductive StableRel : Nat → Typ → World → MVal → Term → Prop
  | val {j A W} {v₁ v₂ : MVal} : VRel j A W v₁ v₂ → StableRel j A W v₁ v₂.val
  | sig {j A W l₁ h₁ b p₂} : A.Closed → W.ε₁.now.lookup l₁ = some ⟨A, h₁, b, MVal.never⟩ →
      StableRel j A W h₁ p₂ → StableRel j (.sig A) W (MVal.loc l₁) (Term.sig A p₂ Term.never)
  | in1 {j A B W v₁ s₂} : StableRel j A W v₁ s₂ →
      StableRel j (A ⨁ B) W (MVal.in1 v₁) (Term.in1 s₂)
  | in2 {j A B W v₁ s₂} : StableRel j B W v₁ s₂ →
      StableRel j (A ⨁ B) W (MVal.in2 v₁) (Term.in2 s₂)
  | pair {j A B W a₁ a₂ c₁ c₂} : StableRel j A W a₁ a₂ → StableRel j B W c₁ c₂ →
      StableRel j (A ⨂ B) W (MVal.pair a₁ c₁) (Term.pair a₂ c₂)
  | cons {j F W v₁ s₂} : (μ F).Closed → StableRel j (F.sub (μ F)) W v₁ s₂ →
      StableRel j (μ F) W (MVal.cons F v₁) (Term.cons F s₂)
  | tail {j A W l₁ s₂} : StableRel j (.sig A) W (MVal.loc l₁) s₂ →
      StableRel j (Ⓔ (.sig A)) W (MVal.tail l₁) (Term.tail s₂)
  | watch {j A W l₁ s₂} : StableRel j (.sig (A ⨁ 𝟭)) W (MVal.loc l₁) s₂ →
      StableRel j (Ⓔ A) W (MVal.watch l₁) (Term.watch s₂)
  | select {j A B W u₁ w₁ s₂ t₂} : A.Closed → B.Closed → StableRel j (Ⓔ A) W u₁ s₂ →
      StableRel j (Ⓔ B) W w₁ t₂ →
      StableRel j (Ⓔ ((A ⨁ B) ⨁ (A ⨂ B))) W (u₁.select w₁) (Term.select s₂ t₂)
  | wait {j A W κ₁ s₂} : StableRel j (.chan A) W (MVal.chan κ₁) s₂ →
      StableRel j (Ⓔ A) W (MVal.wait κ₁) (Term.wait s₂)
  | appE {j A B W d₁ u₁ s₂ t₂} : StableRel j (Ⓐ (A ⟶ B)) W d₁ s₂ →
      StableRel j (Ⓔ A) W u₁ t₂ → StableRel j (Ⓔ B) W (d₁.appE u₁) (Term.appE s₂ t₂)
  | pr1 {j A B W a₁ c₁ s₂} : StableRel j (A ⨂ B) W (MVal.pair a₁ c₁) s₂ →
      StableRel j A W a₁ (Term.pr1 s₂)
  | pr2 {j A B W a₁ c₁ s₂} : StableRel j (A ⨂ B) W (MVal.pair a₁ c₁) s₂ →
      StableRel j B W c₁ (Term.pr2 s₂)
  | appA {j A B W f₁ u₁ s₂ t₂} : StableRel j (Ⓐ (A ⟶ B)) W (MVal.delay f₁) s₂ →
      StableRel j (Ⓐ A) W (MVal.delay u₁) t₂ →
      StableRel j (Ⓐ B) W (MVal.delay (Term.app f₁ u₁)) (Term.appA s₂ t₂)
  | case1 {j A₁ A₂ B W a₁ w₁ s₂ b₁ b₂} : StableRel j (A₁ ⨁ A₂) W (MVal.in1 a₁) s₂ →
      (∀ k W', World.Reach j W k W' → W'.Wf k → ∀ a₂ : MVal, VRel k A₁ W' a₁ a₂ →
        StableRel k B W' w₁ (b₁.sub a₂.val)) →
      StableRel j B W w₁ (Term.case s₂ b₁ b₂)
  | case2 {j A₁ A₂ B W a₁ w₁ s₂ b₁ b₂} : StableRel j (A₁ ⨁ A₂) W (MVal.in2 a₁) s₂ →
      (∀ k W', World.Reach j W k W' → W'.Wf k → ∀ a₂ : MVal, VRel k A₂ W' a₁ a₂ →
        StableRel k B W' w₁ (b₂.sub a₂.val)) →
      StableRel j B W w₁ (Term.case s₂ b₁ b₂)
  | recur {j F B W v₁ w₁ s₂ t₂} : StableRel j (μ F) W v₁ t₂ →
      (∀ k W', World.Reach j W k W' → W'.Wf k → ∀ c₂ : MVal, VRel k (μ F) W' v₁ c₂ →
        Rel.runR (VRelE B []) k W' w₁ (Term.recur F B s₂ c₂.val)) →
      StableRel j B W w₁ (Term.recur F B s₂ t₂)

namespace StableRel

/-- The entry holds in every world reached. -/
lemma reach {j A W w₁ s₂} (S : StableRel j A W w₁ s₂) {k W'} : World.Reach j W k W' →
    StableRel k A W' w₁ s₂ := by
  intro R
  induction S generalizing k W' with
  | val V => exact .val (V.reach R)
  | sig hA hl _ ih =>
      obtain ⟨b', lk⟩ := R.lookup_never hl
      exact .sig hA lk (ih R)
  | in1 _ ih => exact .in1 (ih R)
  | in2 _ ih => exact .in2 (ih R)
  | pair _ _ iha ihc => exact .pair (iha R) (ihc R)
  | cons hF _ ih => exact .cons hF (ih R)
  | tail _ ih => exact .tail (ih R)
  | watch _ ih => exact .watch (ih R)
  | select hA hB _ _ ihu ihw => exact .select hA hB (ihu R) (ihw R)
  | wait _ ih => exact .wait (ih R)
  | appE _ _ ihd ihu => exact .appE (ihd R) (ihu R)
  | pr1 _ ih => exact .pr1 (ih R)
  | pr2 _ ih => exact .pr2 (ih R)
  | appA _ _ ihs iht => exact .appA (ihs R) (iht R)
  | case1 _ P ih _ => exact .case1 (ih R) (fun k' W'' R' => P k' W'' (R.trans R'))
  | case2 _ P ih _ => exact .case2 (ih R) (fun k' W'' R' => P k' W'' (R.trans R'))
  | recur _ P ih => exact .recur (ih R) (fun k' W'' R' => P k' W'' (R.trans R'))

lemma mono {j A W W' w₁ s₂} : StableRel j A W w₁ s₂ → W.le W' → StableRel j A W' w₁ s₂ :=
  fun S h => S.reach (.le h .refl)

lemma down {j k A W w₁ s₂} : StableRel j A W w₁ s₂ → k ≤ j → StableRel k A W w₁ s₂ :=
  fun S hk => S.reach (.down hk .refl)

lemma tick {j A W W' τ w₁ s₂} : StableRel (j + 1) A W w₁ s₂ → Tick j W τ W' →
    StableRel j A W' w₁ s₂ :=
  fun S T => S.reach (.tick T .refl)

/-- **The right builds its copy**, alone, in any future world, to a value related
to the left's. -/
lemma run {j A W w₁ s₂} : StableRel j A W w₁ s₂ →
    ∀ {W'}, W.le W' → W'.Wf j → Rel.runR (VRel · A) j W' w₁ s₂ := by
  intro S W' hle hW'
  induction S generalizing W' with
  | val V => exact Rel.runR.value hW' (V.mono hle)
  | @sig _ A _ _ _ _ _ hA hl _ ih =>
      obtain ⟨v₂, E₂, R₂, X₁, V⟩ := ih hle hW'
      have R : (Term.sig A v₂.val Term.never, E₂) ⇓ (MVal.loc E₂.store.alloc,
          E₂.store.insert E₂.store.alloc ⟨A, v₂, false, MVal.never⟩ E₂.store.alloc_fresh ⧸
            E₂.chans) :=
        .sig (.value v₂.property) (.value IsMValue.never)
      have X₂ := World.Ext.onlyR X₁.wf (.sig (V.typed hA).2 (.never (.sig hA))) R
      have lk := Store.lookup_insert E₂.store.alloc (⟨A, v₂, false, MVal.never⟩ : Sig) E₂.store
        E₂.store.alloc_fresh
      have hl' := AList.le.lookup hle.now₁ hl
      refine ⟨_, _, .sig R₂ (.value IsMValue.never), X₁.trans X₂, ?_⟩
      exact VRel.sig_def.mpr ⟨_, _, _, _, rfl, rfl, hl', lk, rfl, rfl, V.mono X₂.toLe,
        .inr ⟨⟨_, _, .refl _, hl', rfl⟩, ⟨_, _, .refl _, lk, rfl⟩⟩⟩
  | in1 _ ih =>
      obtain ⟨v₂, E₂, R₂, X, V⟩ := ih hle hW'
      exact ⟨_, E₂, .in1 R₂, X, VRel.in1 V⟩
  | in2 _ ih =>
      obtain ⟨v₂, E₂, R₂, X, V⟩ := ih hle hW'
      exact ⟨_, E₂, .in2 R₂, X, VRel.in2 V⟩
  | pair _ _ iha ihc =>
      obtain ⟨a₂, E₂, Ra, X₁, Va⟩ := iha hle hW'
      obtain ⟨c₂, E₂', Rc, X₂, Vc⟩ := ihc (hle.trans X₁.toLe) X₁.wf
      exact ⟨_, E₂', .pair Ra Rc, X₁.trans X₂, VRel.pair (Va.mono X₂.toLe) Vc⟩
  | cons hF _ ih =>
      obtain ⟨v₂, E₂, R₂, X, V⟩ := ih hle hW'
      exact ⟨_, E₂, .cons R₂, X, VRel.cons hF V⟩
  | tail _ ih =>
      obtain ⟨v₂, E₂, R₂, X, V⟩ := ih hle hW'
      obtain ⟨-, l₂, -, -, -, rfl, -⟩ := VRel.sig_def.mp V
      exact ⟨_, E₂, .tail R₂, X, VRel.tail_loc V⟩
  | watch _ ih =>
      obtain ⟨v₂, E₂, R₂, X, V⟩ := ih hle hW'
      obtain ⟨-, l₂, -, -, -, rfl, -⟩ := VRel.sig_def.mp V
      exact ⟨_, E₂, .watch R₂, X, VRel.watch_loc V⟩
  | select hA hB _ _ ihu ihw =>
      obtain ⟨u₂, E₂, Ru, X₁, Vu⟩ := ihu hle hW'
      obtain ⟨w₂, E₂', Rw, X₂, Vw⟩ := ihw (hle.trans X₁.toLe) X₁.wf
      exact ⟨_, E₂', .select Ru Rw, X₁.trans X₂, VRel.select hA hB (Vu.mono X₂.toLe) Vw⟩
  | @wait j _ _ _ _ _ ih =>
      have hrefl := reflBelow j
      obtain ⟨v₂, E₂, R₂, X, V⟩ := ih hle hW'
      obtain ⟨κ₁, κ₂, h₁, h₂, hb, hκ₁, hκ₂⟩ := VRel.chan_def.mp V
      cases h₁
      obtain rfl : v₂ = MVal.chan κ₂ := Subtype.ext h₂
      exact ⟨_, E₂, .wait R₂, X, VRel.wait hrefl hb hκ₁ hκ₂⟩
  | appE _ _ ihd ihu =>
      obtain ⟨d₂, E₂, Rd, X₁, Vd⟩ := ihd hle hW'
      obtain ⟨u₂, E₂', Ru, X₂, Vu⟩ := ihu (hle.trans X₁.toLe) X₁.wf
      obtain ⟨t₁, t₂, rfl, rfl, -⟩ := Vd.delayA_wf
      exact ⟨_, E₂', .appE Rd Ru, X₁.trans X₂, VRel.appE (Vd.mono X₂.toLe) Vu⟩
  | pr1 _ ih =>
      obtain ⟨v₂, E₂, R₂, X, V⟩ := ih hle hW'
      obtain ⟨a₁, a₂, c₁, c₂, h, rfl, Va, -⟩ := VRel.prod_def.mp V
      obtain ⟨rfl, rfl⟩ := MVal.pair_inj h
      exact ⟨_, E₂, .pr1 R₂, X, Va⟩
  | pr2 _ ih =>
      obtain ⟨v₂, E₂, R₂, X, V⟩ := ih hle hW'
      obtain ⟨a₁, a₂, c₁, c₂, h, rfl, -, Vc⟩ := VRel.prod_def.mp V
      obtain ⟨rfl, rfl⟩ := MVal.pair_inj h
      exact ⟨_, E₂, .pr2 R₂, X, Vc⟩
  | appA _ _ ihs iht =>
      obtain ⟨d₂, E₂, Rs, X₁, Vs⟩ := ihs hle hW'
      obtain ⟨-, f₂, -, rfl, -⟩ := Vs.delayA_wf
      obtain ⟨e₂, E₂', Rt, X₂, Vt⟩ := iht (hle.trans X₁.toLe) X₁.wf
      obtain ⟨-, u₂, -, rfl, -⟩ := Vt.delayA_wf
      exact ⟨_, E₂', .appA Rs Rt, X₁.trans X₂, VRel.appA (Vs.mono X₂.toLe) Vt⟩
  | case1 _ _ ihs ihb =>
      obtain ⟨v₂, E₂, R₂, X₁, V⟩ := ihs hle hW'
      rcases VRel.sum_def.mp V with ⟨a₁, a₂, h, rfl, Va⟩ | ⟨_, _, h, -, -⟩
      · obtain rfl := MVal.in1_inj h
        obtain ⟨w₂, E₂', Rb, X₂, Vw⟩ :=
          ihb _ _ (.le (hle.trans X₁.toLe) .refl) X₁.wf a₂ Va (World.le.refl _) X₁.wf
        exact ⟨_, E₂', .case1 R₂ Rb, X₁.trans X₂, Vw⟩
      · cases congrArg Subtype.val h
  | case2 _ _ ihs ihb =>
      obtain ⟨v₂, E₂, R₂, X₁, V⟩ := ihs hle hW'
      rcases VRel.sum_def.mp V with ⟨_, _, h, -, -⟩ | ⟨a₁, a₂, h, rfl, Va⟩
      · cases congrArg Subtype.val h
      · obtain rfl := MVal.in2_inj h
        obtain ⟨w₂, E₂', Rb, X₂, Vw⟩ :=
          ihb _ _ (.le (hle.trans X₁.toLe) .refl) X₁.wf a₂ Va (World.le.refl _) X₁.wf
        exact ⟨_, E₂', .case2 R₂ Rb, X₁.trans X₂, Vw⟩
  | recur _ P ih =>
      obtain ⟨c₂, E₂, R₂, X₁, Vc⟩ := ih hle hW'
      obtain ⟨r₂, E₃, R₃, X₂, Vr⟩ := P _ _ (.le (hle.trans X₁.toLe) .refl) X₁.wf c₂ Vc
      exact ⟨r₂, E₃, Eval.recur_of_value R₂ R₃, X₁.trans X₂, Vr⟩

/-- The right's copy is related to the left's value as a term. -/
lemma toTRel {j A W w₁ s₂} : StableRel j A W w₁ s₂ → W.Wf j → TRel j A W w₁.val s₂ :=
  fun S hW => (S.run (World.le.refl W) hW).toTRel

end StableRel

/-- **The left computes the entry.** The left evaluates a stable value once,
alone; its value is related as an entry (`StableRel`) to the right's instance in
every world reached, at every related right substitution. -/
theorem _root_.Term.StableVal.rel {Δ Γ u A} (S : u.StableVal) (T : Γ ⊢[Δ] u ⦂ A) (hΓ : Ctx.Closed Γ)
    {j W} {γ₁ : List Term} : W.Wf j → W.Over Δ → ⊢C[W.Δ₁, W.ε₁.now.type] γ₁ ⦂ Γ →
    (∀ v ∈ γ₁, IsMValue v) →
    ∃ (w₁ : MVal) (E₁ : Env), (u.subs γ₁ 0, W.ε₁) ⇓ (w₁, E₁) ∧ World.Ext j W (W.onlyL E₁) ∧
      ∀ k W' γ₂, World.Reach j (W.onlyL E₁) k W' → W'.Wf k → W'.Over Δ →
        CRel k Γ W' γ₁ γ₂ → StableRel k A W' w₁ (u.subs γ₂ 0) := by
  intro hW hΔ TL VL
  have tl : ∀ {Γ} {γ₁ : List Term} {W W' : World}, W.le W' →
      (⊢C[W.Δ₁, W.ε₁.now.type] γ₁ ⦂ Γ) → ⊢C[W'.Δ₁, W'.ε₁.now.type] γ₁ ⦂ Γ :=
    fun h G => G.le (Heap.le.type _ _ h.now₁) h.chans₁
  have sub : ∀ {Γ} {γ₁ : List Term} {W : World} {t B}, W.Over Δ →
      (⊢C[W.Δ₁, W.ε₁.now.type] γ₁ ⦂ Γ) → (Γ ⊢[Δ] t ⦂ B) → ⊢{W.ε₁} t.subs γ₁ 0 ⦂ B :=
    fun hΔ G T => HasType.subs_top G (T.le (AList.le_empty _) hΔ.le₁)
  have leaf : ∀ {Γ} {γ₁ : List Term} {v B}, (Γ ⊢[Δ] v ⦂ B) →
      (∀ {γ : List Term}, γ.length = Γ.length → (∀ u ∈ γ, IsMValue u) →
        IsMValue (v.subs γ 0)) → Ctx.Closed Γ →
      ∀ {W}, W.Wf j → W.Over Δ → (⊢C[W.Δ₁, W.ε₁.now.type] γ₁ ⦂ Γ) →
      (∀ v ∈ γ₁, IsMValue v) → ∃ (w₁ : MVal) (E₁ : Env),
        (v.subs γ₁ 0, W.ε₁) ⇓ (w₁, E₁) ∧ World.Ext j W (W.onlyL E₁) ∧
        ∀ k W' γ₂, World.Reach j (W.onlyL E₁) k W' → W'.Wf k → W'.Over Δ →
          CRel k Γ W' γ₁ γ₂ → StableRel k B W' w₁ (v.subs γ₂ 0) := by
    intro Γ γ₁ v B Tv P hΓ W hW hΔ G VL
    have p₁ := P G.length VL
    refine ⟨⟨_, p₁⟩, W.ε₁, .value p₁, ?_, fun k W' γ₂ _ hW' hΔ' C => ?_⟩
    · rw [World.onlyL_self]; exact World.ExtW.refl hW
    · obtain ⟨_, _, V⟩ := value_rel P Tv hΓ hW' hΔ' C
      exact .val V
  -- the left's values are typed, so their form is known by their type
  have ty : ∀ {Γ} {γ₁ : List Term} {W : World} {t B w E}, W.Wf j → W.Over Δ →
      (⊢C[W.Δ₁, W.ε₁.now.type] γ₁ ⦂ Γ) → (Γ ⊢[Δ] t ⦂ B) → (t.subs γ₁ 0, W.ε₁) ⇓ (w, E) →
      ⊢{E} w.val ⦂ B :=
    fun hW hΔ G T R => (Eval.preserve ⟨sub hΔ G T, hW.nowL⟩ R).term
  have branch : ∀ {Γ A'} {γ₁ : List Term} {W : World} {a : MVal}, W.Wf j →
      (⊢C[W.Δ₁, W.ε₁.now.type] γ₁ ⦂ Γ) → (∀ v ∈ γ₁, IsMValue v) →
      (⊢[W.Δ₁, W.ε₁.now.type] a.val ⦂ A') →
      (⊢C[W.Δ₁, W.ε₁.now.type] (a.val :: γ₁) ⦂ (A' :: Γ)) ∧ ∀ v ∈ a.val :: γ₁, IsMValue v :=
    fun {_ _ _ _ a} _ G VL Ta =>
      ⟨.cons Ta G, fun v hv => (List.mem_cons.mp hv).elim (· ▸ a.property) (VL v)⟩
  induction S generalizing Γ γ₁ A W with
  | var => exact leaf T (Term.var_subs_isMValue T) hΓ hW hΔ TL VL
  | unit => exact leaf T (fun _ _ => IsMValue.unit) hΓ hW hΔ TL VL
  | chan => exact leaf T (fun _ _ => IsMValue.chan) hΓ hW hΔ TL VL
  | lam => exact leaf T (fun _ _ => IsMValue.lam) hΓ hW hΔ TL VL
  | never => exact leaf T (fun _ _ => IsMValue.never) hΓ hW hΔ TL VL
  | delay => exact leaf T (fun _ _ => IsMValue.delay) hΓ hW hΔ TL VL
  | wait _ ih =>
      cases T with | wait Tt =>
      obtain ⟨w, E, R, X, L⟩ := ih Tt hΓ hW hΔ TL VL
      obtain ⟨κ, hκ⟩ := HasType.chan_value (ty hW hΔ TL Tt R) w.property
      obtain rfl : w = MVal.chan κ := Subtype.ext hκ
      exact ⟨_, E, .wait R, X, fun k W' γ₂ hR hW' hΔ' C => .wait (L k W' γ₂ hR hW' hΔ' C)⟩
  | in1 _ ih =>
      cases T with | in1 _ Tt =>
      obtain ⟨w, E, R, X, L⟩ := ih Tt hΓ hW hΔ TL VL
      exact ⟨_, E, .in1 R, X, fun k W' γ₂ hR hW' hΔ' C => .in1 (L k W' γ₂ hR hW' hΔ' C)⟩
  | in2 _ ih =>
      cases T with | in2 _ Tt =>
      obtain ⟨w, E, R, X, L⟩ := ih Tt hΓ hW hΔ TL VL
      exact ⟨_, E, .in2 R, X, fun k W' γ₂ hR hW' hΔ' C => .in2 (L k W' γ₂ hR hW' hΔ' C)⟩
  | cons _ ih =>
      cases T with | cons hF Tt =>
      obtain ⟨w, E, R, X, L⟩ := ih Tt hΓ hW hΔ TL VL
      exact ⟨_, E, .cons R, X, fun k W' γ₂ hR hW' hΔ' C => .cons hF (L k W' γ₂ hR hW' hΔ' C)⟩
  | pair _ _ ihs iht =>
      cases T with | pair Ts Tt =>
      obtain ⟨a, E, Ra, X₁, La⟩ := ihs Ts hΓ hW hΔ TL VL
      obtain ⟨c, E', Rc, X₂, Lc⟩ := iht Tt hΓ X₁.wf (hΔ.mono X₁.toLe) (tl X₁.toLe TL) VL
      exact ⟨_, E', .pair Ra Rc, X₁.trans X₂, fun k W' γ₂ hR hW' hΔ' C =>
        .pair (La k W' γ₂ (.le X₂.toLe hR) hW' hΔ' C) (Lc k W' γ₂ hR hW' hΔ' C)⟩
  | select _ _ ihs iht =>
      cases T with | select hA hB Ts Tt =>
      obtain ⟨a, E, Ra, X₁, La⟩ := ihs Ts hΓ hW hΔ TL VL
      obtain ⟨c, E', Rc, X₂, Lc⟩ := iht Tt hΓ X₁.wf (hΔ.mono X₁.toLe) (tl X₁.toLe TL) VL
      exact ⟨_, E', .select Ra Rc, X₁.trans X₂, fun k W' γ₂ hR hW' hΔ' C =>
        .select hA hB (La k W' γ₂ (.le X₂.toLe hR) hW' hΔ' C) (Lc k W' γ₂ hR hW' hΔ' C)⟩
  | appE _ _ ihs iht =>
      cases T with | appE Ts Tt =>
      obtain ⟨d, E, Rd, X₁, Ld⟩ := ihs Ts hΓ hW hΔ TL VL
      obtain ⟨c, E', Rc, X₂, Lc⟩ := iht Tt hΓ X₁.wf (hΔ.mono X₁.toLe) (tl X₁.toLe TL) VL
      exact ⟨_, E', .appE Rd Rc, X₁.trans X₂, fun k W' γ₂ hR hW' hΔ' C =>
        .appE (Ld k W' γ₂ (.le X₂.toLe hR) hW' hΔ' C) (Lc k W' γ₂ hR hW' hΔ' C)⟩
  | pr1 _ ih =>
      cases T with | pr1 Tt =>
      obtain ⟨w, E, R, X, L⟩ := ih Tt hΓ hW hΔ TL VL
      obtain ⟨a, c, rfl⟩ := HasType.prod_value (ty hW hΔ TL Tt R)
      exact ⟨_, E, .pr1 R, X, fun k W' γ₂ hR hW' hΔ' C => .pr1 (L k W' γ₂ hR hW' hΔ' C)⟩
  | pr2 _ ih =>
      cases T with | pr2 Tt =>
      obtain ⟨w, E, R, X, L⟩ := ih Tt hΓ hW hΔ TL VL
      obtain ⟨a, c, rfl⟩ := HasType.prod_value (ty hW hΔ TL Tt R)
      exact ⟨_, E, .pr2 R, X, fun k W' γ₂ hR hW' hΔ' C => .pr2 (L k W' γ₂ hR hW' hΔ' C)⟩
  | appA _ _ ihs iht =>
      cases T with | appA Ts Tt =>
      obtain ⟨d, E, Rs, X₁, Ls⟩ := ihs Ts hΓ hW hΔ TL VL
      obtain ⟨f, rfl⟩ := HasType.delayA_value (ty hW hΔ TL Ts Rs)
      have TL₁ := tl X₁.toLe TL
      obtain ⟨e, E', Rt, X₂, Lt⟩ := iht Tt hΓ X₁.wf (hΔ.mono X₁.toLe) TL₁ VL
      obtain ⟨u, rfl⟩ := HasType.delayA_value (ty X₁.wf (hΔ.mono X₁.toLe) TL₁ Tt Rt)
      exact ⟨_, E', .appA Rs Rt, X₁.trans X₂, fun k W' γ₂ hR hW' hΔ' C =>
        .appA (Ls k W' γ₂ (.le X₂.toLe hR) hW' hΔ' C) (Lt k W' γ₂ hR hW' hΔ' C)⟩
  | tail _ ih =>
      cases T with | tail Tt =>
      obtain ⟨w, E, R, X, L⟩ := ih Tt hΓ hW hΔ TL VL
      obtain ⟨l, rfl⟩ := HasType.sig_value (ty hW hΔ TL Tt R)
      exact ⟨_, E, .tail R, X, fun k W' γ₂ hR hW' hΔ' C => .tail (L k W' γ₂ hR hW' hΔ' C)⟩
  | watch _ ih =>
      cases T with | watch Tt =>
      obtain ⟨w, E, R, X, L⟩ := ih Tt hΓ hW hΔ TL VL
      obtain ⟨l, rfl⟩ := HasType.sig_value (ty hW hΔ TL Tt R)
      exact ⟨_, E, .watch R, X, fun k W' γ₂ hR hW' hΔ' C => .watch (L k W' γ₂ hR hW' hΔ' C)⟩
  | case _ _ _ ih ih₁ ih₂ =>
      cases T with | case hA₁ hA₂ Tt Tb₁ Tb₂ =>
      obtain ⟨w, E, R, X₁, L⟩ := ih Tt hΓ hW hΔ TL VL
      have Tw := ty hW hΔ TL Tt R
      have TL₁ := tl X₁.toLe TL
      have hΔ₁ := hΔ.mono X₁.toLe
      rcases HasType.sum_value Tw with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · cases Tw with | in1 _ Ta =>
        obtain ⟨TL', VL'⟩ := branch X₁.wf TL₁ VL Ta
        obtain ⟨r, E', Rb, X₂, Lb⟩ := ih₁ Tb₁ (hΓ.cons hA₁) X₁.wf hΔ₁ TL' VL'
        refine ⟨r, E', .case1 R ?_, X₁.trans X₂, fun k W' γ₂ hR hW' hΔ' C =>
          .case1 (L k W' γ₂ (.le X₂.toLe hR) hW' hΔ' C) fun k' W'' R' hW'' a₂ Va => ?_⟩
        · rwa [Term.sub, Term.subs_subs TL]
        · rw [Term.sub, Term.subs_subs_closed C.closedR]
          exact Lb k' W'' _ (hR.trans R') hW'' (R'.over hΔ') (.cons Va (C.reach R'))
      · cases Tw with | in2 _ Ta =>
        obtain ⟨TL', VL'⟩ := branch X₁.wf TL₁ VL Ta
        obtain ⟨r, E', Rb, X₂, Lb⟩ := ih₂ Tb₂ (hΓ.cons hA₂) X₁.wf hΔ₁ TL' VL'
        refine ⟨r, E', .case2 R ?_, X₁.trans X₂, fun k W' γ₂ hR hW' hΔ' C =>
          .case2 (L k W' γ₂ (.le X₂.toLe hR) hW' hΔ' C) fun k' W'' R' hW'' a₂ Va => ?_⟩
        · rwa [Term.sub, Term.subs_subs TL]
        · rw [Term.sub, Term.subs_subs_closed C.closedR]
          exact Lb k' W'' _ (hR.trans R') hW'' (R'.over hΔ') (.cons Va (C.reach R'))
  | @recur s t F B hPoly _ _ ihs iht =>
      cases T with | recur hF hB Ts Tt =>
      have hΓ' : Ctx.Closed (F.sub (μ F ⨂ B) :: Γ) :=
        hΓ.cons (Typ.Wf.sub (hF.mu_body.mono (by omega)) (Typ.Wf.prod hF hB))
      obtain ⟨c, E, Rc, X₁, Lc⟩ := iht Tt hΓ hW hΔ TL VL
      have Tsl : ∀ {W' : World}, W.le W' →
          [F.sub (μ F ⨂ B)] ⊢[W'.Δ₁, W'.ε₁.now.type] s.subs γ₁ 1 ⦂ B := fun h =>
        HasType.subs (Γ := [_]) (tl h TL) (Ts.le (AList.le_empty _) (hΔ.mono h).le₁)
      have Tc := ty hW hΔ TL Tt Rc
      have Tr : ⊢{E} Term.recur F B (s.subs γ₁ 1) c.val ⦂ B :=
        HasType.recur hF hB (Tsl (W' := W.onlyL E) X₁.toLe) Tc
      obtain ⟨r, E', Rr⟩ := Eval.progress ⟨Tr, X₁.wf.nowL⟩
      have X₂ := World.Ext.onlyL X₁.wf Tr Rr
      refine ⟨r, E', Eval.recur_of_value Rc Rr, X₁.trans X₂, fun k W' γ₂ hR hW' hΔ' C => ?_⟩
      show StableRel k B W' r (Term.recur F B (s.subs γ₂ 1) (t.subs γ₂ 0))
      refine .recur (Lc k W' γ₂ (.le X₂.toLe hR) hW' hΔ' C) fun k' W'' R' hW'' c₂ Vc => ?_
      have hS := LogEq.recur_steps (γ₁ := γ₁) (γ₂ := γ₂) hF hB hΓ (.refl Ts) (reflexivity k' Ts hΓ')
      have hPL : PastL j (fun WL => World.Ext j W WL) :=
        ⟨fun h => h.wf, fun h T R => h.trans (World.Ext.onlyL h.wf T R)⟩
      refine recur_later_closed hPL (i := k') hPoly hF hB _ (fun _ _ => True)
        (fun _ _ => trivial) (fun _ _ => trivial) hS (fun h => Tsl h.toLe) ?_
        ⟨le_rfl, C.reach R', R'.over hΔ'⟩ trivial hW'' Vc X₁ Tc Rr (hR.trans R')
      -- a step: the step's entry (`ihs`), by determinism, gives the right's
      intro j₂ W₂ w₁ w₂ _ hQ₂ _ hW₂ Vw WL EL r₁ hWL Tw Rw hRw
      obtain ⟨_, C₂, hΔ₂⟩ := hQ₂
      have Vw' : VRel j₂ (F.sub (μ F ⨂ B)) W₂ w₁ w₂ :=
        VRelE.sub_le (ρ := []) hF.mu_body (Typ.Wf.prod hF hB) Vw
      have TLw := tl hWL.toLe TL
      obtain ⟨TL', VL'⟩ := branch hWL.wf TLw VL Tw
      obtain ⟨w, E'', Rw', -, Lw⟩ := ihs Ts hΓ' hWL.wf (hΔ.mono hWL.toLe) TL' VL'
      rw [Term.sub, Term.subs_subs TLw] at Rw
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Eval.determ Rw' Rw)
      obtain ⟨v₂, E₂, R₂, X, V⟩ :=
        (Lw j₂ W₂ (w₂.val :: γ₂) hRw hW₂ hΔ₂ (.cons Vw' C₂)).run (World.le.refl _) hW₂
      refine ⟨v₂, E₂, ?_, X, V⟩
      rwa [Term.sub, Term.subs_subs_closed C₂.closedR]
  | @sig s A _ ih =>
      cases T with | sig Ts Tn =>
      cases Tn with | never hS =>
      cases hS with | sig hA =>
      obtain ⟨h, E, Rh, X₁, Lh⟩ := ih Ts hΓ hW hΔ TL VL
      have R : (Term.sig A (s.subs γ₁ 0) Term.never, W.ε₁) ⇓ (MVal.loc E.store.alloc,
          E.store.insert E.store.alloc ⟨A, h, false, MVal.never⟩ E.store.alloc_fresh ⧸ E.chans) :=
        .sig Rh (.value IsMValue.never)
      have X := World.Ext.onlyL hW (sub hΔ TL (.sig Ts (.never (.sig hA)))) R
      have hle : (W.onlyL E).le (W.onlyL (E.store.insert E.store.alloc ⟨A, h, false, MVal.never⟩
          E.store.alloc_fresh ⧸ E.chans)) :=
        ⟨(Store.le.insert _ _ _ (Store.alloc_fresh _)).now, AList.refl _, AList.refl _,
          AList.refl _, ChanRen.Le.refl _, fun _ h => h⟩
      refine ⟨_, _, R, X, fun k W' γ₂ hR hW' hΔ' C => ?_⟩
      obtain ⟨b, lk⟩ := hR.lookup_never (Store.lookup_insert _ _ _ E.store.alloc_fresh)
      exact .sig hA lk (Lh k W' γ₂ (.le hle hR) hW' hΔ' C)

----------------------------------------------
-- A substitution with a stable term's entry --
----------------------------------------------

/-- The entries of `SRel`: well-typed `StableRel` pairs. -/
def SEntry (A : Typ) (j : Nat) (W : World) (_ _ : List Term) (e₁ e₂ : Term) : Prop :=
  ∃ w₁ : MVal, e₁ = w₁.val ∧ (⊢[W.Δ₁, W.ε₁.now.type] w₁.val ⦂ A) ∧
    (⊢[W.Δ₂, W.ε₂.now.type] e₂ ⦂ A) ∧ StableRel j A W w₁ e₂

/-- Closing substitutions for `Γ₁ ++ A :: Γ₂` with a stable entry at `|Γ₁|`. -/
abbrev SRel (Γ₁ : Ctx) (A : Typ) (Γ₂ : Ctx) : Nat → World → List Term → List Term → Prop :=
  MidRel (SEntry A) Γ₁ Γ₂

lemma SEntry.mid {A} :
    MidEntry A (SEntry A) where
  mono := fun ⟨w₁, e, T₁, T₂, L⟩ h => ⟨w₁, e, hasTypeL_mono h T₁, hasTypeR_mono h T₂, L.mono h⟩
  typedL := fun ⟨_, e, T₁, _, _⟩ => e ▸ T₁
  typedR := fun ⟨_, _, _, T₂, _⟩ => T₂

/-- `SRel` is a `LaterRel`. -/
lemma SRel.laterRel {Γ₁ A Γ₂} : Ctx.Closed (Γ₁ ++ A :: Γ₂) →
    LaterRel (Γ₁ ++ A :: Γ₂) (SRel Γ₁ A Γ₂) :=
  fun hΓ => MidRel.laterRel SEntry.mid (fun ⟨w₁, e, T₁, T₂, L⟩ hk => ⟨w₁, e, T₁, T₂, L.down hk⟩)
    (fun ⟨w₁, e, T₁, T₂, L⟩ T => ⟨w₁, e, T.typedL T₁, T.typedR T₂, L.tick T⟩) hΓ

------------------------------------
-- Compatibility with a stable term --
------------------------------------

/-- Variables under `SRel`. -/
lemma SRel.var {Δ Γ₁ A Γ₂ i x B} : (Γ₁ ++ A :: Γ₂)[x]? = some B →
    LogEqR Δ (SRel Γ₁ A Γ₂) i (Term.var x) (Term.var x) B :=
  fun h => MidRel.var (fun _ hW _ _ ⟨_, e, _, _, L⟩ => e ▸ L.toTRel hW) h

/-- **The fundamental property for `SRel`**, an instance of `fund_of`. -/
theorem SRel.fund {Δ A Γ₂} (i : Nat) :
    ∀ {Γ₁ t B}, ((Γ₁ ++ A :: Γ₂) ⊢[Δ] t ⦂ B) →
      Ctx.Closed (Γ₁ ++ A :: Γ₂) → LogEqR Δ (SRel Γ₁ A Γ₂) i t t B :=
  fund_of (ctx := (· ++ A :: Γ₂)) (ext := List.cons) (fun _ _ => rfl)
    (R := fun Γ₁ => SRel Γ₁ A Γ₂) SRel.laterRel (fun C V => MidRel.cons C V)
    (fun _ h => SRel.var h)
    (reflBelow i)

/-- **β at a stable value**, the variable used anywhere. -/
theorem LogEq.beta_stableVal {Δ Γ i A B b u} : A.Closed → Ctx.Closed Γ → (A :: Γ) ⊢[Δ] b ⦂ B →
    Γ ⊢[Δ] u ⦂ A → u.StableVal → LogEq Δ Γ i (Term.app (Term.lam b) u) (b.inst 0 u) B := by
  intro hA hΓ Tb Tu S
  intro j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨w₁, E₁, R₁, X₁, L⟩ := S.rel Tu hΓ hW hΔ (C.typedL hΓ) C.isMValueL
  have C₁ := C.mono X₁.toLe
  have T₁ : ⊢{E₁} w₁.val ⦂ A := (Eval.preserve ⟨C.subsL hΓ hΔ Tu, hW.nowL⟩ R₁).term
  have T₂ : ⊢{W.ε₂} u.subs γ₂ 0 ⦂ A := C.subsR hΓ hΔ Tu
  obtain ⟨r₁, r₂, W', S₁, S₂, X, Vr⟩ :=
    (SRel.fund i (Γ₁ := []) Tb (hΓ.cons hA) j hj _ X₁.wf (hΔ.mono X₁.toLe) _ _
      ⟨[], [], γ₁, γ₂, w₁.val, _, rfl, rfl, .nil, C₁, w₁, rfl, T₁, T₂,
        L j _ γ₂ .refl X₁.wf (hΔ.mono X₁.toLe) C₁⟩).elim
  rw [C.inst_subsR hΓ hΔ Tb Tu]
  exact TRel.intro (Eval.beta_subs C.closedL R₁ S₁) S₂ (X₁.trans X) Vr

end Equality
