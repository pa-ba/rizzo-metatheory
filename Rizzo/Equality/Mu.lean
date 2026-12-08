import Rizzo.Equality.Compat
import Rizzo.Equality.MuMachine

/-!
μ-types in the logical relation: compatibility of `cons` and `recur`. The `fmap`
lemma (induction on the type) and the `recur` lemma (Park induction) depend on each
other. Environment entries are the closed relations below the current index
(`SemTy.CanonBelow`), so the Park induction sits inside an induction on the index.
-/

open Typ Term

namespace Equality

---------------------------------
-- Entries                     --
---------------------------------

/-- What the `fmap` lemma asks of every entry of its environments: the
values it relates are well typed at its closed type, and the relation
survives allocation and lowering the index. -/
structure SemTy.Good (E : SemTy) : Prop where
  typed : E.Typed
  mono : E.rel.Mono
  down : E.rel.Down

lemma SemTy.canon_good {T : Typ} : T.Closed → (SemTy.canon T).Good :=
  fun hT => ⟨⟨hT, fun _ _ _ _ V => by simpa using VRelE.typed (ρ := []) hT SemEnv.All.nil V⟩,
    VRelE.mono SemEnv.All.nil, VRelE.down SemEnv.All.nil⟩

lemma SemEnv.All.typed {ρ : SemEnv} : SemEnv.All SemTy.Good ρ → SemEnv.All SemTy.Typed ρ :=
  fun h => fun E hE => (h E hE).typed

lemma SemEnv.All.mono {ρ : SemEnv} : SemEnv.All SemTy.Good ρ → SemEnv.All (fun E => E.rel.Mono) ρ :=
  fun h =>
    fun E hE => (h E hE).mono

lemma SemEnv.All.down {ρ : SemEnv} : SemEnv.All SemTy.Good ρ → SemEnv.All (fun E => E.rel.Down) ρ :=
  fun h =>
    fun E hE => (h E hE).down

lemma SemEnv.All.closed {ρ : SemEnv} : SemEnv.All SemTy.Good ρ → ∀ T ∈ ρ.types, T.Closed :=
  fun h => SemEnv.All.types_closed (fun E hE => (h E hE).typed.1)

/-- The μ-type over an environment of good entries is closed. -/
lemma _root_.Typ.Wf.muBody_closed {A : Typ} {ρ : SemEnv} : (μ A).Wf ρ.length →
    SemEnv.All SemTy.Good ρ → (μ (A.muBody ρ.types)).Closed :=
  fun hA hρ =>
    (Typ.substAll_Wf_closed (by simpa using hA) hρ.closed : ((μ A).substAll ρ.types).Closed)

/-- The entry interpreting a type over a good environment is good. -/
lemma SemTy.cap_good {A : Typ} {ρ : SemEnv} : A.Wf ρ.length → SemEnv.All SemTy.Good ρ →
    (SemTy.cap A ρ).Good :=
  fun hA hρ => ⟨⟨Typ.substAll_Wf_closed (by simpa using hA) hρ.closed,
    fun i W v₁ v₂ hv => VRelE.typed hA hρ.typed hv⟩,
    VRelE.mono hρ.mono, VRelE.down hρ.down⟩

/-- The entry pairing two entries: what `λ x. (x, recur A B s x)` sends
the variable of a μ-type's body to. -/
def SemTy.pairE (E₁ E₂ : SemTy) : SemTy :=
  ⟨E₁.type ⨂ E₂.type, fun i W v₁ v₂ => ∃ a₁ a₂ b₁ b₂,
    v₁ = .pair a₁ b₁ ∧ v₂ = .pair a₂ b₂ ∧ E₁.rel i W a₁ a₂ ∧ E₂.rel i W b₁ b₂⟩

@[simp] lemma SemTy.pairE_type {E₁ E₂ : SemTy} : (SemTy.pairE E₁ E₂).type = E₁.type ⨂ E₂.type := rfl

/-- Over the empty environment, the pairing of the entry at a μ-type
with the closed relation at `B` is the closed relation at the product. -/
lemma SemTy.pairE_cap_nil {A B} :
    SemTy.pairE (SemTy.cap (μ A) []) (SemTy.canon B) = SemTy.canon (μ A ⨂ B) := by
  rw [SemTy.cap_nil]; simp only [SemTy.pairE, SemTy.canon, VRelE.prod_eq]

/-- …and the context of a step is the body with the product for its
variable. -/
lemma Typ.muBody_nil_sub {A B : Typ} :
    (A.muBody (SemEnv.types ([] : SemEnv))).sub ((μ A).substAll (SemEnv.types []) ⨂ B) =
      A.sub (μ A ⨂ B) := by
  rw [SemEnv.types_nil, Typ.muBody_nil, Typ.substAll_nil]

lemma SemTy.pairE_good {E₁ E₂ : SemTy} (h₁ : E₁.Good) (h₂ : E₂.Good) : (SemTy.pairE E₁ E₂).Good where
  typed := ⟨Typ.Wf.prod h₁.typed.1 h₂.typed.1, fun i W v₁ v₂ ⟨a₁, a₂, b₁, b₂, e₁, e₂, ha, hb⟩ => by
    subst e₁; subst e₂
    exact ⟨.pair (h₁.typed.2 ha).1 (h₂.typed.2 hb).1, .pair (h₁.typed.2 ha).2 (h₂.typed.2 hb).2⟩⟩
  mono := fun i W W' v₁ v₂ h ⟨a₁, a₂, b₁, b₂, e₁, e₂, ha, hb⟩ =>
    ⟨a₁, a₂, b₁, b₂, e₁, e₂, h₁.mono h ha, h₂.mono h hb⟩
  down := fun i j W v₁ v₂ hj ⟨a₁, a₂, b₁, b₂, e₁, e₂, ha, hb⟩ =>
    ⟨a₁, a₂, b₁, b₂, e₁, e₂, h₁.down hj ha, h₂.down hj hb⟩

-------------------------------------------------
-- Entries that are canonical below an index   --
-------------------------------------------------

/-- An entry whose relation is the closed relation at its type at every
index below `i`; at `i` it may differ, as Park-induction entries do. -/
def SemTy.CanonBelow (i : Nat) (E : SemTy) : Prop := ∀ j, j < i → E.rel j = VRelE E.type [] j

lemma SemTy.CanonBelow.down {i j} {E : SemTy} : E.CanonBelow i → j ≤ i → E.CanonBelow j :=
  fun h hj =>
    fun k hk => h k (by omega)

lemma SemTy.canon_canonBelow {T i} : (SemTy.canon T).CanonBelow i := fun _ _ => rfl

lemma SemEnv.All.canonDown {i j} {ρ : SemEnv} : SemEnv.All (SemTy.CanonBelow i) ρ → j ≤ i →
    SemEnv.All (SemTy.CanonBelow j) ρ := fun h hj => fun E hE => (h E hE).down hj

/-- **Below the index, the relation over the environment is the closed
one**, for an environment canonical below `i`: the relation at an index
depends on the environment only up to that index. -/
lemma VRelE.eq_closed_below {A : Typ} {ρ : SemEnv} {i} : A.Wf ρ.length → (∀ T ∈ ρ.types, T.Closed) →
    SemEnv.All (SemTy.CanonBelow i) ρ →
    ∀ j, j < i → VRelE A ρ j = VRelE (A.substAll ρ.types) [] j := by
  intro hA hc hρ
  intro j hj
  have h : SemEnv.EqUpTo ρ.length j ρ (SemEnv.canon ρ.types) := by
    intro k hk
    have e : (SemEnv.canon ρ.types)[k]? = some (SemTy.canon (ρ[k]'hk).type) := by
      simp [SemEnv.canon, SemEnv.types, List.getElem?_eq_getElem hk]
    rw [List.getElem?_eq_getElem hk, e]
    exact .some ⟨rfl, fun j' hj' => hρ _ (List.getElem_mem hk) j' (by omega)⟩
  have e₁ : VRelE A ρ j = VRelE A (SemEnv.canon ρ.types) j := VRelE.level_congr j hA h
  rw [e₁, VRelE.canonEnv_eq ρ.types hc (by simpa using hA)]

lemma SemTy.cap_canonBelow {A : Typ} {ρ : SemEnv} {i} : A.Wf ρ.length → (∀ T ∈ ρ.types, T.Closed) →
    SemEnv.All (SemTy.CanonBelow i) ρ → (SemTy.cap A ρ).CanonBelow i :=
  fun hA hc hρ => fun j hj => VRelE.eq_closed_below hA hc hρ j hj

lemma SemTy.pairE_canonBelow {E₁ E₂ : SemTy} {i} : E₁.CanonBelow i → E₂.CanonBelow i →
    (SemTy.pairE E₁ E₂).CanonBelow i := by
  intro h₁ h₂
  intro j hj
  funext W v₁ v₂
  simp only [SemTy.pairE, VRelE.prod_eq, h₁ j hj, h₂ j hj]

---------------------------
-- Mapping over signals  --
---------------------------

/-- **Mapping over signals.** Functions related by a clause over `RS`, `RT`
(the closed relations below `i`), mapped by `smap`, give related signals;
likewise the delayed recursive call. The new signals form a new island and
after a tick both relations are the closed ones, hence the induction on the
index. -/
lemma Rel.smap {S T : Typ} {RS RT : Rel} : RT.Mono → S.Closed → T.Closed →
    ∀ i, (∀ j, j < i → RS j = VRelE S [] j) → (∀ j, j < i → RT j = VRelE T [] j) →
    ∀ W (F₁ F₂ : MVal), Rel.arr Frame.std (S ⟶ T) RS RT i W F₁ F₂ →
      VRel i (Ⓐ (S.sig ⟶ T.sig)) W (MVal.delay (Term.smapFix T F₁.val))
        (MVal.delay (Term.smapFix T F₂.val)) ∧
      Rel.arr Frame.std (S.sig ⟶ T.sig) (Rel.sig S RS) (Rel.sig T RT) i W
        ⟨Term.smapLam T F₁.val, IsMValue.lam⟩ ⟨Term.smapLam T F₂.val, IsMValue.lam⟩ := by
  intro hRT hSc hTc
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hRS hRT' W F₁ F₂ VF
  obtain ⟨b₁, b₂, eF₁, eF₂, TF₁, TF₂, happ, htk⟩ := Rel.arr_def.mp VF
  have TF₁' : ⊢[W.Δ₁, W.ε₁.now.type] F₁.val ⦂ S ⟶ T := by rw [eF₁]; exact TF₁
  have TF₂' : ⊢[W.Δ₂, W.ε₂.now.type] F₂.val ⦂ S ⟶ T := by rw [eF₂]; exact TF₂
  have hF₁ : F₁.val.Closed := TF₁'.closedAt
  have hF₂ : F₂.val.Closed := TF₂'.closedAt
  -- below `i`, the clause over `RS` and `RT` is the relation at the closed types
  have hcl : ∀ k, k < i → ∀ W', Rel.arr Frame.std (S ⟶ T) RS RT k W' F₁ F₂ →
      VRel k (Ⓐ (S.sig ⟶ T.sig)) W' (MVal.delay (Term.smapFix T F₁.val))
        (MVal.delay (Term.smapFix T F₂.val)) ∧
      VRel k (S.sig ⟶ T.sig) W' ⟨Term.smapLam T F₁.val, IsMValue.lam⟩
        ⟨Term.smapLam T F₂.val, IsMValue.lam⟩ := by
    intro k hk W' VF'
    obtain ⟨h₁, h₂⟩ := ih k hk (fun j hj => hRS j (by omega)) (fun j hj => hRT' j (by omega))
      W' F₁ F₂ VF'
    refine ⟨h₁, ?_⟩
    have e : Rel.arr Frame.std (S.sig ⟶ T.sig) (Rel.sig S RS) (Rel.sig T RT) k =
        VRelE (S.sig ⟶ T.sig) [] k := by
      rw [VRelE.nil_arr]
      exact Rel.arr_congr Frame.EqUpTo.refl
        (fun j hj => by rw [VRelE.nil_sig]; exact Rel.sig_congr (hRS j (by omega)))
        (fun j hj => by rw [VRelE.nil_sig]; exact Rel.sig_congr (hRT' j (by omega)))
    rw [e] at h₂
    exact h₂
  have hA : VRel i (Ⓐ (S.sig ⟶ T.sig)) W (MVal.delay (Term.smapFix T F₁.val))
      (MVal.delay (Term.smapFix T F₂.val)) := by
    refine VRel.delayA_def.mpr ⟨_, _, rfl, rfl, HasType.smapFix hSc hTc TF₁',
      HasType.smapFix hSc hTc TF₂', fun k hk τ W' Tk => ?_⟩
    obtain ⟨h₁, h₂⟩ := hcl k hk W' (htk k hk τ W' Tk)
    exact ⟨TRel.intro (Eval.smapFix hF₁) (Eval.smapFix hF₂) (World.ExtW.refl Tk.wf) h₂, h₁⟩
  refine ⟨hA, Rel.arr_def.mpr ⟨_, _, rfl, rfl, HasType.smapLam hSc hTc TF₁',
    HasType.smapLam hSc hTc TF₂', fun j hj W' hle hW' u₁ u₂ hu => ?_, fun j hj τ W' Tk =>
      (ih j hj (fun k hk => hRS k (by omega)) (fun k hk => hRT' k (by omega)) W' F₁ F₂
        (htk j hj τ W' Tk)).2⟩⟩
  -- the step: `F (head l) :: (delay (smapFix F) ⊛ tail l)`
  obtain ⟨l₁, l₂, s₁, s₂, rfl, rfl, hl₁, hl₂, ht₁, ht₂, hhd, hlk⟩ := Rel.sig_def.mp hu
  obtain ⟨r₁, r₂, W₁, R₁, R₂, X₁, Vr⟩ := Rel.term_def.mp (happ j hj W' hle hW' s₁.head s₂.head hhd)
  have hle₁ : W'.le W₁ := X₁.toLe
  have htail : VRel j (Ⓔ S.sig) W₁ (MVal.tail l₁) (MVal.tail l₂) :=
    VRel.tail_of_linked (AList.le.lookup hle₁.now₁ hl₁) (AList.le.lookup hle₁.now₂ hl₂) ht₁ ht₂
      (hlk.mono hle₁)
  have hA₁ : VRel j (Ⓐ (S.sig ⟶ T.sig)) W₁ (MVal.delay (Term.smapFix T F₁.val))
      (MVal.delay (Term.smapFix T F₂.val)) := VRel.mono (hle.trans hle₁) (VRel.down hj hA)
  have hst : OnceRel j T.sig W₁ ((MVal.delay (Term.smapFix T F₁.val)).appE (MVal.tail l₁))
      ((MVal.delay (Term.smapFix T F₂.val)).appE (MVal.tail l₂)) := (VRel.appE hA₁ htail).once
  have TF₁'' := hasTypeL_mono hle TF₁'
  have TF₂'' := hasTypeR_mono hle TF₂'
  have TE₁ : ⊢{W'.ε₁} Term.sig T (F₁.val.app (Term.loc l₁).head)
      ((Term.delay (Term.smapFix T F₁.val)).appE (Term.loc l₁).tail) ⦂ T.sig :=
    .sig (.app TF₁'' (.head (.loc (by simp [Heap.type_lookup, hl₁, ht₁]))))
      (.appE (.delay (HasType.smapFix hSc hTc TF₁''))
        (.tail (.loc (by simp [Heap.type_lookup, hl₁, ht₁]))))
  have TE₂ : ⊢{W'.ε₂} Term.sig T (F₂.val.app (Term.loc l₂).head)
      ((Term.delay (Term.smapFix T F₂.val)).appE (Term.loc l₂).tail) ⦂ T.sig :=
    .sig (.app TF₂'' (.head (.loc (by simp [Heap.type_lookup, hl₂, ht₂]))))
      (.appE (.delay (HasType.smapFix hSc hTc TF₂''))
        (.tail (.loc (by simp [Heap.type_lookup, hl₂, ht₂]))))
  have E₁ : (Term.sig T (F₁.val.app (Term.loc l₁).head)
      ((Term.delay (Term.smapFix T F₁.val)).appE (Term.loc l₁).tail), W'.ε₁) ⇓
      (MVal.loc W₁.σ₁.alloc, (W₁.alloc T r₁ r₂
        ((MVal.delay (Term.smapFix T F₁.val)).appE (MVal.tail l₁))
        ((MVal.delay (Term.smapFix T F₂.val)).appE (MVal.tail l₂))).ε₁) := by
    refine Eval.sig (ε' := W₁.ε₁) ?_ ?_
    · rw [eF₁]; exact .app (.value IsMValue.lam) (.head (.value IsMValue.loc) hl₁) R₁
    · exact .appE (.value IsMValue.delay) (.tail (.value IsMValue.loc))
  have E₂ : (Term.sig T (F₂.val.app (Term.loc l₂).head)
      ((Term.delay (Term.smapFix T F₂.val)).appE (Term.loc l₂).tail), W'.ε₂) ⇓
      (MVal.loc W₁.σ₂.alloc, (W₁.alloc T r₁ r₂
        ((MVal.delay (Term.smapFix T F₁.val)).appE (MVal.tail l₁))
        ((MVal.delay (Term.smapFix T F₂.val)).appE (MVal.tail l₂))).ε₂) := by
    refine Eval.sig (ε' := W₁.ε₂) ?_ ?_
    · rw [eF₂]; exact .app (.value IsMValue.lam) (.head (.value IsMValue.loc) hl₂) R₂
    · exact .appE (.value IsMValue.delay) (.tail (.value IsMValue.loc))
  -- the two new signals are the holders of a new island
  obtain ⟨X₃, V⟩ := Rel.sig_alloc (RB := RT) hRT X₁.wf Vr hst
    (IsEnv.eval hW'.env₁ TE₁ E₁) (IsEnv.eval hW'.env₂ TE₂ E₂)
  show Rel.term Frame.std (Rel.sig T RT) j W'
    ((Term.sig T (F₁.val.app (Term.var 0).head)
      ((Term.delay (Term.smapFix T F₁.val)).appE (Term.var 0).tail)).sub (Term.loc l₁))
    ((Term.sig T (F₂.val.app (Term.var 0).head)
      ((Term.delay (Term.smapFix T F₂.val)).appE (Term.var 0).tail)).sub (Term.loc l₂))
  rw [Term.smapLam_sub hF₁, Term.smapLam_sub hF₂]
  exact Rel.term.intro E₁ E₂ (X₁.trans X₃) V

-------------------------------
-- The statement of `fmap`   --
-------------------------------

/-- A statement `P` of the functions at the first `d` positions, the
mapped ones, with the entries of the source and the target environment
there. -/
def MappedFns (P : SemTy → SemTy → MVal → MVal → Prop) (d : Nat) (σ σ' : SemEnv)
    (fns₁ fns₂ : List MVal) : Prop :=
  ∀ k, k < d → ∀ E E' (f₁ f₂ : MVal), σ[k]? = some E → σ'[k]? = some E' →
    fns₁[k]? = some f₁ → fns₂[k]? = some f₂ → P E E' f₁ f₂

namespace MappedFns

variable {P Q : SemTy → SemTy → MVal → MVal → Prop} {d : Nat} {σ σ' : SemEnv}
  {fns₁ fns₂ : List MVal}

lemma imp : MappedFns P d σ σ' fns₁ fns₂ → (∀ {E E' f₁ f₂}, P E E' f₁ f₂ → Q E E' f₁ f₂) →
    MappedFns Q d σ σ' fns₁ fns₂ :=
  fun h hPQ => fun k hk E E' f₁ f₂ hE hE' hf₁ hf₂ => hPQ (h k hk E E' f₁ f₂ hE hE' hf₁ hf₂)

/-- One more mapped position, in front. -/
lemma cons {E E' : SemTy} {f₁ f₂ : MVal} : P E E' f₁ f₂ → MappedFns P d σ σ' fns₁ fns₂ →
    MappedFns P (d + 1) (E :: σ) (E' :: σ') (f₁ :: fns₁) (f₂ :: fns₂) := by
  intro h₀ h
  intro k hk E₀ E₀' g₁ g₂ hE hE' hg₁ hg₂
  cases k with
  | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hE hE' hg₁ hg₂
      subst hE hE' hg₁ hg₂; exact h₀
  | succ k => exact h k (by omega) E₀ E₀' g₁ g₂ hE hE' hg₁ hg₂

/-- The one mapped position. -/
lemma single {E E' : SemTy} {f₁ f₂ : MVal} : P E E' f₁ f₂ →
    MappedFns P 1 (E :: σ) (E' :: σ') [f₁] [f₂] :=
  fun h => cons h fun _ hk => absurd hk (Nat.not_lt_zero _)

end MappedFns

/-- The functions `fmap` is applied to, in the world `W`: as many as its
type arguments, well typed at `Ss[k] ⟶ Cs[k]`. -/
structure FmapTyped (Ss Cs : List Typ) (W : World) (fns₁ fns₂ : List MVal) : Prop where
  len₁ : fns₁.length = Cs.length
  len₂ : fns₂.length = Cs.length
  typed₁ : ∀ k (hS : k < Ss.length) (hC : k < Cs.length) (hf : k < fns₁.length),
    ⊢[W.Δ₁, W.ε₁.now.type] (fns₁[k]'hf).val ⦂ Ss[k]'hS ⟶ Cs[k]'hC
  typed₂ : ∀ k (hS : k < Ss.length) (hC : k < Cs.length) (hf : k < fns₂.length),
    ⊢[W.Δ₂, W.ε₂.now.type] (fns₂[k]'hf).val ⦂ Ss[k]'hS ⟶ Cs[k]'hC

namespace FmapTyped

variable {Ss Cs : List Typ} {fns₁ fns₂ : List MVal}

lemma mono {W W'} : FmapTyped Ss Cs W fns₁ fns₂ → W.le W' → FmapTyped Ss Cs W' fns₁ fns₂ :=
  fun h hle => ⟨h.len₁, h.len₂, fun k hS hC hf => hasTypeL_mono hle (h.typed₁ k hS hC hf),
    fun k hS hC hf => hasTypeR_mono hle (h.typed₂ k hS hC hf)⟩

lemma tick {j W W' τ} : FmapTyped Ss Cs W fns₁ fns₂ → Tick j W τ W' →
    FmapTyped Ss Cs W' fns₁ fns₂ :=
  fun h T => ⟨h.len₁, h.len₂, fun k hS hC hf => T.typedL (h.typed₁ k hS hC hf),
    fun k hS hC hf => T.typedR (h.typed₂ k hS hC hf)⟩

lemma closed₁ {W} : FmapTyped Ss Cs W fns₁ fns₂ → Ss.length = Cs.length →
    ∀ f ∈ fns₁, f.val.Closed := by
  intro h hlen
  intro f hf
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hf
  exact (h.typed₁ k (by have := h.len₁; omega) (by have := h.len₁; omega) hk).closedAt

lemma closed₂ {W} : FmapTyped Ss Cs W fns₁ fns₂ → Ss.length = Cs.length →
    ∀ f ∈ fns₂, f.val.Closed := by
  intro h hlen
  intro f hf
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hf
  exact (h.typed₂ k (by have := h.len₂; omega) (by have := h.len₂; omega) hk).closedAt

/-- One more function, in front. -/
lemma cons {W S C} {f₁ f₂ : MVal} : ⊢[W.Δ₁, W.ε₁.now.type] f₁.val ⦂ S ⟶ C →
    ⊢[W.Δ₂, W.ε₂.now.type] f₂.val ⦂ S ⟶ C → FmapTyped Ss Cs W fns₁ fns₂ →
    FmapTyped (S :: Ss) (C :: Cs) W (f₁ :: fns₁) (f₂ :: fns₂) :=
  fun T₁ T₂ h =>
    ⟨by simp [h.len₁], by simp [h.len₂], HasType.fns_cons T₁ h.typed₁, HasType.fns_cons T₂ h.typed₂⟩

/-- One function. -/
lemma single {W S C} {f₁ f₂ : MVal} : ⊢[W.Δ₁, W.ε₁.now.type] f₁.val ⦂ S ⟶ C →
    ⊢[W.Δ₂, W.ε₂.now.type] f₂.val ⦂ S ⟶ C → FmapTyped [S] [C] W [f₁] [f₂] :=
  fun T₁ T₂ => ⟨rfl, rfl, HasType.fns_single T₁, HasType.fns_single T₂⟩

/-- The functions of the `fmap` that the step of the `recur` at a μ-type
runs (`rebStep`): `pr2` in front of the ones `fmap` was given. -/
lemma mu_step {W} {X Y : Typ} : X.Closed → Y.Closed → FmapTyped Ss Cs W fns₁ fns₂ →
    FmapTyped ((X ⨂ Y) :: Ss) (Y :: Cs) W (pr2Fn :: fns₁) (pr2Fn :: fns₂) :=
  fun hX hY h => cons (pr2Fn_typed hX hY) (pr2Fn_typed hX hY) h

end FmapTyped

/-- What the `fmap` lemma asks of the functions `fmap` is applied to, at
index `i` in `W`: well typed, and the first `d` (the mapped positions') send
`σ[j]` into `σ'[j]` as related functions. -/
structure FmapFns (d : Nat) (σ σ' : SemEnv) (Ss Cs : List Typ) (i : Nat) (W : World)
    (fns₁ fns₂ : List MVal) : Prop extends FmapTyped Ss Cs W fns₁ fns₂ where
  mapped : MappedFns (fun E E' f₁ f₂ => Rel.arr Frame.std (E.type ⟶ E'.type) E.rel E'.rel i W f₁ f₂)
    d σ σ' fns₁ fns₂

namespace FmapFns

variable {d : Nat} {σ σ' : SemEnv} {Ss Cs : List Typ} {fns₁ fns₂ : List MVal}

lemma mono {i W W'} : FmapFns d σ σ' Ss Cs i W fns₁ fns₂ → W.le W' →
    FmapFns d σ σ' Ss Cs i W' fns₁ fns₂ :=
  fun h hle => ⟨h.toFmapTyped.mono hle, h.mapped.imp (Rel.arr_mono hle)⟩

lemma down {i j W} : FmapFns d σ σ' Ss Cs i W fns₁ fns₂ → j ≤ i →
    FmapFns d σ σ' Ss Cs j W fns₁ fns₂ :=
  fun h hj => ⟨h.toFmapTyped, h.mapped.imp (Rel.arr_down hj)⟩

/-- The functions are still as asked in every tick world, at every lower
index. -/
lemma tick {i j W W' τ} : FmapFns d σ σ' Ss Cs i W fns₁ fns₂ → j < i → Tick j W τ W' →
    FmapFns d σ σ' Ss Cs j W' fns₁ fns₂ :=
  fun h hj T => ⟨h.toFmapTyped.tick T, h.mapped.imp fun hf => by
    obtain ⟨_, _, _, _, _, _, _, htk⟩ := Rel.arr_def.mp hf
    exact htk j hj τ W' T⟩

end FmapFns

/-- The setting of the `fmap` lemma at index `i`: source and target
environments `σ`, `σ'` of good entries, canonical below `i`; the first `d`
positions *mapped* (the function types `Ss[j] ⟶ Cs[j]` start with their
types), the rest *frozen* (same entries in both). All entries must be
canonical below `i` because `Rel.smap` maps heads at closed types that may
mention frozen positions. -/
structure FmapCtx (i d : Nat) (σ σ' : SemEnv) (Ss Cs : List Typ) : Prop where
  good : SemEnv.All SemTy.Good σ
  good' : SemEnv.All SemTy.Good σ'
  canon : SemEnv.All (SemTy.CanonBelow i) σ
  canon' : SemEnv.All (SemTy.CanonBelow i) σ'
  hd : d ≤ σ.length
  len' : σ'.length = σ.length
  len : Ss.length = Cs.length
  hdC : d ≤ Cs.length
  closedS : ∀ S ∈ Ss, S.Closed
  closedC : ∀ C ∈ Cs, C.Closed
  typeS : ∀ j, j < d → Ss[j]? = (σ[j]?).map SemTy.type
  typeC : ∀ j, j < d → Cs[j]? = (σ'[j]?).map SemTy.type
  frozen : σ.drop d = σ'.drop d

/-- **The `fmap` lemma** for `C`: `fmap` of `C` with its frozen positions
replaced by their closed types (`Typ.freeze`), applied to functions as in
`FmapFns` and values related at `C` over `σ`, gives values related at `C`
over `σ'`. Stated for `fmap`'s body with the values substituted. -/
def FmapOK (C : Typ) : Prop :=
  ∀ ⦃i d : Nat⦄ ⦃σ σ' : SemEnv⦄ ⦃Ss Cs : List Typ⦄ ⦃body : Term⦄,
    FmapCtx i d σ σ' Ss Cs → C.Wf σ.length →
    Term.fmap (C.freeze d (SemEnv.types (σ.drop d))) Ss Cs = Term.nlam Cs.length (Term.lam body) →
    ∀ ⦃W⦄ ⦃fns₁ fns₂ : List MVal⦄ ⦃v₁ v₂ : MVal⦄, W.Wf i →
      FmapFns d σ σ' Ss Cs i W fns₁ fns₂ →
      VRelE C σ i W v₁ v₂ →
      Rel.term Frame.std (VRelE C σ') i W
        (body.subs (v₁.val :: fns₁.reverse.map Subtype.val) 0)
        (body.subs (v₂.val :: fns₂.reverse.map Subtype.val) 0)

/-- The first `d` types of a list that agrees on them with the types of
an environment. -/
private lemma take_types {L : List Typ} {ρ : SemEnv} {d} :
    (∀ j, j < d → L[j]? = (ρ[j]?).map SemTy.type) → L.take d = SemEnv.types (ρ.take d) := by
  intro h
  apply List.ext_getElem?
  intro j
  rw [SemEnv.types_take]
  simp only [List.getElem?_take]
  by_cases hj : j < d
  · rw [ite_eq_left hj, ite_eq_left hj, h j hj, SemEnv.types_getElem?]
  · rw [ite_eq_right hj, ite_eq_right hj]

namespace FmapCtx

variable {i d : Nat} {σ σ' : SemEnv} {Ss Cs : List Typ} (c : FmapCtx i d σ σ' Ss Cs)
include c

/-- A context at an index is one at every lower index. -/
lemma down {j} : j ≤ i → FmapCtx j d σ σ' Ss Cs :=
  fun hj => { c with
    canon := c.canon.canonDown hj
    canon' := c.canon'.canonDown hj }

lemma closed_frozen : ∀ T ∈ (SemEnv.types (σ.drop d)), T.Closed := fun T hT =>
  c.good.closed T (by rw [SemEnv.types_drop] at hT; exact List.mem_of_mem_drop hT)

lemma wf_frozen {C : Typ} : C.Wf σ.length → C.Wf (d + (SemEnv.types (σ.drop d)).length) := by
  intro hC
  rw [SemEnv.types_length, List.length_drop, Nat.add_sub_cancel' c.hd]; exact hC

lemma wf_frozen_succ {C : Typ} : C.Wf (σ.length + 1) →
    C.Wf (d + 1 + (SemEnv.types (σ.drop d)).length) := by
  intro hC
  rw [SemEnv.types_length, List.length_drop, Nat.add_right_comm, Nat.add_sub_cancel' c.hd]; exact hC

lemma hdS : d ≤ Ss.length := by rw [c.len]; exact c.hdC

/-- The frozen functor with a list of types substituted that agrees on
the first `d` positions with the types of an environment `ρ` with `σ`'s
frozen entries: the type over `ρ`. -/
lemma freeze_substAll {C : Typ} (hC : C.Wf σ.length) {L : List Typ} {ρ : SemEnv} : d ≤ L.length →
    (∀ j, j < d → L[j]? = (ρ[j]?).map SemTy.type) → σ.drop d = ρ.drop d →
    (C.freeze d (SemEnv.types (σ.drop d))).substAll L = C.substAll ρ.types := by
  intro hdL hL hρ
  rw [Typ.freeze_substAll (c.wf_frozen hC) c.closed_frozen hdL, take_types hL, hρ,
    ← SemEnv.types_append, List.take_append_drop]

/-- …and so with one more mapped position in front. -/
lemma freeze_succ_substAll {C : Typ} (hC : C.Wf (σ.length + 1)) {L : List Typ} {ρ : SemEnv}
    (hdL : d ≤ L.length) (hL : ∀ j, j < d → L[j]? = (ρ[j]?).map SemTy.type)
    (hρ : σ.drop d = ρ.drop d) (X : Typ) :
    (C.freeze (d + 1) (SemEnv.types (σ.drop d))).substAll (X :: L) =
      C.substAll (X :: ρ.types) := by
  rw [Typ.freeze_substAll (c.wf_frozen_succ hC) c.closed_frozen
      (by simp only [List.length_cons]; omega),
    List.take_succ_cons, List.cons_append, take_types hL, hρ, ← SemEnv.types_append,
    List.take_append_drop]

/-- The frozen functor, with the sources substituted, is the type of
the values over the source environment… -/
lemma typeS' {C : Typ} : C.Wf σ.length →
    (C.freeze d (SemEnv.types (σ.drop d))).substAll Ss = C.substAll σ.types :=
  fun hC => c.freeze_substAll hC c.hdS c.typeS rfl

/-- …and with the targets, the type of those over the target one. -/
lemma typeC' {C : Typ} : C.Wf σ.length →
    (C.freeze d (SemEnv.types (σ.drop d))).substAll Cs = C.substAll σ'.types :=
  fun hC => c.freeze_substAll hC c.hdC c.typeC c.frozen

lemma wf_freeze {C : Typ} : C.Wf σ.length → (C.freeze d (SemEnv.types (σ.drop d))).Wf Cs.length :=
  fun hC => (Typ.freeze_wf (c.wf_frozen hC) c.closed_frozen).mono c.hdC

/-- The frozen functor of the body of a μ-type over `σ`: its own
variable is one more mapped position. -/
lemma wf_freeze_succ {C : Typ} : C.Wf (σ.length + 1) →
    (C.freeze (d + 1) (SemEnv.types (σ.drop d))).Wf (Cs.length + 1) :=
  fun hC => (Typ.freeze_wf (c.wf_frozen_succ hC) c.closed_frozen).mono (by have := c.hdC; omega)

lemma freeze_succ_S {C : Typ} (hC : C.Wf (σ.length + 1)) (X : Typ) :
    (C.freeze (d + 1) (SemEnv.types (σ.drop d))).substAll (X :: Ss) = C.substAll (X :: σ.types) :=
  c.freeze_succ_substAll hC c.hdS c.typeS rfl X

lemma freeze_succ_C {C : Typ} (hC : C.Wf (σ.length + 1)) (X : Typ) :
    (C.freeze (d + 1) (SemEnv.types (σ.drop d))).substAll (X :: Cs) = C.substAll (X :: σ'.types) :=
  c.freeze_succ_substAll hC c.hdC c.typeC c.frozen X

/-- The functor of the `recur` that `fmap` runs at a μ-type over `σ`:
the body over the source environment. -/
lemma freeze_succ_muBody {C : Typ} : C.Wf (σ.length + 1) →
    (C.freeze (d + 1) (SemEnv.types (σ.drop d))).substAll (α₀ :: Ss) = C.muBody σ.types := by
  intro hC
  rw [c.freeze_succ_S hC, Typ.muBody, Typ.map_shift_of_closed c.good.closed]

/-- At a frozen position the frozen functor of a variable is the
entry's closed type. -/
lemma freeze_var_closed {n} (hge : d ≤ n) {E : SemTy} : σ[n]? = some E →
    ((Typ.var n).freeze d (SemEnv.types (σ.drop d))).Closed := by
  intro hE
  have hT : (Typ.var n).freeze d (SemEnv.types (σ.drop d)) = E.type := by
    rw [Typ.freeze_var_ge hge, List.getD_eq_getElem?_getD, SemEnv.types_drop, List.getElem?_drop,
      Nat.add_sub_cancel' hge, SemEnv.types_getElem?, hE]
    rfl
  exact hT ▸ c.good.closed E.type
    (by rw [SemEnv.types]; exact List.mem_map_of_mem (List.mem_of_getElem? hE))

/-- At an open μ-type, a class of functors closed under substituting closed
types and variables that holds of the frozen functor holds of the body with
its own variable mapped, and of the functor of the `recur` that `fmap` runs. -/
lemma mu_class {P : Typ → Prop} (hPμ : ∀ {X : Typ}, P (μ X) → (μ X).Closed ∨ P X)
    (hPsub : ∀ {X : Typ}, P X → ∀ {L : List Typ}, (∀ T ∈ L, T.Closed ∨ ∃ n, T = .var n) →
      P (X.substAll L)) {A' : Typ} : (μ A').Wf σ.length →
    ¬ ((μ A').freeze d (SemEnv.types (σ.drop d))).Closed →
    P ((μ A').freeze d (SemEnv.types (σ.drop d))) →
    P (A'.freeze (d + 1) (SemEnv.types (σ.drop d))) ∧ P (A'.muBody σ.types) := by
  intro hC hopen hF
  rw [Typ.freeze_mu c.closed_frozen] at hF hopen
  have hF' := (hPμ hF).resolve_left hopen
  refine ⟨hF', ?_⟩
  rw [← c.freeze_succ_muBody hC.mu_body]
  exact hPsub hF' fun T hT => by
    rcases List.mem_cons.mp hT with rfl | hT
    · exact .inr ⟨0, rfl⟩
    · exact .inl (c.closedS T hT)

/-- The annotation the machine's `recur` at a μ-type over `σ` puts on
its results: the body over the target environment. -/
lemma freeze_succ_mu {C : Typ} : C.Wf (σ.length + 1) →
    (C.freeze (d + 1) (SemEnv.types (σ.drop d))).substAll (α₀ :: Cs) = C.muBody σ'.types := by
  intro hC
  rw [c.freeze_succ_C hC, Typ.muBody, Typ.map_shift_of_closed c.good'.closed]

lemma typedV {C : Typ} (hC : C.Wf σ.length) {j W} {v₁ v₂ : MVal} : VRelE C σ j W v₁ v₂ →
    (⊢[W.Δ₁, W.ε₁.now.type] v₁.val ⦂ (C.freeze d (SemEnv.types (σ.drop d))).substAll Ss) ∧
    (⊢[W.Δ₂, W.ε₂.now.type] v₂.val ⦂ (C.freeze d (SemEnv.types (σ.drop d))).substAll Ss) := by
  intro V
  rw [c.typeS' hC]
  exact VRelE.typed hC c.good.typed V

/-- The body of the frozen `fmap` with related values substituted is
well typed on both sides. -/
lemma body_typed {C : Typ} (hC : C.Wf σ.length) {body : Term}
    (hbody : Term.fmap (C.freeze d (SemEnv.types (σ.drop d))) Ss Cs = Term.nlam Cs.length (Term.lam body))
    {j W} {fns₁ fns₂ : List MVal} {v₁ v₂ : MVal} : FmapFns d σ σ' Ss Cs j W fns₁ fns₂ →
    VRelE C σ j W v₁ v₂ →
    (⊢[W.Δ₁, W.ε₁.now.type] body.subs (v₁.val :: fns₁.reverse.map Subtype.val) 0 ⦂
      (C.freeze d (SemEnv.types (σ.drop d))).substAll Cs) ∧
    (⊢[W.Δ₂, W.ε₂.now.type] body.subs (v₂.val :: fns₂.reverse.map Subtype.val) 0 ⦂
      (C.freeze d (SemEnv.types (σ.drop d))).substAll Cs) := by
  intro F V
  obtain ⟨T₁, T₂⟩ := c.typedV hC V
  exact ⟨HasType.fmap_body (c.wf_freeze hC) c.len c.closedS c.closedC hbody F.len₁
      F.typed₁ T₁,
    HasType.fmap_body (c.wf_freeze hC) c.len c.closedS c.closedC hbody F.len₂
      F.typed₂ T₂⟩

end FmapCtx

/-- `pr2` sends the pairing of two entries to the second. -/
lemma pr2Fn_rel {E₁ E₂ : SemTy} : E₁.type.Closed → E₂.type.Closed →
    ∀ j W, Rel.arr Frame.std ((E₁.type ⨂ E₂.type) ⟶ E₂.type) (SemTy.pairE E₁ E₂).rel E₂.rel j W
      pr2Fn pr2Fn := by
  intro h₁ h₂
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro W
  refine Rel.arr_def.mpr ⟨_, _, rfl, rfl, pr2Fn_typed h₁ h₂, pr2Fn_typed h₁ h₂,
    fun k hk W' hle hW' x₁ x₂ hx => ?_, fun k hk τ W' Tk => ih k hk W'⟩
  obtain ⟨a₁, a₂, b₁, b₂, rfl, rfl, -, Vb⟩ := hx
  exact Rel.term.intro (.pr2 (.value (MVal.pair a₁ b₁).2))
    (.pr2 (.value (MVal.pair a₂ b₂).2)) (World.ExtW.refl hW') Vb

-------------------------------
-- The Park-meet entry       --
-------------------------------

/-- The largest relation inside `G` that survives allocation and
lowering the index: it relates two values at `i` in `W` when `G` relates
them at every index up to `i` in every world above `W`. -/
def Rel.interior (G : Rel) : Rel := fun i W v₁ v₂ =>
  ∀ ⦃j W'⦄, j ≤ i → W.le W' → G j W' v₁ v₂

lemma Rel.interior_le {G : Rel} : Rel.Le (Rel.interior G) G :=
  fun _ W _ _ h => h le_rfl (World.le.refl W)

lemma Rel.interior_mono {G : Rel} : (Rel.interior G).Mono :=
  fun _ _ _ _ _ hle h _ _ hj hle' => h hj (hle.trans hle')

lemma Rel.interior_down {G : Rel} : (Rel.interior G).Down :=
  fun _ _ _ _ _ hji h _ _ hk hle => h (hk.trans hji) hle

/-- **The Park-meet entry** of a μ-type for the statement `G`: the least
fixed point cut down to the interior of `G`. It interprets the μ's variable
in the Park induction of the `recur` lemma. -/
def SemTy.park (A : Typ) (ρ : SemEnv) (G : Rel) : SemTy :=
  ⟨(μ A).substAll ρ.types, Rel.inf (Rel.lfp (muΦ A ρ)) (Rel.interior G)⟩

/-- What the Park-meet entry relates, the relation at the μ-type does. -/
lemma SemTy.park_mu {A} {ρ : SemEnv} {G : Rel} (hA : (μ A).Wf ρ.length) {j W} {v₁ v₂ : MVal} :
    (SemTy.park A ρ G).rel j W v₁ v₂ → VRelE (μ A) ρ j W v₁ v₂ := by
  intro hv
  rw [VRelE.mu_eq hA]; exact hv.1

lemma SemTy.park_good {A} {ρ : SemEnv} {G : Rel} : (μ A).Wf ρ.length → SemEnv.All SemTy.Good ρ →
    (SemTy.park A ρ G).Good := by
  intro hA hρ
  have hL : VRelE (μ A) ρ = Rel.lfp (muΦ A ρ) := VRelE.mu_eq hA
  have hLm : (Rel.lfp (muΦ A ρ)).Mono := hL ▸ VRelE.mono hρ.mono
  have hLd : (Rel.lfp (muΦ A ρ)).Down := hL ▸ VRelE.down hρ.down
  exact ⟨⟨Typ.substAll_Wf_closed (by simpa using hA) hρ.closed,
      fun _ _ _ _ hv => VRelE.typed hA hρ.typed (SemTy.park_mu hA hv)⟩,
    fun _ _ _ _ _ h hv => ⟨hLm h hv.1, Rel.interior_mono h hv.2⟩,
    fun _ _ _ _ _ hj hv => ⟨hLd hj hv.1, Rel.interior_down hj hv.2⟩⟩

/-- What the body relates with the Park-meet entry paired with `eB` for
its variable, it relates with the relation at the μ-type paired with
`eB`. -/
lemma VRelE.park_pairE {A} {ρ : SemEnv} {G : Rel} (hA : (μ A).Wf ρ.length) {eB : SemTy} {j W}
    {w₁ w₂ : MVal} : VRelE A (SemTy.pairE (SemTy.park A ρ G) eB :: ρ) j W w₁ w₂ →
    VRelE A (SemTy.pairE (SemTy.cap (μ A) ρ) eB :: ρ) j W w₁ w₂ :=
  fun V => VRelE.env_mono (ρ := SemTy.pairE (SemTy.park A ρ G) eB :: ρ)
    (ρ' := SemTy.pairE (SemTy.cap (μ A) ρ) eB :: ρ) hA.mu_body (List.Forall₂.cons ⟨rfl, fun _ _ _ _ ⟨a₁, a₂, b₁, b₂, e₁, e₂, ha, hb⟩ =>
    ⟨a₁, a₂, b₁, b₂, e₁, e₂, SemTy.park_mu hA ha, hb⟩⟩ (SemEnv.Le.refl ρ)) V

/-- What the Park-meet entry relates satisfies the statement. -/
lemma SemTy.park_sub {A} {ρ : SemEnv} {G : Rel} {j W} {v₁ v₂ : MVal} :
    (SemTy.park A ρ G).rel j W v₁ v₂ → G j W v₁ v₂ :=
  fun hv => Rel.interior_le hv.2

/-- **The Park-meet entry is canonical below an index** below which the
fixed point is inside the interior of the statement. -/
lemma SemTy.park_canonBelow {A} {ρ : SemEnv} {G : Rel} {i} : (μ A).Wf ρ.length →
    SemEnv.All SemTy.Good ρ → SemEnv.All (SemTy.CanonBelow i) ρ →
    (∀ k, k < i → ∀ W (v₁ v₂ : MVal), Rel.lfp (muΦ A ρ) k W v₁ v₂ →
      Rel.interior G k W v₁ v₂) → (SemTy.park A ρ G).CanonBelow i := by
  intro hA hρ hcan hbelow
  intro k hk
  have hL : VRelE (μ A) ρ = Rel.lfp (muΦ A ρ) := VRelE.mu_eq hA
  have e₁ : (SemTy.park A ρ G).rel k = VRelE (μ A) ρ k := by
    rw [hL]
    funext W v₁ v₂
    exact propext ⟨fun h => h.1, fun h => ⟨h, hbelow k hk W v₁ v₂ h⟩⟩
  rw [e₁]
  exact VRelE.eq_closed_below hA hρ.closed hcan k hk

-------------------------------
-- The Park induction        --
-------------------------------

/-- **The fixed point is inside the interior** of a statement `G` that holds
of every `cons` over the Park-meet entry. A Park induction inside an
induction on the index: the `fmap` lemma needs the entry canonical below the
index, which is this statement at lower indices, so the `cons` assumption may
use it. -/
theorem lfp_le_interior {A : Typ} {ρ : SemEnv} {G : Rel} : (μ A).Wf ρ.length →
    SemEnv.All SemTy.Good ρ →
    ∀ i, SemEnv.All (SemTy.CanonBelow i) ρ →
      (∀ ⦃j W⦄ ⦃u₁ u₂ : MVal⦄, j ≤ i → (SemTy.park A ρ G).CanonBelow j →
        VRelE A (SemTy.park A ρ G :: ρ) j W u₁ u₂ →
        G j W (MVal.cons (A.muBody ρ.types) u₁) (MVal.cons (A.muBody ρ.types) u₂)) →
      ∀ ⦃W⦄ ⦃v₁ v₂ : MVal⦄, Rel.lfp (muΦ A ρ) i W v₁ v₂ → Rel.interior G i W v₁ v₂ := by
  intro hA hρ
  have hAρ : A.Wf (ρ.length + 1) := hA.mu_body
  have hePg : (SemTy.park A ρ G).Good := SemTy.park_good hA hρ
  have hgood : SemEnv.All SemTy.Good (SemTy.park A ρ G :: ρ) := SemEnv.All.cons hePg hρ
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hcan hG
  -- below `i` the entry is the closed relation, by the induction on the index
  have hePc : (SemTy.park A ρ G).CanonBelow i :=
    SemTy.park_canonBelow hA hρ hcan (fun k hk W v₁ v₂ hv =>
      ih k hk (hcan.canonDown hk.le) (fun j W u₁ u₂ hj => hG (hj.trans hk.le)) hv)
  -- Park induction, up to `i`
  have key : Rel.Le (Rel.lfp (muΦ A ρ)) (fun k W v₁ v₂ => k ≤ i → Rel.interior G k W v₁ v₂) := by
    refine Rel.lfp_induct (muΦ_mono hAρ) ?_
    intro k W₀ v₁ v₂ hv hk
    obtain ⟨a₁, a₂, rfl, rfl, Ha⟩ := hv
    -- up to `k` the entry of the induction is the Park-meet entry
    have e : VRelE A (⟨(μ A).substAll ρ.types, Rel.inf (Rel.lfp (muΦ A ρ)) (fun k W v₁ v₂ => k ≤ i →
          Rel.interior G k W v₁ v₂)⟩ :: ρ) k = VRelE A (SemTy.park A ρ G :: ρ) k :=
      VRelE.cons_congr hAρ (fun j hj => by
        funext W v₁ v₂
        exact propext ⟨fun h => ⟨h.1, h.2 (hj.trans hk)⟩, fun h => ⟨h.1, fun _ => h.2⟩⟩)
    rw [e] at Ha
    intro j W' hj hle
    exact hG (hj.trans hk) (hePc.down (hj.trans hk))
      (VRelE.down hgood.down hj (VRelE.mono hgood.mono hle Ha))
  exact fun W v₁ v₂ hv => key hv le_rfl

-------------------------------
-- The `recur` lemma         --
-------------------------------

/-- A predicate on worlds at an index that survives future worlds, lowering
the index and ticks. -/
structure WorldPred.Later (Q : Nat → World → Prop) : Prop where
  mono : ∀ {j W W'}, W.le W' → Q j W → Q j W'
  down : ∀ {j k W}, k ≤ j → Q j W → Q k W
  tick : ∀ {j W W' τ}, Q (j + 1) W → Tick j W τ W' → Q j W'

/-- What `LogEqR.recur` asks of the steps of a `recur` over `μ A` into `B`,
wherever `Q` holds: well typed, and related at arguments related at the body
with the μ-type paired with `B` for the variable. -/
structure RecurSteps (Q : Nat → World → Prop) (A B : Typ) (s₁ s₂ : Term) : Prop
    extends WorldPred.Later Q where
  typed : ∀ {j W}, Q j W →
    ([A.sub (μ A ⨂ B)] ⊢[W.Δ₁, W.ε₁.now.type] s₁ ⦂ B) ∧
    ([A.sub (μ A ⨂ B)] ⊢[W.Δ₂, W.ε₂.now.type] s₂ ⦂ B)
  steps : ∀ {j W} {w₁ w₂ : MVal}, Q j W → W.Wf j →
    VRelE A [SemTy.canon (μ A ⨂ B)] j W w₁ w₂ → TRel j B W (s₁.sub w₁.val) (s₂.sub w₂.val)

/-- **The skeleton of the `recur` lemmas.** Over good entries canonical
below `i`, a statement `G` holds of values related at `μ A` if it holds of
every `cons` over the Park-meet entry at every index up to `i`; the step is
given the context of its `fmap` (the Park-meet entry mapped into its pairing
with `eB`, the rest frozen). -/
theorem recur_park {A B : Typ} {ρ : SemEnv} {i} (hA : (μ A).Wf ρ.length)
    (hρ : SemEnv.All SemTy.Good ρ) (hρc : SemEnv.All (SemTy.CanonBelow i) ρ) (hB : B.Closed)
    {eB : SemTy} (heB : eB.type = B) (heBg : eB.Good) (heBc : eB.CanonBelow i) (G : Rel) :
    (∀ ⦃j W⦄ ⦃u₁ u₂ : MVal⦄ ⦃body : Term⦄, j ≤ i →
      FmapCtx j 1 (SemTy.park A ρ G :: ρ) (SemTy.pairE (SemTy.park A ρ G) eB :: ρ)
        [μ (A.muBody ρ.types)] [μ (A.muBody ρ.types) ⨂ B] →
      A.freeze 1 (SemEnv.types ((SemTy.park A ρ G :: ρ).drop 1)) = A.muBody ρ.types →
      Term.fmap (A.muBody ρ.types) [μ (A.muBody ρ.types)] [μ (A.muBody ρ.types) ⨂ B] =
        Term.nlam 1 (Term.lam body) →
      VRelE A (SemTy.park A ρ G :: ρ) j W u₁ u₂ →
      G j W (MVal.cons (A.muBody ρ.types) u₁) (MVal.cons (A.muBody ρ.types) u₂)) →
    ∀ {W} {c₁ c₂ : MVal}, VRelE (μ A) ρ i W c₁ c₂ → G i W c₁ c₂ := by
  intro step
  have hAc := hA.muBody_closed hρ
  have hePg : (SemTy.park A ρ G).Good := SemTy.park_good hA hρ
  intro W c₁ c₂ V
  refine Rel.interior_le (lfp_le_interior hA hρ i hρc (fun j W u₁ u₂ hj hePc Hu => ?_)
    (VRelE.mu_def.mp V).2)
  obtain ⟨body, hbody⟩ :=
    Term.fmap_nlam (A.muBody ρ.types) [μ (A.muBody ρ.types)] [μ (A.muBody ρ.types) ⨂ B]
  refine step hj
    { good := .cons hePg hρ
      good' := .cons (SemTy.pairE_good hePg heBg) hρ
      canon := .cons hePc (hρc.canonDown hj)
      canon' := .cons (SemTy.pairE_canonBelow hePc (heBc.down hj)) (hρc.canonDown hj)
      hd := by simp
      len' := by simp
      len := rfl
      hdC := by simp
      closedS := by simpa using hAc
      closedC := by simpa using Typ.Wf.prod hAc hB
      typeS := fun k hk => by obtain rfl := Nat.lt_one_iff.mp hk; rfl
      typeC := fun k hk => by
        obtain rfl := Nat.lt_one_iff.mp hk
        simp only [List.getElem?_cons_zero, Option.map_some, SemTy.pairE_type, heB]; rfl
      frozen := rfl } (Typ.freeze_one hρ.closed) hbody Hu

/-- `λ x. (x, recur F B s x)` is related, from an entry `E` at `μ F` to
its pairing with `eB`, at every index up to `i` where `Q` holds, if the
folds over what `E` relates are related by `eB` there. -/
lemma recurFn_rel {F B : Typ} {s₁ s₂} {E eB : SemTy} {i} (hF : (μ F).Closed) (hB : B.Closed)
    (hE : E.Good) (hEt : E.type = μ F) (heB : eB.type = B) (Q : Nat → World → Prop) :
    WorldPred.Later Q →
    (∀ {j W}, Q j W →
      ([F.sub (μ F ⨂ B)] ⊢[W.Δ₁, W.ε₁.now.type] s₁ ⦂ B) ∧
      ([F.sub (μ F ⨂ B)] ⊢[W.Δ₂, W.ε₂.now.type] s₂ ⦂ B)) →
    (∀ {j W} {x₁ x₂ : MVal}, j ≤ i → Q j W → W.Wf j → E.rel j W x₁ x₂ →
      Rel.term Frame.std eB.rel j W (Term.recur F B s₁ x₁.val) (Term.recur F B s₂ x₂.val)) →
    ∀ k, k ≤ i → ∀ W, Q k W → Rel.arr Frame.std (E.type ⟶ (SemTy.pairE E eB).type) E.rel
      (SemTy.pairE E eB).rel k W (recurFn F B s₁) (recurFn F B s₂) := by
  intro hQL hTs HR
  rw [SemTy.pairE_type, hEt, heB]
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ihk =>
  intro hk W hQ
  obtain ⟨Ts₁, Ts₂⟩ := hTs hQ
  refine Rel.arr_def.mpr ⟨_, _, rfl, rfl, HasType.recurFn hF hB Ts₁, HasType.recurFn hF hB Ts₂,
    fun j hj W' hle hW' x₁ x₂ hx => ?_,
    fun j hj τ W' T => ihk j hj (by omega) W' (hQL.tick (hQL.down (Nat.succ_le_of_lt hj) hQ) T)⟩
  obtain ⟨r₁, r₂, W₂, R₁, R₂, X, Vr⟩ := HR (hj.trans hk) (hQL.mono hle (hQL.down hj hQ)) hW' hx
  exact Rel.term.intro (Eval.recurFn_body Ts₁.closedAt R₁) (Eval.recurFn_body Ts₂.closedAt R₂) X
    ⟨x₁, x₂, r₁, r₂, rfl, rfl, hE.mono X.toLe hx, Vr⟩

/-- **The `recur` lemma.** Over good entries canonical below `i`, a `recur`
over values related at `μ A` gives results related by a good entry `eB`
canonical below `i`, provided its steps do (wherever `Q` holds) for
arguments related at the body with the μ's variable interpreted by the
pairing of the μ-relation with `eB`. -/
theorem recur_ok {A B : Typ} {ρ : SemEnv} {i} (hfm : FmapOK A) (hA : (μ A).Wf ρ.length)
    (hρ : SemEnv.All SemTy.Good ρ) (hρc : SemEnv.All (SemTy.CanonBelow i) ρ) (hB : B.Closed)
    {eB : SemTy} (heB : eB.type = B) (heBg : eB.Good) (heBc : eB.CanonBelow i) {s₁ s₂ : Term}
    (Q : Nat → World → Prop) : WorldPred.Later Q →
    (∀ {j W}, Q j W →
      ([(A.muBody ρ.types).sub ((μ A).substAll ρ.types ⨂ B)] ⊢[W.Δ₁, W.ε₁.now.type] s₁ ⦂ B) ∧
      ([(A.muBody ρ.types).sub ((μ A).substAll ρ.types ⨂ B)] ⊢[W.Δ₂, W.ε₂.now.type] s₂ ⦂ B)) →
    (∀ {j W} {w₁ w₂ : MVal}, j ≤ i → Q j W → W.Wf j →
      VRelE A (SemTy.pairE (SemTy.cap (μ A) ρ) eB :: ρ) j W w₁ w₂ →
      Rel.term Frame.std eB.rel j W (s₁.sub w₁.val) (s₂.sub w₂.val)) →
    ∀ {W} {c₁ c₂ : MVal}, Q i W → W.Wf i → VRelE (μ A) ρ i W c₁ c₂ →
      Rel.term Frame.std eB.rel i W (Term.recur (A.muBody ρ.types) B s₁ c₁.val) (Term.recur (A.muBody ρ.types) B s₂ c₂.val) := by
  intro hQL hTs HS
  let G : Rel := fun j W u₁ u₂ => Q j W → W.Wf j →
    Rel.term Frame.std eB.rel j W (Term.recur (A.muBody ρ.types) B s₁ u₁.val) (Term.recur (A.muBody ρ.types) B s₂ u₂.val)
  -- `recur`'s function is related wherever `Q` holds, by the statement the Park-meet entry carries
  have hAc := hA.muBody_closed hρ
  have Vg := recurFn_rel (i := i) (E := SemTy.park A ρ G) hAc hB (SemTy.park_good hA hρ) rfl heB Q
    hQL hTs fun _ hQ hW hx => SemTy.park_sub hx hQ hW
  intro W c₁ c₂ hQ hW V
  refine recur_park hA hρ hρc hB heB heBg heBc G (fun j W' u₁ u₂ body hj c hfr hbody Hu hQ hW' => ?_)
    V hQ hW
  obtain ⟨w₁, w₂, W₁, R₁, R₂, X₁, Vw⟩ :=
    hfm c hA.mu_body (by rw [hfr]; exact hbody) hW' ⟨.single (HasType.recurFn hAc hB (hTs hQ).1)
      (HasType.recurFn hAc hB (hTs hQ).2), .single (Vg j hj W' hQ)⟩ Hu
  obtain ⟨r₁, r₂, W₂, R₁', R₂', X₂, Vr⟩ := HS hj (hQL.mono X₁.toLe hQ) X₁.wf (Vw.park_pairE hA)
  exact Rel.term.intro (Eval.recur_cons (hTs hQ).1.closedAt hbody R₁ R₁')
    (Eval.recur_cons (hTs hQ).2.closedAt hbody R₂ R₂') (X₁.trans X₂) Vr

-------------------------------
-- The cases of `fmap`       --
-------------------------------

/-- At a functor closed once its frozen positions are filled in, the
relations over the source and target environments agree. -/
lemma FmapCtx.rel_closed {C : Typ} {i d} {σ σ' : SemEnv} {Ss Cs : List Typ}
    (c : FmapCtx i d σ σ' Ss Cs) (hC : C.Wf σ.length)
    (hcl : (C.freeze d (SemEnv.types (σ.drop d))).Closed) {j W} {v₁ v₂ : MVal} :
    VRelE C σ j W v₁ v₂ → VRelE C σ' j W v₁ v₂ := by
  intro V
  refine VRelE.env_mono_occurs hC ⟨c.len'.symm, fun k E E' hk hE hE' => ?_⟩ V
  have hdk : d ≤ k := Nat.le_of_not_lt fun h => Typ.not_occurs_of_closed hcl h hk
  have e : σ[k]? = σ'[k]? := by
    rw [← Nat.add_sub_cancel' hdk, ← List.getElem?_drop, ← List.getElem?_drop, c.frozen]
  rw [hE, hE', Option.some.injEq] at e
  subst e
  exact ⟨rfl, Rel.Le.refl _⟩

/-- `fmap` at a functor closed once its frozen positions are filled in is
the identity. -/
lemma fmap_ok_closed {C : Typ} {i d} {σ σ' : SemEnv} {Ss Cs : List Typ} {body : Term}
    (c : FmapCtx i d σ σ' Ss Cs) (hC : C.Wf σ.length)
    (hcl : (C.freeze d (SemEnv.types (σ.drop d))).Closed)
    (hb : Term.fmap (C.freeze d (SemEnv.types (σ.drop d))) Ss Cs = Term.nlam Cs.length (Term.lam body))
    {W} {fns₁ fns₂ : List MVal} {v₁ v₂ : MVal} : W.Wf i → VRelE C σ i W v₁ v₂ →
    Rel.term Frame.std (VRelE C σ') i W (body.subs (v₁.val :: fns₁.reverse.map Subtype.val) 0)
      (body.subs (v₂.val :: fns₂.reverse.map Subtype.val) 0) := by
  intro hW V
  obtain rfl := Term.fmap_closed_body hcl hb
  simp only [Term.subs_var0]
  exact Rel.term.intro (.value v₁.property) (.value v₂.property) (World.ExtW.refl hW)
    (c.rel_closed hC hcl V)

/-- The `fmap` lemma from its cases where the frozen functor is open. -/
private lemma FmapOK.of_open {C : Typ} :
    (∀ ⦃i d : Nat⦄ ⦃σ σ' : SemEnv⦄ ⦃Ss Cs : List Typ⦄ ⦃body : Term⦄,
      FmapCtx i d σ σ' Ss Cs → C.Wf σ.length → ¬ (C.freeze d (SemEnv.types (σ.drop d))).Closed →
      Term.fmap (C.freeze d (SemEnv.types (σ.drop d))) Ss Cs = Term.nlam Cs.length (Term.lam body) →
      ∀ ⦃W⦄ ⦃fns₁ fns₂ : List MVal⦄ ⦃v₁ v₂ : MVal⦄, W.Wf i →
        FmapFns d σ σ' Ss Cs i W fns₁ fns₂ →
        VRelE C σ i W v₁ v₂ →
        Rel.term Frame.std (VRelE C σ') i W
          (body.subs (v₁.val :: fns₁.reverse.map Subtype.val) 0)
          (body.subs (v₂.val :: fns₂.reverse.map Subtype.val) 0)) → FmapOK C := by
  intro h
  intro i d σ σ' Ss Cs body c hC hb W fns₁ fns₂ v₁ v₂ hW F V
  by_cases hcl : (C.freeze d (SemEnv.types (σ.drop d))).Closed
  · exact fmap_ok_closed c hC hcl hb hW V
  · exact h c hC hcl hb hW F V

/-- A type that is closed wherever it is well formed, such as `𝟭`, `Ⓐ A`,
`Ⓔ A` and `Chan A`: its frozen functor is closed. -/
private lemma fmap_ok_of_closed {C : Typ} : (∀ {n}, C.Wf n → C.Closed) → FmapOK C :=
  fun hC => FmapOK.of_open fun _ _ _ _ _ _ _ _ hw hopen => by
    rw [Typ.freeze_closed (hC hw)] at hopen; exact absurd (hC hw) hopen

/-- `fmap` at a variable whose frozen functor is open: a mapped
position (a frozen one holds the entry's closed type), at which the body
applies the function to the value. -/
lemma FmapCtx.fmap_var {n i d} {σ σ' : SemEnv} {Ss Cs : List Typ} {body : Term}
    (c : FmapCtx i d σ σ' Ss Cs) (hopen : ¬ ((Typ.var n).freeze d (SemEnv.types (σ.drop d))).Closed)
    (hb : Term.fmap ((Typ.var n).freeze d (SemEnv.types (σ.drop d))) Ss Cs =
      Term.nlam Cs.length (Term.lam body)) {E : SemTy} (hE : σ[n]? = some E)
    {fns₁ fns₂ : List MVal} : fns₁.length = Cs.length → fns₂.length = Cs.length →
    n < d ∧ ∃ (E' : SemTy) (f₁ f₂ : MVal), σ'[n]? = some E' ∧ fns₁[n]? = some f₁ ∧ fns₂[n]? = some f₂ ∧
      (∀ v : MVal, body.subs (v.val :: fns₁.reverse.map Subtype.val) 0 = f₁.val.app v.val) ∧
      (∀ v : MVal, body.subs (v.val :: fns₂.reverse.map Subtype.val) 0 = f₂.val.app v.val) := by
  intro hl₁ hl₂
  have hlt := Nat.lt_of_not_le fun hge => hopen (c.freeze_var_closed hge hE)
  have hm : n < Cs.length := lt_of_lt_of_le hlt c.hdC
  have hn : n < σ'.length := by rw [c.len']; exact (List.getElem?_eq_some_iff.mp hE).1
  rw [Typ.freeze_var_lt hlt, Term.fmap_var, ite_eq_left hm] at hb
  obtain rfl := (Term.nlam_lam_inj hb).symm
  exact ⟨hlt, _, _, _, List.getElem?_eq_getElem hn, List.getElem?_eq_getElem (by rw [hl₁]; exact hm),
    List.getElem?_eq_getElem (by rw [hl₂]; exact hm), fun _ => fmap_var_subs hl₁ hm
      (List.getElem?_eq_getElem _), fun _ => fmap_var_subs hl₂ hm (List.getElem?_eq_getElem _)⟩

/-- A variable: at a mapped position the function is applied. -/
private lemma fmap_ok_var {n} : FmapOK (.var n) := by
  refine FmapOK.of_open fun i d σ σ' Ss Cs body c _ hopen hb W fns₁ fns₂ v₁ v₂ hW F V => ?_
  obtain ⟨E, hE, V⟩ := VRelE.var_def.mp V
  obtain ⟨hlt, E', f₁, f₂, hE', hf₁, hf₂, e₁, e₂⟩ := c.fmap_var hopen hb hE F.len₁ F.len₂
  rw [e₁, e₂]
  obtain ⟨b₁, b₂, rfl, rfl, -, -, happ, -⟩ :=
    Rel.arr_def.mp (F.mapped n hlt E E' f₁ f₂ hE hE' hf₁ hf₂)
  obtain ⟨r₁, r₂, W₁, R₁, R₂, X, Vr⟩ := happ i le_rfl W (World.le.refl _) hW v₁ v₂ V
  exact Rel.term.intro (.app (.value IsMValue.lam) (.value v₁.property) R₁)
    (.app (.value IsMValue.lam) (.value v₂.property) R₂) X (VRelE.var_def.mpr ⟨E', hE', Vr⟩)

private lemma fmap_ok_prod {A1 A2} : FmapOK A1 → FmapOK A2 → FmapOK (A1 ⨂ A2) := by
  intro ih1 ih2
  refine FmapOK.of_open fun i d σ σ' Ss Cs body c hC hopen hb W fns₁ fns₂ v₁ v₂ hW F V => ?_
  cases hC with | prod hA1 hA2 =>
  rw [Typ.freeze_prod, Term.fmap_prod (by rwa [← Typ.freeze_prod])] at hb
  obtain rfl := (Term.nlam_lam_inj hb).symm
  obtain ⟨body₁, hb₁⟩ := Term.fmap_nlam (A1.freeze d (SemEnv.types (σ.drop d))) Ss Cs
  obtain ⟨body₂, hb₂⟩ := Term.fmap_nlam (A2.freeze d (SemEnv.types (σ.drop d))) Ss Cs
  rw [fmap_prod_subs F.len₁, fmap_prod_subs F.len₂]
  rw [VRelE.prod_eq] at V
  obtain ⟨a₁, a₂, b₁, b₂, rfl, rfl, Va, Vb⟩ := V
  obtain ⟨r₁, r₂, W₁, R₁, R₂, X₁, Vr⟩ := ih1 c hA1 hb₁ hW F Va
  obtain ⟨q₁, q₂, W₂, Q₁, Q₂, X₂, Vq⟩ :=
    ih2 c hA2 hb₂ X₁.wf (F.mono X₁.toLe) (VRelE.mono c.good.mono X₁.toLe Vb)
  refine Rel.term.intro (Eval.fmap_pair hb₁ hb₂ F.len₁ (F.closed₁ c.len) R₁ Q₁)
    (Eval.fmap_pair hb₁ hb₂ F.len₂ (F.closed₂ c.len) R₂ Q₂) (X₁.trans X₂) ?_
  rw [VRelE.prod_eq]
  exact ⟨r₁, r₂, q₁, q₂, rfl, rfl, VRelE.mono c.good'.mono X₂.toLe Vr, Vq⟩

private lemma fmap_ok_sum {A1 A2} : FmapOK A1 → FmapOK A2 → FmapOK (A1 ⨁ A2) := by
  intro ih1 ih2
  refine FmapOK.of_open fun i d σ σ' Ss Cs body c hC hopen hb W fns₁ fns₂ v₁ v₂ hW F V => ?_
  cases hC with | sum hA1 hA2 =>
  rw [Typ.freeze_sum, Term.fmap_sum (by rwa [← Typ.freeze_sum])] at hb
  obtain rfl := (Term.nlam_lam_inj hb).symm
  obtain ⟨body₁, hb₁⟩ := Term.fmap_nlam (A1.freeze d (SemEnv.types (σ.drop d))) Ss Cs
  obtain ⟨body₂, hb₂⟩ := Term.fmap_nlam (A2.freeze d (SemEnv.types (σ.drop d))) Ss Cs
  have hfcl₁ := F.closed₁ c.len
  have hfcl₂ := F.closed₂ c.len
  rw [fmap_sum_subs F.len₁, fmap_sum_subs F.len₂]
  rw [VRelE.sum_eq] at V ⊢
  rcases V with ⟨a₁, a₂, rfl, rfl, Va⟩ | ⟨b₁, b₂, rfl, rfl, Vb⟩
  · obtain ⟨r₁, r₂, W₁, R₁, R₂, X, Vr⟩ := ih1 c hA1 hb₁ hW F Va
    exact Rel.term.intro (v₁ := MVal.in1 r₁) (v₂ := MVal.in1 r₂)
      (Eval.fmap_case_in1 hb₁ F.len₁ hfcl₁ R₁) (Eval.fmap_case_in1 hb₁ F.len₂ hfcl₂ R₂) X
      (.inl ⟨r₁, r₂, rfl, rfl, Vr⟩)
  · obtain ⟨r₁, r₂, W₁, R₁, R₂, X, Vr⟩ := ih2 c hA2 hb₂ hW F Vb
    exact Rel.term.intro (v₁ := MVal.in2 r₁) (v₂ := MVal.in2 r₂)
      (Eval.fmap_case_in2 hb₂ F.len₁ hfcl₁ R₁) (Eval.fmap_case_in2 hb₂ F.len₂ hfcl₂ R₂) X
      (.inr ⟨r₁, r₂, rfl, rfl, Vr⟩)

/-- **A function type.** The body of `fmap` with related values and
functions substituted is a closure related at the function type over the
target environment (by induction on the index, for ticks). -/
lemma fmap_arr_rel {T A2} (ih2 : FmapOK A2) {i d} {σ σ' : SemEnv} {Ss Cs : List Typ} {body : Term}
    (c : FmapCtx i d σ σ' Ss Cs) (hC : (T ⟶ A2).Wf σ.length)
    (hopen : ¬ ((T ⟶ A2).freeze d (SemEnv.types (σ.drop d))).Closed)
    (hb : Term.fmap ((T ⟶ A2).freeze d (SemEnv.types (σ.drop d))) Ss Cs =
      Term.nlam Cs.length (Term.lam body)) {W} {fns₁ fns₂ : List MVal} {v₁ v₂ : MVal} :
    FmapFns d σ σ' Ss Cs i W fns₁ fns₂ → VRelE (T ⟶ A2) σ i W v₁ v₂ →
    ∃ b₁ b₂, body.subs (v₁.val :: fns₁.reverse.map Subtype.val) 0 = Term.lam b₁ ∧
      body.subs (v₂.val :: fns₂.reverse.map Subtype.val) 0 = Term.lam b₂ ∧
      VRelE (T ⟶ A2) σ' i W ⟨Term.lam b₁, IsMValue.lam⟩ ⟨Term.lam b₂, IsMValue.lam⟩ := by
  intro F V
  have hC₀ := hC
  cases hC with | arr hT hA2 =>
  have hb₀ := hb
  rw [Typ.freeze_arr, Term.fmap_arr (by rwa [← Typ.freeze_arr])] at hb
  obtain rfl := (Term.nlam_lam_inj hb).symm
  set Ts := SemEnv.types (σ.drop d)
  obtain ⟨body₂, hb₂⟩ := Term.fmap_nlam (A2.freeze d Ts) Ss Cs
  have hvar1 : ∀ {v : Term} {τ : List Term}, (Term.var 1).subs (v :: τ) 1 = v := by
    intro v τ; simp [Term.subs]
  have hvar0 : ∀ {σ : List Term}, (Term.var 0).subs σ 1 = Term.var 0 := by
    intro σ; simp [Term.subs]
  let M : List MVal → MVal → Term := fun fns v =>
    ((Term.fmap (A2.freeze d Ts) Ss Cs).apps (fns.map Subtype.val)).app (v.val.app (Term.var 0))
  have hE : ∀ (v : MVal) (fns : List MVal), fns.length = Cs.length →
      (Term.lam (((Term.fmap (A2.freeze d Ts) Ss Cs).apps ((List.range Cs.length).map
          (fun i => Term.var (Cs.length + 1 - i)))).app ((Term.var 1).app (Term.var 0)))).subs
        (v.val :: fns.reverse.map Subtype.val) 0 = Term.lam (M fns v) := by
    intro v fns hl
    change Term.lam (Term.app (((Term.fmap _ Ss Cs).apps _).subs _ 1)
      (Term.app ((Term.var 1).subs _ 1) ((Term.var 0).subs _ 1))) = _
    rw [hvar1, hvar0, fmap_apps_subs1 hl]
  suffices key : ∀ j, j ≤ i → ∀ W (fns₁ fns₂ : List MVal) (v₁ v₂ : MVal),
      FmapFns d σ σ' Ss Cs j W fns₁ fns₂ → VRelE (T ⟶ A2) σ j W v₁ v₂ →
      VRelE (T ⟶ A2) σ' j W ⟨Term.lam (M fns₁ v₁), IsMValue.lam⟩
        ⟨Term.lam (M fns₂ v₂), IsMValue.lam⟩ by
    exact ⟨_, _, hE v₁ fns₁ F.len₁, hE v₂ fns₂ F.len₂, key i le_rfl W fns₁ fns₂ v₁ v₂ F V⟩
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj W fns₁ fns₂ v₁ v₂ F V
  obtain ⟨Tb₁, Tb₂⟩ := (c.down hj).body_typed hC₀ hb₀ F V
  rw [hE v₁ fns₁ F.len₁, c.typeC' hC₀] at Tb₁
  rw [hE v₂ fns₂ F.len₂, c.typeC' hC₀] at Tb₂
  have hfcl₁ := F.closed₁ c.len
  have hfcl₂ := F.closed₂ c.len
  have V' := V
  rw [VRelE.arr_eq] at V'
  obtain ⟨k₁, k₂, rfl, rfl, Tk₁, Tk₂, vapp, vtk⟩ := Rel.arr_def.mp V'
  rw [VRelE.arr_eq]
  refine Rel.arr_def.mpr ⟨_, _, rfl, rfl, Tb₁, Tb₂, fun k hk W' hle hW' y₁ y₂ hy => ?_,
    fun k hk τ W' Tk => ?_⟩
  · -- applying the mapped closure: the original one, then `fmap`
    have hs : ∀ (fns : List MVal) (k : Term) (y : MVal), (∀ f ∈ fns, f.val.Closed) →
        (Term.lam k).Closed →
        (M fns ⟨Term.lam k, IsMValue.lam⟩).sub y.val =
          ((Term.fmap (A2.freeze d Ts) Ss Cs).apps (fns.map Subtype.val)).app ((Term.lam k).app y.val) := by
      intro fns k y hf hk
      simp only [M, Term.sub]
      change Term.app (((Term.fmap _ Ss Cs).apps (fns.map Subtype.val)).subs [y.val] 0)
        (Term.app ((Term.lam k).subs [y.val] 0) ((Term.var 0).subs [y.val] 0)) = _
      have hl : (fns.map Subtype.val).map (·.subs [y.val] 0) = fns.map Subtype.val := by
        rw [List.map_map]; exact List.map_congr_left (fun f hfm => (hf f hfm).subs)
      rw [Term.subs_apps, Term.fmap_subs, Term.subs_var0, hk.subs, hl]
    show Rel.term Frame.std (VRelE A2 σ') k W' ((M fns₁ ⟨Term.lam k₁, IsMValue.lam⟩).sub y₁.val)
      ((M fns₂ ⟨Term.lam k₂, IsMValue.lam⟩).sub y₂.val)
    rw [hs fns₁ k₁ y₁ hfcl₁ Tk₁.closedAt, hs fns₂ k₂ y₂ hfcl₂ Tk₂.closedAt]
    have hy' : VRelE T σ k W' y₁ y₂ := by
      rw [VRelE.closed hT] at hy ⊢; exact hy
    obtain ⟨w₁, w₂, W₁, R₁, R₂, X₁, Vw⟩ := vapp k hk W' hle hW' y₁ y₂ hy'
    obtain ⟨r₁, r₂, W₂, Q₁, Q₂, X₂, Vr⟩ :=
      ih2 (c.down (hk.trans hj)) hA2 hb₂ X₁.wf ((F.down hk).mono (hle.trans X₁.toLe)) Vw
    exact Rel.term.intro
      (Eval.fmap_apps_app hb₂ F.len₁ hfcl₁ (.app (.value IsMValue.lam) (.value y₁.2) R₁) Q₁)
      (Eval.fmap_apps_app hb₂ F.len₂ hfcl₂ (.app (.value IsMValue.lam) (.value y₂.2) R₂) Q₂)
      (X₁.trans X₂) Vr
  · -- across a tick, by the induction
    have := ih k hk (hk.le.trans hj) W' fns₁ fns₂ ⟨Term.lam k₁, IsMValue.lam⟩
      ⟨Term.lam k₂, IsMValue.lam⟩ (F.tick hk Tk) (by rw [VRelE.arr_eq]; exact vtk k hk τ W' Tk)
    rw [VRelE.arr_eq] at this
    exact this

/-- A function type: the closure of `fmap_arr_rel`, a value. -/
private lemma fmap_ok_arr {T A2} : FmapOK A2 → FmapOK (T ⟶ A2) := by
  intro ih2
  refine FmapOK.of_open fun i d σ σ' Ss Cs body c hC hopen hb W fns₁ fns₂ v₁ v₂ hW F V => ?_
  obtain ⟨b₁, b₂, e₁, e₂, V'⟩ := fmap_arr_rel ih2 c hC hopen hb F V
  rw [e₁, e₂]
  exact Rel.term.intro (.value IsMValue.lam) (.value IsMValue.lam) (World.ExtW.refl hW) V'

/-- `fmap A Ss Cs`, applied to its functions, evaluates to a function that
is related as one when the functions are. -/
private lemma fmap_fun {A : Typ} (ih : FmapOK A) {d} {σ σ' : SemEnv} {Ss Cs : List Typ}
    {body : Term} : A.Wf σ.length →
    Term.fmap (A.freeze d (SemEnv.types (σ.drop d))) Ss Cs = Term.nlam Cs.length (Term.lam body) →
    ∀ i, FmapCtx i d σ σ' Ss Cs → ∀ W (fns₁ fns₂ : List MVal),
      FmapFns d σ σ' Ss Cs i W fns₁ fns₂ →
      Rel.arr Frame.std (A.substAll σ.types ⟶ A.substAll σ'.types) (VRelE A σ) (VRelE A σ') i W
        ⟨Term.lam (body.subs (fns₁.reverse.map Subtype.val) 1), IsMValue.lam⟩
        ⟨Term.lam (body.subs (fns₂.reverse.map Subtype.val) 1), IsMValue.lam⟩ := by
  intro hA hb
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih' =>
  intro c W fns₁ fns₂ F
  have hty : (A.freeze d (SemEnv.types (σ.drop d))).substAll Ss ⟶
      (A.freeze d (SemEnv.types (σ.drop d))).substAll Cs =
      A.substAll σ.types ⟶ A.substAll σ'.types := by
    rw [c.typeS' hA, c.typeC' hA]
  refine Rel.arr_def.mpr ⟨_, _, rfl, rfl, ?_, ?_, fun j hj W' hle hW' a₁ a₂ ha => ?_,
    fun j hj τ W' Tk => ih' j hj (c.down hj.le) W' fns₁ fns₂ (F.tick hj Tk)⟩
  · rw [← hty]
    exact HasType.fmap_value_typed (c.wf_freeze hA) c.len c.closedS c.closedC hb F.len₁
      F.typed₁
  · rw [← hty]
    exact HasType.fmap_value_typed (c.wf_freeze hA) c.len c.closedS c.closedC hb F.len₂
      F.typed₂
  · rw [Term.sub, Term.sub, Term.subs_subs_closed (MVal.closed_rev (F.closed₁ c.len)),
      Term.subs_subs_closed (MVal.closed_rev (F.closed₂ c.len))]
    exact ih (c.down hj) hA hb hW' ((F.down hj).mono hle) ha

/-- **A signal type.** `fmap` maps with `smap` of the `fmap` of the heads'
type (`Rel.smap`); below the index the relations are the closed ones, as the
entries are canonical there. -/
private lemma fmap_ok_sig {A'} : FmapOK A' → FmapOK (.sig A') := by
  intro ih
  refine FmapOK.of_open fun i d σ σ' Ss Cs body c hC hopen hb W fns₁ fns₂ v₁ v₂ hW F V => ?_
  cases hC with | sig hA' =>
  rw [Typ.freeze_sig, Term.fmap_sig (by rwa [← Typ.freeze_sig])] at hb
  obtain rfl := (Term.nlam_lam_inj hb).symm
  set Ts := SemEnv.types (σ.drop d)
  obtain ⟨body', hb'⟩ := Term.fmap_nlam (A'.freeze d Ts) Ss Cs
  have hTc : ((A'.freeze d Ts).substAll Cs).Closed :=
    Typ.substAll_Wf_closed (c.wf_freeze hA') c.closedC
  have hsm : ∀ {σ : List Term} {k : Nat},
      (Term.smap ((A'.freeze d Ts).substAll Cs)).subs σ k = Term.smap ((A'.freeze d Ts).substAll Cs) :=
    fun {σ k} => (HasType.smap (Γ := []) (H := ∅) (Δ := ∅) (A := 𝟭) Typ.Wf.unit hTc).closed
  have hE : ∀ (v : MVal) (fns : List MVal), fns.length = Cs.length →
      (((Term.smap ((A'.freeze d Ts).substAll Cs)).app ((Term.fmap (A'.freeze d Ts) Ss Cs).apps
          ((List.range Cs.length).map (fun i => Term.var (Cs.length - i))))).app (Term.var 0)).subs
        (v.val :: fns.reverse.map Subtype.val) 0 =
      ((Term.smap ((A'.freeze d Ts).substAll Cs)).app
        ((Term.fmap (A'.freeze d Ts) Ss Cs).apps (fns.map Subtype.val))).app v.val := by
    intro v fns hl
    change Term.app (Term.app ((Term.smap _).subs _ 0)
      (((Term.fmap _ Ss Cs).apps _).subs _ 0)) ((Term.var 0).subs _ 0) = _
    rw [hsm, Term.subs_var0, fmap_apps_subs hl]
  rw [hE v₁ fns₁ F.len₁, hE v₂ fns₂ F.len₂]
  have hT' : (A'.freeze d Ts).substAll Cs = A'.substAll σ'.types := c.typeC' hA'
  have hS' : (A'.freeze d Ts).substAll Ss = A'.substAll σ.types := c.typeS' hA'
  have VF := fmap_fun ih hA' hb' i c W fns₁ fns₂ F
  have hSc : (A'.substAll σ.types).Closed := by
    rw [← hS']; exact Typ.substAll_Wf_closed (by rw [c.len]; exact c.wf_freeze hA') c.closedS
  have hTc' : (A'.substAll σ'.types).Closed := hT' ▸ hTc
  have hA'w : A'.Wf σ'.length := by rw [c.len']; exact hA'
  have hS := (Rel.smap (VRelE.mono (A := A') c.good'.mono) hSc hTc' i
    (VRelE.eq_closed_below hA' c.good.closed c.canon)
    (VRelE.eq_closed_below hA'w c.good'.closed c.canon') W _ _ VF).2
  obtain ⟨t₁, t₂, e₁, e₂, -, -, happ, -⟩ := Rel.arr_def.mp hS
  have V' : Rel.sig (A'.substAll σ.types) (VRelE A' σ) i W v₁ v₂ := by
    have := V; rw [VRelE.sig_eq] at this; exact this
  obtain ⟨r₁, r₂, W₁, R₁, R₂, X, Vr⟩ := happ i le_rfl W (World.le.refl _) hW v₁ v₂ V'
  have hF₁ : (Term.lam (body'.subs (fns₁.reverse.map Subtype.val) 1)).Closed :=
    (HasType.fmap_value_typed (c.wf_freeze hA') c.len c.closedS c.closedC hb' F.len₁
      F.typed₁).closedAt
  have hF₂ : (Term.lam (body'.subs (fns₂.reverse.map Subtype.val) 1)).Closed :=
    (HasType.fmap_value_typed (c.wf_freeze hA') c.len c.closedS c.closedC hb' F.len₂
      F.typed₂).closedAt
  have RF₁ := Eval.fmap_apps (ε := W.ε₁) hb' F.len₁ (F.closed₁ c.len)
  have RF₂ := Eval.fmap_apps (ε := W.ε₂) hb' F.len₂ (F.closed₂ c.len)
  simp only [MVal.lam, Subtype.ext_iff] at e₁ e₂
  rw [hT']
  refine Rel.term.intro
    (.app (Eval.smap_app hF₁ RF₁) (.value v₁.2) (by rw [Term.smapLam] at e₁; cases e₁; exact R₁))
    (.app (Eval.smap_app hF₂ RF₂) (.value v₂.2) (by rw [Term.smapLam] at e₂; cases e₂; exact R₂)) X ?_
  rw [VRelE.sig_eq]
  exact Vr

/-- The context of the `fmap` that `rebStep` runs, at an index up to the
context's: the μ's variable is one more mapped position, sent from the
pairing of the source and target μ-entries to the target's. -/
lemma FmapCtx.mu_step {A' i d} {σ σ' : SemEnv} {Ss Cs : List Typ} (c : FmapCtx i d σ σ' Ss Cs)
    (hC : (μ A').Wf σ.length) {j} : j ≤ i →
    FmapCtx j (d + 1) (SemTy.pairE (SemTy.cap (μ A') σ) (SemTy.cap (μ A') σ') :: σ)
      (SemTy.cap (μ A') σ' :: σ')
      (((μ A').substAll σ.types ⨂ (μ A').substAll σ'.types) :: Ss)
      ((μ A').substAll σ'.types :: Cs) := by
  intro hj
  have hC' : (μ A').Wf σ'.length := by rw [c.len']; exact hC
  have hS : ((μ A').substAll σ.types).Closed := hC.muBody_closed c.good
  have hT : ((μ A').substAll σ'.types).Closed := hC'.muBody_closed c.good'
  have hcapTg : (SemTy.cap (μ A') σ').Good := SemTy.cap_good hC' c.good'
  have hcapSc := SemTy.cap_canonBelow hC c.good.closed c.canon
  have hcapTc := SemTy.cap_canonBelow hC' c.good'.closed c.canon'
  have cj := c.down hj
  exact
    { good := SemEnv.All.cons (SemTy.pairE_good (SemTy.cap_good hC c.good) hcapTg) c.good
      good' := SemEnv.All.cons hcapTg c.good'
      canon := SemEnv.All.cons (SemTy.pairE_canonBelow (hcapSc.down hj) (hcapTc.down hj)) cj.canon
      canon' := SemEnv.All.cons (hcapTc.down hj) cj.canon'
      hd := by simp only [List.length_cons]; have := c.hd; omega
      len' := by simp [c.len']
      len := by simp [c.len]
      hdC := by simp only [List.length_cons]; have := c.hdC; omega
      closedS := by
        intro S hSm; rcases List.mem_cons.mp hSm with rfl | hSm
        · exact Typ.Wf.prod hS hT
        · exact c.closedS S hSm
      closedC := by
        intro C hCm; rcases List.mem_cons.mp hCm with rfl | hCm
        · exact hT
        · exact c.closedC C hCm
      typeS := fun k hk => by
        cases k with
        | zero => rfl
        | succ k => simpa using c.typeS k (by omega)
      typeC := fun k hk => by
        cases k with
        | zero => rfl
        | succ k => simpa using c.typeC k (by omega)
      frozen := cj.frozen }

/-- …and its functions: `pr2` in front of the ones `fmap` was given. -/
lemma FmapFns.mu_step {A' d} {σ σ' : SemEnv} {Ss Cs : List Typ} {j W} {fns₁ fns₂ : List MVal} :
    ((μ A').substAll σ.types).Closed → ((μ A').substAll σ'.types).Closed →
    FmapFns d σ σ' Ss Cs j W fns₁ fns₂ →
    FmapFns (d + 1) (SemTy.pairE (SemTy.cap (μ A') σ) (SemTy.cap (μ A') σ') :: σ)
      (SemTy.cap (μ A') σ' :: σ')
      (((μ A').substAll σ.types ⨂ (μ A').substAll σ'.types) :: Ss)
      ((μ A').substAll σ'.types :: Cs) j W (pr2Fn :: fns₁) (pr2Fn :: fns₂) :=
  fun hS hT F => ⟨F.toFmapTyped.mu_step hS hT, F.mapped.cons (pr2Fn_rel hS hT j W)⟩

/-- The body of `fmap` at an open μ-type over a context, with a value and
the functions substituted: a `recur` with step `rebStep`. -/
lemma FmapCtx.fmap_mu_body {A' : Typ} {i d} {σ σ' : SemEnv} {Ss Cs : List Typ}
    (c : FmapCtx i d σ σ' Ss Cs) (hC : (μ A').Wf σ.length)
    (hopen : ¬ ((μ A').freeze d (SemEnv.types (σ.drop d))).Closed) {body : Term}
    (hb : Term.fmap ((μ A').freeze d (SemEnv.types (σ.drop d))) Ss Cs =
      Term.nlam Cs.length (Term.lam body)) {v} {fns : List MVal} : fns.length = Cs.length →
    body.subs (v :: fns.reverse.map Subtype.val) 0 =
      Term.recur (A'.muBody σ.types) ((μ A').substAll σ'.types)
        (rebStep (A'.muBody σ.types) (A'.muBody σ'.types)
          (A'.freeze (d + 1) (SemEnv.types (σ.drop d))) Ss Cs fns) v := by
  intro hl
  have hA'w : A'.Wf (σ.length + 1) := hC.mu_body
  have hAnn : (A'.freeze (d + 1) (SemEnv.types (σ.drop d))).substAll (α₀ :: Cs) =
      A'.muBody σ'.types :=
    c.freeze_succ_mu hA'w
  rw [Typ.freeze_mu c.closed_frozen] at hb hopen
  rw [fmap_mu_subs c.closedS c.closedC hopen hb hl, hAnn, c.freeze_succ_muBody hA'w]
  rfl

/-- The typing of `rebStep` over a context: from the source body with the
pairs for the μ's variable, into the target μ-type. -/
lemma FmapCtx.rebStep_typed {A' : Typ} {i d} {σ σ' : SemEnv} {Ss Cs : List Typ}
    (c : FmapCtx i d σ σ' Ss Cs) (hC : (μ A').Wf σ.length) {Δ H} {fns : List MVal} :
    fns.length = Cs.length →
    (∀ k (hS : k < Ss.length) (hC : k < Cs.length) (hf : k < fns.length),
      ⊢[Δ, H] (fns[k]'hf).val ⦂ Ss[k]'hS ⟶ Cs[k]'hC) →
    [(A'.muBody σ.types).sub ((μ A').substAll σ.types ⨂ (μ A').substAll σ'.types)] ⊢[Δ, H]
      rebStep (A'.muBody σ.types) (A'.muBody σ'.types) (A'.freeze (d + 1) (SemEnv.types (σ.drop d)))
        Ss Cs fns ⦂ (μ A').substAll σ'.types := by
  intro hl hty
  have hC' : (μ A').Wf σ'.length := by rw [c.len']; exact hC
  have hA'w : A'.Wf (σ.length + 1) := hC.mu_body
  have hS : ((μ A').substAll σ.types).Closed := hC.muBody_closed c.good
  have hT : ((μ A').substAll σ'.types).Closed := hC'.muBody_closed c.good'
  have hsubS : (A'.freeze (d + 1) (SemEnv.types (σ.drop d))).substAll
      (((μ A').substAll σ.types ⨂ (μ A').substAll σ'.types) :: Ss) =
      (A'.muBody σ.types).sub ((μ A').substAll σ.types ⨂ (μ A').substAll σ'.types) := by
    rw [c.freeze_succ_S hA'w, Typ.muBody_sub (by simpa using hA'w) c.good.closed]
  have hsubC : (A'.freeze (d + 1) (SemEnv.types (σ.drop d))).substAll
      ((μ A').substAll σ'.types :: Cs) = (A'.muBody σ'.types).sub ((μ A').substAll σ'.types) := by
    rw [c.freeze_succ_C hA'w, Typ.muBody_sub (by simpa [c.len'] using hA'w) c.good'.closed]
  exact Equality.rebStep_typed hS hT (c.wf_freeze_succ hA'w) c.len c.closedS c.closedC hl hty hsubS hsubC

/-- …on both sides, for functions typed as `fmap` asks. -/
lemma FmapCtx.rebStep_typed₂ {A' : Typ} {i d} {σ σ' : SemEnv} {Ss Cs : List Typ}
    (c : FmapCtx i d σ σ' Ss Cs) (hC : (μ A').Wf σ.length) {W} {fns₁ fns₂ : List MVal} :
    FmapTyped Ss Cs W fns₁ fns₂ →
    ([(A'.muBody σ.types).sub ((μ A').substAll σ.types ⨂ (μ A').substAll σ'.types)]
      ⊢[W.Δ₁, W.ε₁.now.type] rebStep (A'.muBody σ.types) (A'.muBody σ'.types)
        (A'.freeze (d + 1) (SemEnv.types (σ.drop d))) Ss Cs fns₁ ⦂ (μ A').substAll σ'.types) ∧
    ([(A'.muBody σ.types).sub ((μ A').substAll σ.types ⨂ (μ A').substAll σ'.types)]
      ⊢[W.Δ₂, W.ε₂.now.type] rebStep (A'.muBody σ.types) (A'.muBody σ'.types)
        (A'.freeze (d + 1) (SemEnv.types (σ.drop d))) Ss Cs fns₂ ⦂ (μ A').substAll σ'.types) :=
  fun Ty => ⟨c.rebStep_typed hC Ty.len₁ Ty.typed₁, c.rebStep_typed hC Ty.len₂ Ty.typed₂⟩

/-- **A μ-type.** `fmap` rebuilds the value by a `recur` whose step is the
`fmap` of the body with `pr2` at the μ's variable (`rebStep`). -/
private lemma fmap_ok_mu {A'} : FmapOK A' → FmapOK (μ A') := by
  intro ih
  refine FmapOK.of_open fun i d σ σ' Ss Cs body c hC hopen hb W fns₁ fns₂ v₁ v₂ hW F V => ?_
  have hC' : (μ A').Wf σ'.length := by rw [c.len']; exact hC
  have hA'w : A'.Wf (σ.length + 1) := hC.mu_body
  have hS : ((μ A').substAll σ.types).Closed := hC.muBody_closed c.good
  have hT : ((μ A').substAll σ'.types).Closed := hC'.muBody_closed c.good'
  rw [c.fmap_mu_body hC hopen hb F.len₁, c.fmap_mu_body hC hopen hb F.len₂]
  have hcapTg : (SemTy.cap (μ A') σ').Good := SemTy.cap_good hC' c.good'
  have hcapTc : (SemTy.cap (μ A') σ').CanonBelow i :=
    SemTy.cap_canonBelow hC' c.good'.closed c.canon'
  refine recur_ok (ρ := σ) ih hC c.good c.canon hT (eB := SemTy.cap (μ A') σ') rfl
    hcapTg hcapTc
    (fun j W' => FmapFns d σ σ' Ss Cs j W' fns₁ fns₂)
    ⟨fun h F => F.mono h, fun h F => F.down h, fun F T => F.tick (Nat.lt_succ_self _) T⟩
    (fun F' => c.rebStep_typed₂ hC F'.toFmapTyped)
    ?_ F hW V
  -- the step: `fmap` of the body with `pr2` at the μ's variable
  intro j W' w₁ w₂ hj F' hW' Vw
  obtain ⟨body', hb'⟩ := Term.fmap_nlam (A'.freeze (d + 1) (SemEnv.types (σ.drop d)))
    (((μ A').substAll σ.types ⨂ (μ A').substAll σ'.types) :: Ss) ((μ A').substAll σ'.types :: Cs)
  obtain ⟨r₁, r₂, W₁, R₁, R₂, X, Vr⟩ :=
    ih (c.mu_step hC hj) hA'w hb' hW' (F'.mu_step hS hT) Vw
  exact Rel.term.intro (Eval.rebStep hb' F'.len₁ (F'.closed₁ c.len) R₁)
    (Eval.rebStep hb' F'.len₂ (F'.closed₂ c.len) R₂) X
    ((VRelE.mu_unfold hC').mpr ⟨r₁, r₂, rfl, rfl, Vr⟩)

/-- **The `fmap` lemma**, for every type. -/
theorem fmap_ok : ∀ {A : Typ}, FmapOK A := by
  intro A
  induction A with
  | unit => exact fmap_ok_of_closed fun _ => Typ.Wf.unit
  | var k => exact fmap_ok_var
  | prod A1 A2 ih1 ih2 => exact fmap_ok_prod ih1 ih2
  | sum A1 A2 ih1 ih2 => exact fmap_ok_sum ih1 ih2
  | arr T A2 _ ih2 => exact fmap_ok_arr ih2
  | delayA A' _ =>
      exact fmap_ok_of_closed fun h => by cases h with | delayA h => exact Typ.Wf.delayA h
  | delayE A' _ =>
      exact fmap_ok_of_closed fun h => by cases h with | delayE h => exact Typ.Wf.delayE h
  | chan A' _ => exact fmap_ok_of_closed fun h => by cases h with | chan h => exact Typ.Wf.chan h
  | sig A' ih => exact fmap_ok_sig ih
  | mu A' ih => exact fmap_ok_mu ih

/-- **`recur` at two related values** over a closed μ-type, with steps as in
`RecurSteps`: the `recur` lemma over the empty environment. -/
lemma TRel.recur_val {j F B W s₁ s₂} {c₁ c₂ : MVal} (hB : B.Closed) {Q : Nat → World → Prop} :
    RecurSteps Q F B s₁ s₂ → Q j W → W.Wf j → VRel j (μ F) W c₁ c₂ →
    TRel j B W (Term.recur F B s₁ c₁.val) (Term.recur F B s₂ c₂.val) := by
  intro hS hQ hW Vc
  have hFc : (μ F).Closed := VRelE.mu_wf Vc
  have h := recur_ok (ρ := []) (i := j) fmap_ok hFc SemEnv.All.nil SemEnv.All.nil hB
    (eB := SemTy.canon B) rfl (SemTy.canon_good hB) SemTy.canon_canonBelow Q hS.toLater
    (fun hQ => Typ.muBody_nil_sub.symm ▸ hS.typed hQ)
    (fun _ hQ hW Vw => hS.steps hQ hW (SemTy.pairE_cap_nil ▸ Vw)) hQ hW Vc
  rwa [show F.muBody (SemEnv.types ([] : SemEnv)) = F from Typ.muBody_nil] at h

---------------------------------------
-- Compatibility for `recur`         --
---------------------------------------

/-- **Compatibility for `recur`**, for any relation on substitutions: the
scrutinees are related at the μ-type, and the steps for related arguments
wherever a predicate `Q` holds that the substitutions provide and that
survives allocation, lowering the index and ticks. -/
theorem LogEqR.recur {Δ R i s₁ s₂ t₁ t₂ A B} : B.Closed → LogEqR Δ R i t₁ t₂ (μ A) →
    (∀ j, j ≤ i → ∀ W γ₁ γ₂, W.Wf j → W.Over Δ → R j W γ₁ γ₂ →
      ∃ Q : Nat → World → Prop, Q j W ∧ RecurSteps Q A B (s₁.subs γ₁ 1) (s₂.subs γ₂ 1)) →
    LogEqR Δ R i (Term.recur A B s₁ t₁) (Term.recur A B s₂ t₂) B := by
  intro hB ht hs
  intro j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨c₁, c₂, W₁, R₁, R₂, X₁, Vc⟩ := ht.run hj hW hΔ C
  obtain ⟨Q, hQ, hS⟩ := hs j hj W γ₁ γ₂ hW hΔ C
  obtain ⟨r₁, r₂, W₂, S₁, S₂, X₂, Vr⟩ :=
    (TRel.recur_val hB hS (hS.mono X₁.toLe hQ) X₁.wf Vc).elim
  exact TRel.intro (Eval.recur_of_value R₁ S₁) (Eval.recur_of_value R₂ S₂) (X₁.trans X₂) Vr

/-- That substitutions related by a `LaterRel` stay related (up to `i`, with
the channels) is a predicate that holds later. -/
lemma LaterRel.stepPred {Γ R} (hR : LaterRel Γ R) {i Δ} {γ₁ γ₂ : List Term} :
    WorldPred.Later (fun j W => j ≤ i ∧ R j W γ₁ γ₂ ∧ W.Over Δ) :=
  ⟨fun h ⟨a, b, c⟩ => ⟨a, hR.future b h, c.mono h⟩,
    fun h ⟨a, b, c⟩ => ⟨le_trans h a, hR.down b h, c⟩,
    fun ⟨a, b, c⟩ T => ⟨by omega, hR.tick b T, T.over c⟩⟩

/-- The steps of a `recur`, closed by substitutions related by a `LaterRel`,
are as `RecurSteps` asks, for the predicate that the substitutions stay
related. -/
lemma LogEqR.recur_steps {Δ Γ R R' i s₁ s₂ A B} (hR : LaterRel Γ R) (hA : (μ A).Closed)
    (hB : B.Closed)
    (hR' : ∀ {j W γ₁ γ₂} {u₁ u₂ : MVal}, R j W γ₁ γ₂ → VRel j (A.sub (μ A ⨂ B)) W u₁ u₂ →
      R' j W (u₁.val :: γ₁) (u₂.val :: γ₂))
    (ts : Typed₂ Δ (A.sub (μ A ⨂ B) :: Γ) s₁ s₂ B) (hs : LogEqR Δ R' i s₁ s₂ B) {γ₁ γ₂} :
    RecurSteps (fun j W => j ≤ i ∧ R j W γ₁ γ₂ ∧ W.Over Δ) A B (s₁.subs γ₁ 1) (s₂.subs γ₂ 1) :=
  { hR.stepPred with
    typed := fun ⟨_, C', hΔ'⟩ =>
      ⟨HasType.subs (Γ := [A.sub (μ A ⨂ B)]) (hR.typedL C')
          (ts.left.le (AList.le_empty _) hΔ'.le₁),
        HasType.subs (Γ := [A.sub (μ A ⨂ B)]) (hR.typedR C')
          (ts.right.le (AList.le_empty _) hΔ'.le₂)⟩
    steps := fun {j' W' w₁ w₂} ⟨hj', C', hΔ'⟩ hW' Vw => by
      have Vw' : VRel j' (A.sub (μ A ⨂ B)) W' w₁ w₂ :=
        VRelE.sub_le (ρ := []) hA.mu_body (Typ.Wf.prod hA hB) Vw
      rw [Term.sub, Term.subs_subs_closed (hR.closedL C'), Term.sub,
        Term.subs_subs_closed (hR.closedR C')]
      exact hs j' hj' W' hW' hΔ' _ _ (hR' C' Vw') }

/-- …for related substitutions of values. -/
lemma LogEq.recur_steps {Δ Γ i s₁ s₂ A B} (hA : (μ A).Closed) (hB : B.Closed)
    (hΓ : Ctx.Closed Γ) (ts : Typed₂ Δ (A.sub (μ A ⨂ B) :: Γ) s₁ s₂ B)
    (hs : LogEq Δ (A.sub (μ A ⨂ B) :: Γ) i s₁ s₂ B) {γ₁ γ₂} :
    RecurSteps (fun j W => j ≤ i ∧ CRel j Γ W γ₁ γ₂ ∧ W.Over Δ) A B (s₁.subs γ₁ 1)
      (s₂.subs γ₂ 1) :=
  LogEqR.recur_steps (CRel.laterRel hΓ) hA hB (fun C V => .cons V C) ts hs

/-- **Compatibility for `recur`**, for a relation on substitutions that holds
later, as for `lam` and `fix`. -/
theorem LogEqR.recurL {Δ Γ R R' i s₁ s₂ t₁ t₂ A B} (hR : LaterRel Γ R) (hA : (μ A).Closed)
    (hB : B.Closed)
    (hR' : ∀ {j W γ₁ γ₂} {u₁ u₂ : MVal}, R j W γ₁ γ₂ → VRel j (A.sub (μ A ⨂ B)) W u₁ u₂ →
      R' j W (u₁.val :: γ₁) (u₂.val :: γ₂))
    (ts : Typed₂ Δ (A.sub (μ A ⨂ B) :: Γ) s₁ s₂ B) (hs : LogEqR Δ R' i s₁ s₂ B)
    (ht : LogEqR Δ R i t₁ t₂ (μ A)) :
    LogEqR Δ R i (Term.recur A B s₁ t₁) (Term.recur A B s₂ t₂) B :=
  LogEqR.recur hB ht fun _ hj _ _ _ _ hΔ C => ⟨_, ⟨hj, C, hΔ⟩, LogEqR.recur_steps hR hA hB hR' ts hs⟩

-------------------------------------
-- Compatibility for `cons`        --
-------------------------------------

/-- **Compatibility for `cons`**, for any relation on substitutions. -/
theorem LogEqR.cons {Δ R i t₁ t₂ A} : (μ A).Closed → LogEqR Δ R i t₁ t₂ (A.sub (μ A)) →
    LogEqR Δ R i (Term.cons A t₁) (Term.cons A t₂) (μ A) := by
  intro hA ht
  intro j hj W hW hΔ γ₁ γ₂ C
  obtain ⟨u₁, u₂, W', R₁, R₂, X, V⟩ := (ht j hj W hW hΔ γ₁ γ₂ C).elim
  exact TRel.intro (v₁ := MVal.cons A u₁) (v₂ := MVal.cons A u₂) (.cons R₁) (.cons R₂) X
    (VRel.cons hA V)

/-- **Compatibility for `recur`**, for related substitutions of values. -/
theorem LogEq.recur {Δ Γ i s₁ s₂ t₁ t₂ A B} : (μ A).Closed → B.Closed → Ctx.Closed Γ →
    Typed₂ Δ (A.sub (μ A ⨂ B) :: Γ) s₁ s₂ B → LogEq Δ (A.sub (μ A ⨂ B) :: Γ) i s₁ s₂ B →
    LogEq Δ Γ i t₁ t₂ (μ A) → LogEq Δ Γ i (Term.recur A B s₁ t₁) (Term.recur A B s₂ t₂) B :=
  fun hA hB hΓ ts hs ht => LogEqR.recurL (CRel.laterRel hΓ) hA hB (fun C V => .cons V C) ts hs ht

end Equality
