import Rizzo.LogicalRelation.Fundamental

open Term
open MVal
open Typ
open List

/-
The semantic counterpart of the `recur` typing rule, via the functorial map `fmap`.
-/

------------------------------------------------------------------
-- Semantic environment entries (cap, pairE)                     --
------------------------------------------------------------------

/-- The entry interpreting `X` over `ρ`; `LRelOf.mu B ρ` is `cap (μ B) ρ` by `rfl`. -/
def LRelOf.cap (X : Typ) (ρ : LRelSubs) : LRelOf :=
  ⟨X.substAll ρ.types, VRel X ρ⟩

@[simp] lemma LRelOf.cap_type {X ρ} :
    (LRelOf.cap X ρ).type = X.substAll ρ.types := rfl

@[simp] lemma LRelOf.cap_rel {X ρ ε} {w : MVal} :
    (LRelOf.cap X ρ).rel ε w ↔ VRel X ρ ε w := Iff.rfl

lemma LRelOf.mu_eq_cap {B ρ} :
    LRelOf.mu B ρ = LRelOf.cap (μ B) ρ := rfl

/-- Pair entry: `pair a b` with the components in the component entries. -/
def LRelOf.pairE (e₁ e₂ : LRelOf) : LRelOf :=
  ⟨e₁.type ⨂ e₂.type,
   fun ε v => ∃ a b, v = MVal.pair a b ∧ e₁.rel ε a ∧ e₂.rel ε b⟩

@[simp] lemma LRelOf.pairE_type {e₁ e₂} :
    (LRelOf.pairE e₁ e₂).type = e₁.type ⨂ e₂.type := rfl

@[simp] lemma LRelOf.pairE_rel {e₁ e₂ ε} {v : MVal} :
    (LRelOf.pairE e₁ e₂).rel ε v ↔
      ∃ a b, v = MVal.pair a b ∧ e₁.rel ε a ∧ e₂.rel ε b := Iff.rfl

------------------------------------------------------------------
-- Good entries                                                  --
------------------------------------------------------------------

/-- Entry hygiene: the type is closed, the relation is Kripke-monotone,
and members are typed at the entry's type. -/
structure LRelOf.Good (s : LRelOf) : Prop where
  closed : s.type.Closed
  wf : LRelOf.Kripke s
  hasType : ∀ {ε : Env} {w : MVal}, s.rel ε w → ⊢{ε} w.val ⦂ s.type

/-- Cap entries over pointwise-Good environments are Good. -/
lemma LRelOf.Good.cap {Y : Typ} {σ : LRelSubs}
    (hY : Y.Wf σ.length) (hG : ∀ s ∈ σ, LRelOf.Good s) :
    LRelOf.Good (LRelOf.cap Y σ) where
  closed := Typ.substAll_Wf_closed (by simpa using hY) (fun C hC => by
    simp only [LRelSubs.types, List.mem_map] at hC
    obtain ⟨u, hu, rfl⟩ := hC
    exact (hG u hu).closed)
  wf := fun ε ε' v S R => by
    simp only [LRelOf.cap_rel] at R ⊢
    exact VRel.kripke (fun s hs => (hG s hs).wf) R S
  hasType := fun {ε w} R => by
    simp only [LRelOf.cap_rel] at R
    simp only [LRelOf.cap_type]
    exact VRel.HasType_open (fun s hs => (hG s hs).closed) hY R

/-- Conjunctive pair entries of Good entries are Good. -/
lemma LRelOf.Good.pairE {e₁ e₂}
    (h₁ : LRelOf.Good e₁) (h₂ : LRelOf.Good e₂) :
    LRelOf.Good (LRelOf.pairE e₁ e₂) where
  closed := Typ.Wf.prod h₁.closed h₂.closed
  wf := fun ε ε' v S R => by
    simp only [LRelOf.pairE_rel] at R ⊢
    obtain ⟨a, b, rfl, R₁, R₂⟩ := R
    exact ⟨a, b, rfl, h₁.wf ε ε' a S R₁, h₂.wf ε ε' b S R₂⟩
  hasType := fun {ε w} R => by
    simp only [LRelOf.pairE_rel] at R
    obtain ⟨a, b, rfl, R₁, R₂⟩ := R
    simp only [LRelOf.pairE_type]
    exact HasType.pair (h₁.hasType R₁) (h₂.hasType R₂)

-- `fmap` typed at the collapse of the open `funcsTo` type
lemma VRel.fmap_eval_typing {F : Typ} {Cs : List Typ} {ρ : LRelSubs} {ε} :
    F.Wf ρ.length → Cs.length = ρ.length → (∀ C ∈ Cs, C.Wf ρ.length) →
    ρ.Closed →
    ⊢{ε} Term.fmap F ρ.types (Cs.map (·.substAll ρ.types))
      ⦂ (Typ.funcsTo ((List.range ρ.length).map Typ.var) Cs (F ⟶ F.substAll Cs)).substAll ρ.types := by
  intro hFWf hlen hCc hρcl
  have htlen : (LRelSubs.types ρ).length = ρ.length := by simp [LRelSubs.types]
  have hρcm : ∀ C ∈ Cs.map (·.substAll ρ.types), C.Closed := by
    intro C hC; simp only [List.mem_map] at hC; obtain ⟨C', hC', rfl⟩ := hC
    exact Typ.substAll_Wf_closed (by rw [htlen]; exact hCc C' hC') hρcl.types
  have hfmap := HasType.fmap (H := ε.now.type) (Δ := ε.chans) (Γ := [])
    (A := F) (Cs := Cs.map (·.substAll ρ.types)) (Ss := LRelSubs.types ρ)
    (by rw [List.length_map, hlen]; exact hFWf) (by simp only [List.length_map, htlen, hlen])
    (fun S hS => hρcl.types S hS) hρcm
  have htgt : (Typ.funcsTo ((List.range ρ.length).map Typ.var) Cs (F ⟶ F.substAll Cs)).substAll ρ.types
      = Typ.funcsTo (LRelSubs.types ρ) (Cs.map (·.substAll ρ.types))
          (F.substAll (LRelSubs.types ρ) ⟶ F.substAll (Cs.map (·.substAll ρ.types))) := by
    rw [Typ.funcsTo_substAll]
    have hrv : ((List.range ρ.length).map Typ.var).map (·.substAll ρ.types) = LRelSubs.types ρ := by
      conv_lhs => rw [show ρ.length = (LRelSubs.types ρ).length from htlen.symm]
      exact rangeVar_map_substAll _
    rw [hrv]
    congr 1
    simp only [Typ.substAll]
    rw [Typ.substAll_substAll (by rw [hlen]; exact hFWf)]
  rw [htgt]; exact hfmap

/-! Fold/unfold for the canonical µ-environment (compositionality at `Δ = ρt = []`). -/

/-- Unfolding: the relation at an open type over the canonical
µ-environment coincides with the relation at the substituted type (the
`Δ = ρt = []` instance of compositionality). -/
lemma VRel.VRelMu_sub_iff :
    1 ⊢ A ⦂type → 1 ⊢ B ⦂type →
    (v ∈ V⟦B⟧ (LRelOf.mu A ρ0 :: ρ0) # ε ↔ v ∈ V⟦B.sub (μ A)⟧ ε) := by
  intro hA hB
  have h := VRel.internalize (C := B) (Y := μ A) (Δ := ρ0) (ρt := ρ0) (ε := ε) (v := v)
    (by simp) (by simp) (by simpa using Typ.Wf.mu hA) (by simpa using hB)
  rw [show ((List.range (ρ0 : LRelSubs).length).map Typ.var
        ++ Typ.shiftN (ρ0 : LRelSubs).length (μ A)
          :: (List.range' (ρ0 : LRelSubs).length (ρ0 : LRelSubs).length).map Typ.var)
        = [μ A] from by simp,
      Typ.substAll_singleton hB] at h
  exact h.symm

lemma VRel.VRelMu_sub :
    1 ⊢ A ⦂type → 1 ⊢ B ⦂type →
    v ∈ V⟦B⟧ (LRelOf.mu A ρ0 :: ρ0) # ε → v ∈ V⟦B.sub (μ A)⟧ ε :=
  fun hA hB => (VRel.VRelMu_sub_iff hA hB).mp

/-- Folding: from the relation at the unfolded type to the one at `μ A`. -/
lemma VRel.sub_mu : 1 ⊢ A ⦂type → v ∈ V⟦A.sub (μ A)⟧ ε → cons A v ∈ V⟦μ A⟧ ε := by
  intro hA V
  have hin : v ∈ V⟦A⟧ (LRelOf.mu A ρ0 :: ρ0) # ε :=
    (VRel.VRelMu_sub_iff hA hA).mpr V
  show MVal.cons A v ∈ V⟦μ A⟧ ε
  rw [VRel.mu_unfold (by simpa using hA) LRelSubs.Kripke.nil]
  exact ⟨v, by rw [show A.substAll (Typ.var 0 :: (LRelSubs.types ρ0).map (Typ.shift 0)) = A from
    Typ.substAll_var0], hin⟩

/-- A `recur` can be discharged at the value its scrutinee evaluates to. -/
lemma TRel.recur_val {s : Term} {t} : (t, ε1)⇓(v, ε2) →
    Term.recur A B s v ∈ T⟦B⟧ε2 → Term.recur A B s t ∈ T⟦B⟧ε1 := by
  intro R1 Vr
  obtain ⟨w, ε3, R2, Vw⟩ := Vr.elim
  cases R2
  case value IV =>
    exfalso
    cases IV
  case recur u _ _ _ Rf Rv Rs =>
    obtain ⟨hv, rfl⟩ := Eval.IsValue_rfl v.prop Rv
    obtain rfl : v = MVal.cons A u := Subtype.ext hv.symm
    exact TRel.intro (Eval.recur R1 Rf Rs) Vw
----------------------------------------------------------------------
-- Lemma A: the capped N-ary fmap lemma                              --
----------------------------------------------------------------------

/-- `f` sends `s` into `s'` from `ε` on. -/
def LRelOf.Maps (ε : Env) (s s' : LRelOf) (f : MVal) : Prop :=
  ∀ ⦃ε' : Env⦄ ⦃a : MVal⦄, ε.le ε' → s.rel ε' a →
    ∃ (w : MVal) (ε'' : Env), (f.val.app a.val, ε') ⇓ (w, ε'') ∧ s'.rel ε'' w

lemma LRelOf.Maps.mono {ε ε' s s' f} : LRelOf.Maps ε s s' f → ε.le ε' → LRelOf.Maps ε' s s' f :=
  fun h S _ _ S' R => h (S.trans S') R

/-- The setting of `VRel.fmap_mapped`: environments `σ`, `σ'` of Good entries that agree
from `d` on, and the types `Ss[j] ⟶ Cs[j]` of the functions `fmap` is applied to, which
at the first `d` positions, the mapped ones, are those of the entries. -/
structure LRelSubs.FmapCtx (d : Nat) (σ σ' : LRelSubs) (Ss Cs : List Typ) : Prop where
  good : ∀ s ∈ σ, LRelOf.Good s
  good' : ∀ s ∈ σ', LRelOf.Good s
  hd : d ≤ σ.length
  len' : σ'.length = σ.length
  len : Ss.length = Cs.length
  hdC : d ≤ Cs.length
  closedS : ∀ S ∈ Ss, S.Closed
  closedC : ∀ C ∈ Cs, C.Closed
  typeS : ∀ j, j < d → Ss[j]? = (σ[j]?).map LRelOf.type
  typeC : ∀ j, j < d → Cs[j]? = (σ'[j]?).map LRelOf.type
  frozen : σ.drop d = σ'.drop d

/-- The functions `fmap` is applied to, from `ε` on: typed at `Ss[j] ⟶ Cs[j]`, and at the
mapped positions sending `σ[j]` into `σ'[j]`. -/
structure LRelSubs.FmapFns (d : Nat) (σ σ' : LRelSubs) (Ss Cs : List Typ) (ε : Env)
    (fns : List MVal) : Prop where
  len : fns.length = Cs.length
  typed : ∀ j (hjS : j < Ss.length) (hjC : j < Cs.length) (hjf : j < fns.length),
    ⊢{ε} (fns[j]'hjf).val ⦂ Ss[j]'hjS ⟶ Cs[j]'hjC
  mapped : ∀ j, j < d → ∀ s s' f, σ[j]? = some s → σ'[j]? = some s' → fns[j]? = some f →
    LRelOf.Maps ε s s' f

/-- The first `d` types of a list that agrees on them with the types of an environment. -/
private lemma LRelSubs.take_types {L : List Typ} {ρ : LRelSubs} {d} :
    (∀ j, j < d → L[j]? = (ρ[j]?).map LRelOf.type) → L.take d = LRelSubs.types (ρ.take d) := by
  intro h
  apply List.ext_getElem?
  intro j
  rw [LRelSubs.types, List.getElem?_map, List.getElem?_take, List.getElem?_take]
  by_cases hj : j < d
  · rw [ite_eq_left hj, ite_eq_left hj, h j hj]
  · rw [ite_eq_right hj, ite_eq_right hj]
    rfl

namespace LRelSubs.FmapCtx

variable {d : Nat} {σ σ' : LRelSubs} {Ss Cs : List Typ}

/-- No mapped position. -/
lemma nil {ρ : LRelSubs} : (∀ s ∈ ρ, LRelOf.Good s) → FmapCtx 0 ρ ρ [] [] := fun h =>
  { good := h
    good' := h
    hd := Nat.zero_le _
    len' := rfl
    len := rfl
    hdC := Nat.zero_le _
    closedS := fun _ h => absurd h List.not_mem_nil
    closedC := fun _ h => absurd h List.not_mem_nil
    typeS := fun _ h => absurd h (Nat.not_lt_zero _)
    typeC := fun _ h => absurd h (Nat.not_lt_zero _)
    frozen := rfl }

/-- One more mapped position, in front. -/
lemma cons {e e' : LRelOf} {S C : Typ} : FmapCtx d σ σ' Ss Cs → e.Good → e'.Good →
    e.type = S → e'.type = C → FmapCtx (d + 1) (e :: σ) (e' :: σ') (S :: Ss) (C :: Cs) :=
  fun c he he' hS hC =>
  { good := fun s hs => by
      headTail hs
      · exact he
      · exact c.good s hs
    good' := fun s hs => by
      headTail hs
      · exact he'
      · exact c.good' s hs
    hd := by simp only [List.length_cons]; have := c.hd; omega
    len' := by simp [c.len']
    len := by simp [c.len]
    hdC := by simp only [List.length_cons]; have := c.hdC; omega
    closedS := fun T hT => by
      headTail hT
      · exact hS ▸ he.closed
      · exact c.closedS T hT
    closedC := fun T hT => by
      headTail hT
      · exact hC ▸ he'.closed
      · exact c.closedC T hT
    typeS := fun j hj => by
      cases j with
      | zero => simp [hS]
      | succ k => simpa using c.typeS k (by omega)
    typeC := fun j hj => by
      cases j with
      | zero => simp [hC]
      | succ k => simpa using c.typeC k (by omega)
    frozen := c.frozen }

variable (c : FmapCtx d σ σ' Ss Cs)
include c

lemma closed : σ.Closed := fun s hs => (c.good s hs).closed

lemma closed' : σ'.Closed := fun s hs => (c.good' s hs).closed

lemma kripke : σ.Kripke := fun s hs => (c.good s hs).wf

lemma kripke' : σ'.Kripke := fun s hs => (c.good' s hs).wf

lemma closed_frozen : ∀ T ∈ LRelSubs.types (σ.drop d), T.Closed := fun T hT => by
  rw [LRelSubs.types, List.map_drop] at hT
  exact c.closed.types T (List.mem_of_mem_drop hT)

lemma wf_frozen {C : Typ} : C.Wf σ.length → C.Wf (d + (LRelSubs.types (σ.drop d)).length) := by
  intro hC
  rw [LRelSubs.types_length, List.length_drop, Nat.add_sub_cancel' c.hd]; exact hC

/-- The frozen functor with a list of types substituted that agrees on the mapped
positions with the types of an environment `ρ` with `σ`'s frozen entries: the type
over `ρ`. -/
lemma freeze_substAll {C : Typ} {L : List Typ} {ρ : LRelSubs} : C.Wf σ.length →
    d ≤ L.length → (∀ j, j < d → L[j]? = (ρ[j]?).map LRelOf.type) → σ.drop d = ρ.drop d →
    (C.freeze d (LRelSubs.types (σ.drop d))).substAll L = C.substAll ρ.types := by
  intro hC hdL hL hρ
  rw [Typ.freeze_substAll (c.wf_frozen hC) c.closed_frozen hdL, LRelSubs.take_types hL, hρ,
    ← LRelSubs.types_append, List.take_append_drop]

/-- …and so with one more mapped position in front. -/
lemma freeze_succ_substAll {C : Typ} {L : List Typ} {ρ : LRelSubs} {X : Typ} :
    C.Wf (σ.length + 1) → d ≤ L.length → (∀ j, j < d → L[j]? = (ρ[j]?).map LRelOf.type) →
    σ.drop d = ρ.drop d →
    (C.freeze (d + 1) (LRelSubs.types (σ.drop d))).substAll (X :: L) =
      C.substAll (X :: ρ.types) := by
  intro hC hdL hL hρ
  have hC' : C.Wf (d + 1 + (LRelSubs.types (σ.drop d)).length) := by
    rw [LRelSubs.types_length, List.length_drop, Nat.add_right_comm, Nat.add_sub_cancel' c.hd]
    exact hC
  rw [Typ.freeze_substAll hC' c.closed_frozen (by simp only [List.length_cons]; omega),
    List.take_succ_cons, List.cons_append, LRelSubs.take_types hL, hρ, ← LRelSubs.types_append,
    List.take_append_drop]

/-- The frozen functor, with the sources substituted, is the type of the values over
the source environment… -/
lemma typeS' {C : Typ} : C.Wf σ.length →
    (C.freeze d (LRelSubs.types (σ.drop d))).substAll Ss = C.substAll σ.types :=
  fun hC => c.freeze_substAll hC (c.len ▸ c.hdC) c.typeS rfl

/-- …and with the targets, the type of those over the target one. -/
lemma typeC' {C : Typ} : C.Wf σ.length →
    (C.freeze d (LRelSubs.types (σ.drop d))).substAll Cs = C.substAll σ'.types :=
  fun hC => c.freeze_substAll hC c.hdC c.typeC c.frozen

lemma wf_freeze {C : Typ} : C.Wf σ.length →
    (C.freeze d (LRelSubs.types (σ.drop d))).Wf Cs.length :=
  fun hC => (Typ.freeze_wf (c.wf_frozen hC) c.closed_frozen).mono c.hdC

/-- The functor of the `recur` that `fmap` runs at a μ-type over `σ`: the body over the
source environment… -/
lemma muBody_S {C : Typ} : C.Wf (σ.length + 1) →
    (C.freeze (d + 1) (LRelSubs.types (σ.drop d))).muBody Ss = C.muBody σ.types := by
  intro hC
  simp only [Typ.muBody]
  rw [Typ.map_shift_of_closed c.closedS, c.freeze_succ_substAll hC (c.len ▸ c.hdC) c.typeS rfl,
    Typ.map_shift_of_closed c.closed.types]

/-- …and the annotation it puts on its results: the body over the target one. -/
lemma muBody_C {C : Typ} : C.Wf (σ.length + 1) →
    (C.freeze (d + 1) (LRelSubs.types (σ.drop d))).muBody Cs = C.muBody σ'.types := by
  intro hC
  simp only [Typ.muBody]
  rw [Typ.map_shift_of_closed c.closedC, c.freeze_succ_substAll hC c.hdC c.typeC c.frozen,
    Typ.map_shift_of_closed c.closed'.types]

/-- `fmap` of the frozen functor, applied to the functions, maps the values over `σ` to
those over `σ'`. -/
lemma apps_typed {C : Typ} {ε} {fns : List MVal} : C.Wf σ.length →
    FmapFns d σ σ' Ss Cs ε fns →
    ⊢{ε} (Term.fmap (C.freeze d (LRelSubs.types (σ.drop d))) Ss Cs).apps (fns.map Subtype.val)
      ⦂ C.substAll σ.types ⟶ C.substAll σ'.types := by
  intro hC F
  rw [← c.typeS' hC, ← c.typeC' hC]
  exact HasType.apps (HasType.fmap (c.wf_freeze hC) c.len c.closedS c.closedC) c.len
    (by simpa using F.len) fun j hjS hjC hjf => by
      rw [List.getElem_map]
      exact F.typed j hjS hjC (by simpa using hjf)

end LRelSubs.FmapCtx

namespace LRelSubs.FmapFns

variable {d : Nat} {σ σ' : LRelSubs} {Ss Cs : List Typ} {ε : Env} {fns : List MVal}

lemma mono {ε'} : FmapFns d σ σ' Ss Cs ε fns → ε.le ε' → FmapFns d σ σ' Ss Cs ε' fns :=
  fun F h => ⟨F.len, fun j hjS hjC hjf => (F.typed j hjS hjC hjf).le' h,
    fun j hj s s' f hs hs' hf => (F.mapped j hj s s' f hs hs' hf).mono h⟩

lemma closed : FmapFns d σ σ' Ss Cs ε fns → Ss.length = Cs.length →
    ∀ fn ∈ fns, ∀ (γ : Subs) (k : Nat), fn.val.subs γ k = fn.val := by
  intro F hl fn hfn γ k
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hfn
  exact HasType.closed (F.typed j (by have := F.len; omega) (by have := F.len; omega) hj)

lemma map_subs : FmapFns d σ σ' Ss Cs ε fns → Ss.length = Cs.length → ∀ (γ : Subs) (k : Nat),
    (fns.map Subtype.val).map (·.subs γ k) = fns.map Subtype.val := by
  intro F hl γ k
  rw [List.map_map]
  exact List.map_congr_left fun fn hfn => F.closed hl fn hfn γ k

lemma nil {ρ ρ' : LRelSubs} : FmapFns 0 ρ ρ' [] [] ε [] :=
  ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩

/-- One more function, in front, at one more mapped position. -/
lemma cons {e e' : LRelOf} {S C : Typ} {f : MVal} : ⊢{ε} f.val ⦂ S ⟶ C → LRelOf.Maps ε e e' f →
    FmapFns d σ σ' Ss Cs ε fns →
    FmapFns (d + 1) (e :: σ) (e' :: σ') (S :: Ss) (C :: Cs) ε (f :: fns) := fun T M F =>
  { len := by simp [F.len]
    typed := fun
      | 0, _, _, _ => T
      | k + 1, hS, hC, hf => F.typed k (Nat.lt_of_succ_lt_succ hS) (Nat.lt_of_succ_lt_succ hC)
          (Nat.lt_of_succ_lt_succ hf)
    mapped := fun j hj s s' g hs hs' hg => by
      cases j with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hs hs' hg
          subst hs hs' hg
          exact M
      | succ k => exact F.mapped k (by omega) s s' g hs hs' hg }

end LRelSubs.FmapFns

/-- **The `fmap` lemma** for `C`: `fmap` of `C` with its frozen positions replaced by
their closed types (`Typ.freeze`), applied to functions as in `FmapFns`, sends `V⟦C⟧σ`
into `T⟦C⟧σ'`. Stated for `fmap`'s body with the value and the functions substituted. -/
def VRel.FmapOK (C : Typ) : Prop :=
  ∀ ⦃d : Nat⦄ ⦃σ σ' : LRelSubs⦄ ⦃Ss Cs : List Typ⦄ ⦃ε : Env⦄ ⦃fns : List MVal⦄ ⦃body : Term⦄
    ⦃x : MVal⦄, LRelSubs.FmapCtx d σ σ' Ss Cs → C.Wf σ.length →
    LRelSubs.FmapFns d σ σ' Ss Cs ε fns →
    Term.fmap (C.freeze d (LRelSubs.types (σ.drop d))) Ss Cs = Term.nlam Cs.length (Term.lam body) →
    x ∈ V⟦C⟧σ#ε → body.subs (x.val :: fns.reverse.map Subtype.val) 0 ∈ T⟦C⟧σ'#ε

/-- The closed case of the `fmap` lemma: `fmap` is the identity, and only frozen
positions occur, where the environments agree. -/
lemma VRel.fmap_mapped_closed {C : Typ} {d} {σ σ' : LRelSubs} {Ss Cs : List Typ} {ε}
    {fns : List MVal} {x : MVal} {body} : LRelSubs.FmapCtx d σ σ' Ss Cs →
    (C.freeze d (LRelSubs.types (σ.drop d))).Closed → C.Wf σ.length →
    Term.fmap (C.freeze d (LRelSubs.types (σ.drop d))) Ss Cs = Term.nlam Cs.length (Term.lam body) →
    x ∈ V⟦C⟧σ#ε → body.subs (x.val :: fns.reverse.map Subtype.val) 0 ∈ T⟦C⟧σ'#ε := by
  intro c hcl hC hbody Vx
  obtain rfl := Term.fmap_closed_body hcl hbody
  rw [Term.subs_var0]
  refine TRel.intro (Eval.value x.2) (VRel.mono_env_occurs ⟨c.len'.symm, ?_⟩ hC Vx)
  intro k s s' hk hs hs'
  have hdk : d ≤ k := Nat.le_of_not_lt fun h => Typ.not_occurs_of_closed hcl h hk
  have h := congrArg (·[k - d]?) c.frozen
  simp only [List.getElem?_drop, Nat.add_sub_cancel' hdk, hs, hs', Option.some.injEq] at h
  subst h
  exact ⟨rfl, fun _ _ h => h⟩

/-- A functor closed wherever it is well formed. -/
lemma VRel.FmapOK.closed {C : Typ} : (∀ {n}, C.Wf n → C.Closed) → VRel.FmapOK C := by
  intro h d σ σ' Ss Cs ε fns body x c hC _ hbody Vx
  exact VRel.fmap_mapped_closed c ((Typ.freeze_closed (h hC)).symm ▸ h hC) hC hbody Vx

/-- **A μ-type.** `fmap` is a `recur` whose step maps the body by `fmap`, with `pr2` at
the μ's variable; by Park induction over `V⟦μ C0⟧σ`. -/
lemma VRel.fmap_mapped_mu {C0} : VRel.FmapOK C0 → VRel.FmapOK (μ C0) := by
  intro ih d σ σ' Ss Cs ε fns body x c hC F hbody Vx
  by_cases hcl : ((μ C0).freeze d (LRelSubs.types (σ.drop d))).Closed
  · exact VRel.fmap_mapped_closed c hcl hC hbody Vx
  have WF : C0.Wf (σ.length + 1) := hC.mu_body
  have WF' : C0.Wf (σ'.length + 1) := c.len' ▸ WF
  -- the body: a `recur` whose step is `cons A' (g x₀)`
  rw [Typ.freeze_mu c.closed_frozen] at hbody hcl
  rw [Term.fmap_mu hcl, c.muBody_S WF, c.muBody_C WF, Typ.map_shift_of_closed c.closedS,
    Typ.map_shift_of_closed c.closedC] at hbody
  obtain rfl := Term.nlam_lam_inj hbody.symm
  simp only [Term.subs, Term.subs_apps, List.map_cons, Term.fmap_subs,
    Term.fmap_fns_subs1 F.len, Nat.reduceLT, Nat.reduceSub, Nat.reduceAdd, reduceDIte,
    List.get_eq_getElem, List.getElem_cons_zero]
  set A := C0.muBody σ.types with hA
  set A' := C0.muBody σ'.types with hA'
  set pr2 : MVal := ⟨(Term.var 0).pr2.lam, IsMValue.lam⟩
  set g := (Term.fmap (C0.freeze (d + 1) (LRelSubs.types (σ.drop d))) ((μ A ⨂ μ A') :: Ss)
    (μ A' :: Cs)).apps ((Term.var 0).pr2.lam :: fns.map Subtype.val)
  set stp := Term.cons A' (g.app (Term.var 0))
  have hAcl : (μ A).Closed := Typ.substAll_Wf_closed (A := μ C0) (by simpa using hC) c.closed.types
  have hA'cl : (μ A').Closed :=
    Typ.substAll_Wf_closed (A := μ C0) (by simpa [c.len'] using hC) c.closed'.types
  -- the Park predicate, and the meet entry for the μ's variable
  set X : LRel := fun ε₂ v => ∀ ε₃, ε₂.le ε₃ → ε.le ε₃ →
    Term.recur A (μ A') stp v.val ∈ T⟦μ C0⟧σ'#ε₃
  have hXwf : LRel.Kripke X := fun _ _ _ S hv ε₃ S23 Sε₃ => hv ε₃ (S.trans S23) Sε₃
  set eP : LRelOf := ⟨(μ C0).substAll σ.types,
    fun ε₂ w => LRel.lfp (VRel.muOper C0 σ) ε₂ w ∧ X ε₂ w⟩
  have hGeP : eP.Good := by
    refine ⟨hAcl, fun _ _ _ S hv => ⟨LRel.lfp.kripke _ _ _ S hv.1, hXwf _ _ _ S hv.2⟩,
      fun hw => ?_⟩
    have h1 := hw.1
    rw [← VRel.mu_def] at h1
    exact VRel.HasType_open c.closed hC h1
  have hGT : (LRelOf.mu C0 σ').Good := by
    rw [LRelOf.mu_eq_cap]
    exact LRelOf.Good.cap (c.len' ▸ hC) c.good'
  have hGP := hGeP.pairE hGT
  -- the contexts of the recursive call and of the step
  have cs : LRelSubs.FmapCtx 1 (eP :: σ) (LRelOf.pairE eP (LRelOf.mu C0 σ') :: σ)
      [μ A] [μ A ⨂ μ A'] := (LRelSubs.FmapCtx.nil c.good).cons hGeP hGP rfl rfl
  have cl : LRelSubs.FmapCtx (d + 1) (LRelOf.pairE eP (LRelOf.mu C0 σ') :: σ)
      (LRelOf.mu C0 σ' :: σ') ((μ A ⨂ μ A') :: Ss) (μ A' :: Cs) := c.cons hGP hGT rfl rfl
  -- the step's functions: `pr2` in front of `fns`
  have FL : ∀ {ε₁}, ε.le ε₁ → LRelSubs.FmapFns (d + 1)
      (LRelOf.pairE eP (LRelOf.mu C0 σ') :: σ) (LRelOf.mu C0 σ' :: σ')
      ((μ A ⨂ μ A') :: Ss) (μ A' :: Cs) ε₁ (pr2 :: fns) := by
    intro ε₁ S
    refine (F.mono S).cons (HasType.lam (Typ.Wf.prod hAcl hA'cl) (HasType.pr2 (HasType.var rfl)))
      fun ε₂ p _ Rp => ?_
    obtain ⟨a1, a2, rfl, -, Ra2⟩ := Rp
    exact ⟨a2, ε₂, Eval.app (Eval.value IsMValue.lam) (Eval.value (MVal.pair a1 a2).2)
      (Eval.pr2 (Eval.value (MVal.pair a1 a2).2)), Ra2⟩
  have Tg : ⊢{ε} g ⦂ A.sub (μ A ⨂ μ A') ⟶ A'.sub (μ A') := by
    rw [hA, hA', Typ.muBody_sub (by simpa using WF) c.closed.types,
      Typ.muBody_sub (by simpa using WF') c.closed'.types]
    exact cl.apps_typed WF (FL (Env.refl ε))
  have hgcl : ∀ γ k, g.subs γ k = g := fun _ _ => HasType.closed Tg
  have Tstp : ∀ {ε₁}, ε.le ε₁ → [A.sub (μ A ⨂ μ A')] ⊢{ε₁} stp ⦂ μ A' := fun S =>
    HasType.cons hA'cl (HasType.app' (HasType.var rfl) (HasType.weaken_closed (Tg.le' S)))
  -- the recursive call's function: pair with the `recur`
  set pf : MVal := ⟨Term.lam (Term.pair (Term.var 0) (Term.recur A (μ A') stp (Term.var 0))),
    IsMValue.lam⟩
  have Fs : ∀ {ε₁}, ε.le ε₁ → LRelSubs.FmapFns 1 (eP :: σ)
      (LRelOf.pairE eP (LRelOf.mu C0 σ') :: σ) [μ A] [μ A ⨂ μ A'] ε₁ [pf] := by
    intro ε₁ S
    refine LRelSubs.FmapFns.nil.cons (HasType.lam hAcl (HasType.pair (HasType.var rfl)
      (HasType.recur hAcl hA'cl (HasType.weaken (Γ' := [μ A]) (Tstp S)) (HasType.var rfl))))
      fun εa a Sa Ra => ?_
    obtain ⟨b, εb, Rb, Vb⟩ := (Ra.2 εa (Env.refl εa) (S.trans Sa)).elim
    refine ⟨MVal.pair a b, εb, Eval.app (Eval.value IsMValue.lam) (Eval.value a.2) ?_,
      LRelOf.pairE_rel.mpr ⟨a, b, rfl, hGeP.wf εa εb a Rb.incr Ra, Vb⟩⟩
    have h : (Term.pair (Term.var 0) (Term.recur A (μ A') stp (Term.var 0))).sub a.val
        = Term.pair a.val (Term.recur A (μ A') stp a.val) := by
      simp only [Term.sub, Term.subs]
      rw [HasType.closed' (Tstp (Env.refl ε)) (by simp)]
      simp
    rw [h]
    exact Eval.pair (Eval.value a.2) Rb
  -- the key: every fixed-point member satisfies the predicate
  have key : ∀ {ε₂ : Env} {v : MVal}, VRel (μ C0) σ ε₂ v → X ε₂ v := by
    intro ε₂ v hv
    rw [VRel.mu_def] at hv
    refine LRel.lfp.strong_induction (VRel.muOper_mono WF) hXwf ?_ ε₂ v hv
    intro ε₂' a ha
    obtain ⟨u, rfl, Hu⟩ := ha
    intro ε₄ S24 Sε₄
    -- the recursive call: `ih` at `d = 1`, into the pair entry
    obtain ⟨bf, hbf⟩ := Term.fmap_nlam A [μ A] [μ A ⨂ μ A']
    have hbf' : Term.fmap (C0.freeze 1 (LRelSubs.types σ)) [μ A] [μ A ⨂ μ A']
        = Term.nlam 1 (Term.lam bf) := by
      rw [Typ.freeze_one c.closed.types]
      exact hbf
    have hstep := ih cs WF (Fs Sε₄) hbf' (VRel.kripke cs.kripke Hu S24)
    obtain ⟨w, εw, R2, Hw⟩ :=
      (TRel.fmap_apps_app hbf rfl ((Fs Sε₄).closed rfl) (Eval.value u.2) hstep).elim
    -- the step: `ih` at `d + 1`, with `pr2` in front
    obtain ⟨bL, hbL⟩ := Term.fmap_nlam (C0.freeze (d + 1) (LRelSubs.types (σ.drop d)))
      ((μ A ⨂ μ A') :: Ss) (μ A' :: Cs)
    have FLw := FL (Sε₄.trans R2.incr)
    obtain ⟨y, εy, R3, Hy⟩ := (TRel.fmap_apps_app hbL FLw.len (FLw.closed cl.len)
      (Eval.value w.2) (ih cl WF FLw hbL Hw)).elim
    have R3' : (stp.sub w.val, εw) ⇓ (MVal.cons A' y, εy) := by
      rw [show stp.sub w.val = Term.cons A' (g.app w.val) by
        simp [stp, Term.sub, Term.subs, hgcl]]
      exact Eval.cons R3
    refine TRel.intro (Eval.recur (Eval.value (MVal.cons A u).2) R2 R3') ?_
    rw [VRel.mu_unfold WF' c.kripke']
    exact ⟨y, rfl, Hy⟩
  exact key Vx ε (Env.refl ε) (Env.refl ε)

/-- N-ary `fmap` respects the relation: the first `d` variables are mapped (`fns[j]`
sends `σ[j]` into `σ'[j]`), the rest frozen (`σ` and `σ'` agree there). -/
lemma VRel.fmap_mapped : ∀ {C : Typ}, VRel.FmapOK C := by
  intro C
  induction C with
  | unit => exact .closed fun _ => .unit
  | delayA _ _ | delayE _ _ | chan _ _ =>
      exact .closed fun h => by cases h; constructor; assumption
  | mu C0 ih => exact VRel.fmap_mapped_mu ih
  | arr A1 A2 _ ih2 =>
      -- post-composition: `λv. (fmap A2' fns…) (x v)`
      intro d σ σ' Ss Cs ε fns body x c hC F hbody Vx
      by_cases hcl : ((A1 ⟶ A2).freeze d (LRelSubs.types (σ.drop d))).Closed
      · exact VRel.fmap_mapped_closed c hcl hC hbody Vx
      cases hC with | arr WF1 WF2 =>
      rw [Typ.freeze_arr] at hbody hcl
      rw [Term.fmap_arr hcl] at hbody
      obtain rfl := Term.nlam_lam_inj hbody.symm
      vrel at Vx
      obtain ⟨Tx, t, hxt, harr⟩ := Vx
      have hxval : x.val = Term.lam t := congrArg Subtype.val hxt
      have Tx' : ⊢{ε} x.val ⦂ A1 ⟶ A2.substAll σ.types := by
        simpa only [Typ.substAll, Typ.substAll_closed WF1] using Tx
      have hxcl : ∀ (γ : Subs) (k : Nat), x.val.subs γ k = x.val :=
        fun _ _ => HasType.closed Tx'
      -- compute the substituted body
      simp only [Term.subs, Nat.zero_add, Term.subs_apps, Term.fmap_subs,
        Term.fmap_fns_subs1 F.len, List.get_eq_getElem]
      simp only [dite_eq_right (Nat.lt_irrefl 1),
        dite_eq_left (show 1 - 1 < (x.val :: fns.reverse.map Subtype.val).length by simp),
        dite_eq_left (Nat.zero_lt_one), Nat.sub_self, List.getElem_cons_zero]
      obtain ⟨body2, hbody2⟩ := Term.fmap_nlam (A2.freeze d (LRelSubs.types (σ.drop d))) Ss Cs
      refine TRel.intro (Eval.value IsMValue.lam) ?_
      vrel
      refine ⟨?_, _, rfl, ?_⟩
      · -- typing
        rw [Typ.substAll, Typ.substAll_closed WF1]
        refine HasType.lam WF1 (HasType.app' ?_ (HasType.weaken_closed (c.apps_typed WF2 F)))
        exact HasType.app' (HasType.var rfl) (HasType.weaken_closed Tx')
      · -- Kripke clause
        intro ε'' S v1 V1
        obtain ⟨y, εy, Ry, Vy⟩ := (harr ε'' S v1 (VRel.type_closed WF1 V1)).elim
        have Rxy : (x.val.app v1.val, ε'') ⇓ (y, εy) := by
          rw [hxval]
          exact Eval.app (Eval.value IsMValue.lam) (Eval.value v1.2) Ry
        have hcomp := TRel.fmap_apps_app hbody2 F.len (F.closed c.len) Rxy
          (ih2 c WF2 (F.mono (S.trans Ry.incr)) hbody2 Vy)
        simp only [Term.sub, Term.subs, Term.subs_apps, Term.fmap_subs, F.map_subs c.len, hxcl,
          dite_eq_right (Nat.lt_irrefl 0),
          dite_eq_left (show 0 - 0 < [v1.val].length by simp),
          Nat.sub_self, List.get_eq_getElem, List.getElem_cons_zero]
        exact hcomp
  | prod C1 C2 ih1 ih2 =>
      intro d σ σ' Ss Cs ε fns body x c hC F hbody Vx
      by_cases hcl : ((C1 ⨂ C2).freeze d (LRelSubs.types (σ.drop d))).Closed
      · exact VRel.fmap_mapped_closed c hcl hC hbody Vx
      cases hC with | prod WF1 WF2 =>
      rw [Typ.freeze_prod] at hbody hcl
      rw [Term.fmap_prod hcl] at hbody
      obtain rfl := Term.nlam_lam_inj hbody.symm
      vrel at Vx
      obtain ⟨v1, v2, rfl, cv1, cv2⟩ := Vx
      simp only [Term.subs, Term.subs_apps, Term.fmap_subs, Term.fmap_fns_subs0 F.len]
      obtain ⟨body1, hbody1⟩ := Term.fmap_nlam (C1.freeze d (LRelSubs.types (σ.drop d))) Ss Cs
      obtain ⟨body2, hbody2⟩ := Term.fmap_nlam (C2.freeze d (LRelSubs.types (σ.drop d))) Ss Cs
      refine TRel.pair c.kripke' (fun S => ?_) (fun S => ?_) (Env.refl ε)
      · exact TRel.fmap_apps_app hbody1 F.len (F.closed c.len)
          (Eval.pr1 (Eval.value (MVal.pair v1 v2).2))
          (ih1 c WF1 (F.mono S) hbody1 (VRel.kripke c.kripke cv1 S))
      · exact TRel.fmap_apps_app hbody2 F.len (F.closed c.len)
          (Eval.pr2 (Eval.value (MVal.pair v1 v2).2))
          (ih2 c WF2 (F.mono S) hbody2 (VRel.kripke c.kripke cv2 S))
  | sum C1 C2 ih1 ih2 =>
      intro d σ σ' Ss Cs ε fns body x c hC F hbody Vx
      by_cases hcl : ((C1 ⨁ C2).freeze d (LRelSubs.types (σ.drop d))).Closed
      · exact VRel.fmap_mapped_closed c hcl hC hbody Vx
      cases hC with | sum WF1 WF2 =>
      rw [Typ.freeze_sum] at hbody hcl
      rw [Term.fmap_sum hcl] at hbody
      obtain rfl := Term.nlam_lam_inj hbody.symm
      obtain ⟨body1, hbody1⟩ := Term.fmap_nlam (C1.freeze d (LRelSubs.types (σ.drop d))) Ss Cs
      obtain ⟨body2, hbody2⟩ := Term.fmap_nlam (C2.freeze d (LRelSubs.types (σ.drop d))) Ss Cs
      simp only [Term.subs, Nat.zero_add, Term.subs_apps, Term.fmap_subs, Term.fmap_fns_subs1 F.len]
      vrel at Vx
      rcases Vx with ⟨v1, rfl, cv1⟩ | ⟨v2, rfl, cv2⟩
      · have hin1 : Term.in1 ((Term.apps (Term.fmap (C1.freeze d (LRelSubs.types (σ.drop d)))
              Ss Cs) (fns.map Subtype.val)).app v1.val) ∈ T⟦C1 ⨁ C2⟧σ'#ε :=
          TRel.fromTRel' (TRel.in1 fun S =>
            TRel.fmap_apps_app hbody1 F.len (F.closed c.len) (Eval.value v1.2)
              (ih1 c WF1 (F.mono S) hbody1 (VRel.kripke c.kripke cv1 S)))
        obtain ⟨u, εu, Ru, Vu⟩ := hin1.elim
        refine TRel.intro (Eval.case1 (Eval.value (MVal.in1 v1).2) ?_) Vu
        simpa only [Term.sub, Term.subs, Term.subs_apps, Term.fmap_subs, F.map_subs c.len,
          Term.subs_var0, Nat.zero_lt_one, dite_true] using Ru
      · have hin2 : Term.in2 ((Term.apps (Term.fmap (C2.freeze d (LRelSubs.types (σ.drop d)))
              Ss Cs) (fns.map Subtype.val)).app v2.val) ∈ T⟦C1 ⨁ C2⟧σ'#ε :=
          TRel.fromTRel' (TRel.in2 fun S =>
            TRel.fmap_apps_app hbody2 F.len (F.closed c.len) (Eval.value v2.2)
              (ih2 c WF2 (F.mono S) hbody2 (VRel.kripke c.kripke cv2 S)))
        obtain ⟨u, εu, Ru, Vu⟩ := hin2.elim
        refine TRel.intro (Eval.case2 (Eval.value (MVal.in2 v2).2) ?_) Vu
        simpa only [Term.sub, Term.subs, Term.subs_apps, Term.fmap_subs, F.map_subs c.len,
          Term.subs_var0, Nat.zero_lt_one, dite_true] using Ru
  | sig B0 ih =>
      intro d σ σ' Ss Cs ε fns body x c hC F hbody Vx
      by_cases hcl : ((Typ.sig B0).freeze d (LRelSubs.types (σ.drop d))).Closed
      · exact VRel.fmap_mapped_closed c hcl hC hbody Vx
      cases hC with | sig WF =>
      rw [Typ.freeze_sig] at hbody hcl
      rw [Term.fmap_sig hcl] at hbody
      obtain rfl := Term.nlam_lam_inj hbody.symm
      simp only [Term.smap_subs, Term.subs_apps, Term.fmap_subs,
        Term.fmap_fns_subs0 F.len, Term.subs]
      obtain ⟨gbody, hgbody⟩ := Term.fmap_nlam (B0.freeze d (LRelSubs.types (σ.drop d))) Ss Cs
      rw [c.typeC' WF]
      have Tmfv : ⊢{ε} Term.lam (gbody.subs (fns.reverse.map Subtype.val) 1)
          ⦂ B0.substAll σ.types ⟶ B0.substAll σ'.types := by
        rw [← c.typeS' WF, ← c.typeC' WF]
        exact HasType.fmap_value_typed (c.wf_freeze WF) c.len c.closedS c.closedC hgbody F.len
          F.typed
      refine VRel.smap_full (A := B0) (B := B0)
        (mfv := ⟨Term.lam (gbody.subs (fns.reverse.map Subtype.val) 1), IsMValue.lam⟩)
        c.kripke c.kripke' c.closed c.closed' WF (c.len' ▸ WF)
        (fun _ => Eval.apps_nlam (F.closed c.len)
          (by rw [hgbody, ← F.len]; exact Eval.value IsMValue.nlam_lam))
        Tmfv ?_ Vx
      intro ε'' t y S Rt hy
      obtain ⟨w, εw, Rw, Vw⟩ := (ih c WF (F.mono S) hgbody hy).elim
      refine TRel.intro (Eval.app (Eval.value IsMValue.lam) Rt ?_) Vw
      rwa [Term.sub, Term.subs_subs_closed fun g hg => by
        obtain ⟨fn, hfn, rfl⟩ := List.mem_map.mp hg
        exact Term.Closed.of_subs (F.closed c.len fn (List.mem_reverse.mp hfn))]
  | var i =>
      intro d σ σ' Ss Cs ε fns body x c hC F hbody Vx
      cases hC with | var hi =>
      by_cases hid : i < d
      · -- mapped leaf
        have hiσ' : i < σ'.length := c.len' ▸ hi
        have hiC : i < Cs.length := by have := c.hdC; omega
        have hif : i < fns.length := by have := F.len; omega
        vrel at Vx
        obtain ⟨s, hs, -, R⟩ := Vx
        rw [Typ.freeze_var_lt hid, Term.fmap_var, ite_eq_left hiC] at hbody
        obtain rfl := Term.nlam_lam_inj hbody.symm
        rw [show ((Term.var (Cs.length - i)).app (Term.var 0)).subs
              (x.val :: fns.reverse.map Subtype.val) 0 = (fns[i]'hif).val.app x.val from by
            show ((Term.var (Cs.length - i)).subs (x.val :: fns.reverse.map Subtype.val) 0).app
                ((Term.var 0).subs (x.val :: fns.reverse.map Subtype.val) 0) = _
            rw [Term.subs_var_fns0 F.len hiC, Term.subs_var0]]
        obtain ⟨w, ε'', Rw, R'⟩ := F.mapped i hid s _ _ hs (List.getElem?_eq_getElem hiσ')
          (List.getElem?_eq_getElem hif) (Env.refl ε) R
        refine TRel.intro Rw ?_
        vrel
        exact ⟨_, List.getElem?_eq_getElem hiσ', (c.good' _ (List.getElem_mem hiσ')).hasType R', R'⟩
      · -- frozen leaf: the entry's closed type, where `fmap` is the identity
        have hT : (Typ.var i).freeze d (LRelSubs.types (σ.drop d)) = (σ[i]'hi).type := by
          rw [Typ.freeze_var_ge (by omega), List.getD_eq_getElem?_getD, LRelSubs.types,
            List.getElem?_map, List.getElem?_drop, Nat.add_sub_cancel' (by omega),
            List.getElem?_eq_getElem hi]
          rfl
        exact VRel.fmap_mapped_closed c (hT ▸ (c.good _ (List.getElem_mem hi)).closed)
          (Typ.Wf.var hi) hbody Vx

/-- `fmap₁` respects the relation, over any Good entry `e` for `var 0` of type `μ A'`
(the `d = 1` instance of `VRel.fmap_mapped`). -/
lemma VRel.fmap₁ {e : LRelOf} :
    A.Wf 1 → 1 ⊢ A' ⦂type → ⊢ B ⦂type →
    e.type = μ A' → LRelOf.Good e →
    MVal.fmap₁ A (μ A') ((μ A') ⨂ B.sub (μ A')) ∈
      V⟦(Typ.var 0 ⟶ Typ.var 0 ⨂ B) ⟶ A ⟶ A.sub (Typ.var 0 ⨂ B)⟧ (e :: ρ0) # ε := by
  intro hA hA' hB hety hGe
  rw [show B.sub (μ A') = B from Typ.sub_closed hB]
  obtain ⟨body, hbody⟩ := Term.fmap_nlam A [μ A'] [(μ A') ⨂ B]
  have hveq : MVal.fmap₁ A (μ A') ((μ A') ⨂ B)
      = (⟨Term.nlam 1 (Term.lam body), IsMValue.nlam_lam⟩ : MVal) := by
    apply Subtype.ext
    show Term.fmap A [μ A'] [(μ A') ⨂ B] = Term.nlam 1 (Term.lam body)
    simpa using hbody
  rw [hveq]
  have hGall : ∀ s ∈ (e :: ρ0 : LRelSubs), LRelOf.Good s := by
    intro s hs
    headTail hs
    · exact hGe
    · simp at hs
  have WSe : LRelSubs.Kripke (e :: ρ0) := fun s hs => (hGall s hs).wf
  have hμA'cl : (μ A').Closed := Typ.Wf.mu hA'
  have hρecl : LRelSubs.Closed (e :: ρ0) := fun s hs => (hGall s hs).closed
  have hPwf : (Typ.var 0 ⨂ B).Wf (e :: ρ0 : LRelSubs).length :=
    Typ.Wf.prod (Typ.Wf.var (by simp)) (hB.mono (Nat.zero_le _))
  have hT := VRel.fmap_eval_typing (F := A) (Cs := [Typ.var 0 ⨂ B])
    (ρ := e :: ρ0) (ε := ε)
    (by simpa using hA) (by simp)
    (fun C hC => by
      rw [List.mem_singleton] at hC
      subst hC
      exact hPwf)
    hρecl
  have hCsmap : ([Typ.var 0 ⨂ B] : List Typ).map
      (·.substAll (LRelSubs.types (e :: ρ0))) = [(μ A') ⨂ B] := by
    simp only [List.map_cons, List.map_nil, Typ.substAll, LRelSubs.types_cons, LRelSubs.types_nil,
      List.getD_cons_zero, Typ.substAll_closed hB, hety]
  have hTy : ⊢{ε} Term.nlam 1 (Term.lam body)
      ⦂ (Typ.funcsTo [Typ.var 0] [Typ.var 0 ⨂ B] (A ⟶ A.sub (Typ.var 0 ⨂ B))).substAll
          (LRelSubs.types (e :: ρ0)) := by
    have h := hT
    rw [hCsmap, show Term.fmap A (LRelSubs.types (e :: ρ0)) [(μ A') ⨂ B]
        = Term.nlam 1 (Term.lam body) from by
      rw [LRelSubs.types_cons, LRelSubs.types_nil, hety]; exact hbody] at h
    rw [show ((e :: ρ0) : LRelSubs).length = 1 from rfl,
        show ((List.range 1).map Typ.var : List Typ) = [Typ.var 0] from by
          simp [List.range_one],
        show A.substAll [Typ.var 0 ⨂ B] = A.sub (Typ.var 0 ⨂ B) from
          Typ.substAll_singleton hA _] at h
    exact h
  refine VRel.nlam_funcsTo_env WSe (Ss := [Typ.var 0]) (Cs := [Typ.var 0 ⨂ B])
    (Sx := A) (Tx := A.sub (Typ.var 0 ⨂ B)) rfl rfl hTy ?_
  intro ε'' fns' x S'' hflen' hg' Vx
  obtain ⟨f, rfl⟩ : ∃ f, fns' = [f] := by
    cases fns' with
    | nil => simp at hflen'
    | cons f rest =>
        cases rest with
        | nil => exact ⟨f, rfl⟩
        | cons g rest' => simp at hflen'
  have hgf := hg' 0 (by simp) (by simp) (by simp)
  simp only [List.getElem_cons_zero] at hgf
  -- the output entry: the (substituted) pair type over `e :: ρ0`
  have hGcap : LRelOf.Good (LRelOf.cap (Typ.var 0 ⨂ B) (e :: ρ0)) :=
    LRelOf.Good.cap hPwf hGall
  have hcapty : (LRelOf.cap (Typ.var 0 ⨂ B) (e :: ρ0)).type = (μ A') ⨂ B := by
    simp only [LRelOf.cap_type, Typ.substAll, LRelSubs.types_cons, LRelSubs.types_nil,
      List.getD_cons_zero, Typ.substAll_closed hB, hety]
  have hTf : ⊢{ε''} f.val ⦂ (μ A') ⟶ ((μ A') ⨂ B) := by
    have hgfk := hgf
    vrel at hgfk
    have h1 := hgfk.1
    simpa only [Typ.substAll, LRelSubs.types_cons, LRelSubs.types_nil,
      List.getD_cons_zero, Typ.substAll_closed hB, hety] using h1
  -- the map clause supplied by the input arrow
  have hmapf : LRelOf.Maps ε'' e (LRelOf.cap (Typ.var 0 ⨂ B) (e :: ρ0)) f := by
    intro ε₂ a S₂ Ra
    have hgfk := hgf
    vrel at hgfk
    obtain ⟨Tfk, t, hft, harr⟩ := hgfk
    have Tk := harr ε₂ S₂ a ⟨e, rfl, hGe.hasType Ra, Ra⟩
    simp only [TRel] at Tk
    obtain ⟨w, ε₃, Rta, Vw⟩ := Tk
    have hfval : f.val = Term.lam t := congrArg Subtype.val hft
    refine ⟨w, ε₃, ?_, ?_⟩
    · rw [hfval]
      exact Eval.app (Eval.value IsMValue.lam) (Eval.value a.2) Rta
    · simpa only [LRelOf.cap_rel] using Vw
  -- the mapped-fmap instance
  have hbody' : Term.fmap (A.freeze 1 (LRelSubs.types ((e :: ρ0 : LRelSubs).drop 1)))
      [μ A'] [(μ A') ⨂ B] = Term.nlam 1 (Term.lam body) := by
    rw [show A.freeze 1 (LRelSubs.types ((e :: ρ0 : LRelSubs).drop 1)) = A from
      Typ.substAll_var0]
    exact hbody
  have hM := VRel.fmap_mapped ((LRelSubs.FmapCtx.nil (ρ := ρ0) (by simp)).cons hGe hGcap hety
    hcapty) hA (LRelSubs.FmapFns.nil.cons hTf hmapf) hbody' Vx
  -- bridge the output back to the substituted form over `e :: ρ0`
  obtain ⟨w, εw, Rw, Vw⟩ := hM.elim
  have Vw2 : w ∈ V⟦A⟧(LRelOf.cap (Typ.var 0 ⨂ B) (e :: ρ0) :: e :: ρ0)#εw := by
    refine (VRel.env_eq hA ?_).mp Vw
    intro j hj
    obtain rfl : j = 0 := by omega
    rfl
  have Vw3 := (VRel.internalize (C := A) (Y := Typ.var 0 ⨂ B) (Δ := []) (ρt := e :: ρ0)
      (fun s hs => by simp at hs) hρecl hPwf
      (show A.Wf (([] : LRelSubs).length + 1 + (e :: ρ0 : LRelSubs).length) from by
        simpa using hA.mono (by omega : 1 ≤ 2))).mpr (by simpa [LRelOf.cap] using Vw2)
  refine TRel.intro Rw ?_
  have htyeq : A.substAll ((List.range ([] : LRelSubs).length).map Typ.var
        ++ Typ.shiftN ([] : LRelSubs).length (Typ.var 0 ⨂ B)
          :: (List.range' ([] : LRelSubs).length (e :: ρ0 : LRelSubs).length).map Typ.var)
      = A.sub (Typ.var 0 ⨂ B) := by
    rw [show (([] : LRelSubs).length) = 0 from rfl]
    simp only [List.range_zero, List.map_nil, List.nil_append, Typ.shiftN_zero]
    rw [show ((List.range' 0 (e :: ρ0 : LRelSubs).length).map Typ.var : List Typ)
          = [Typ.var 0] from rfl]
    rw [show A.substAll [Typ.var 0 ⨂ B, Typ.var 0] = A.substAll [Typ.var 0 ⨂ B] from
        Typ.substAll_eq hA (fun j hj => by
          obtain rfl : j = 0 := by omega
          rfl)]
    exact Typ.substAll_singleton hA _
  rw [htyeq] at Vw3
  simpa using Vw3

/-- `recur` at a scrutinee that is a value of `μ A`, by Park induction with
`X ε₂ v := ∀ ε₃ ⊒ ε₂, ε ⊑ ε₃ → recur A B s v ∈ T⟦B⟧ε₃`; the recursive call is
justified by the entry `⟨µA, lfp ⊓ X⟩` for `var 0`, fed to `VRel.fmap₁`. -/
lemma TRel.recur_key {s A B ε} :
    1 ⊢ A ⦂type → ⊢ B ⦂type →
    [A.sub (μ A ⨂ B)] ⊢{ε} s ⦂ B →
    (∀ {v : MVal} {ε' : Env}, ε.le ε' →
      v ∈ V⟦A.sub (Typ.var 0 ⨂ B)⟧(LRelOf.mu A ρ0 :: ρ0) # ε' →
      s.sub v ∈ T⟦B⟧(LRelOf.mu A ρ0 :: ρ0) # ε') →
    ∀ {ε2 : Env} (v : MVal), ε.le ε2 → v ∈ V⟦μ A⟧ε2 →
      Term.recur A B s v.val ∈ T⟦B⟧ε2 := by
  intro WFA WFB Ts IH2
  have hμA : (μ A).Closed := Typ.Wf.mu WFA
  -- the Kripke Park predicate
  set X : LRel := fun ε₂ v => ∀ ε₃, ε₂.le ε₃ → ε.le ε₃ →
    Term.recur A B s v.val ∈ T⟦B⟧ε₃ with hX
  have hXwf : LRel.Kripke X := by
    intro ε₁ ε₂ v S hv ε₃ S23 Sε₃
    exact hv ε₃ (S.trans S23) Sε₃
  have hmono : LRel.Mono (VRel.muOper A ρ0) :=
    fun h => VRel.muOper_mono (by simpa using WFA) h
  -- the Park-meet entry
  set eP : LRelOf := ⟨(μ A).substAll (LRelSubs.types ρ0),
    fun ε₂ w => LRel.lfp (VRel.muOper A ρ0) ε₂ w ∧ X ε₂ w⟩ with heP
  have hePty : eP.type = μ A := by
    simp only [heP, LRelSubs.types_nil, Typ.substAll_nil]
  have hGeP : LRelOf.Good eP := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hePty]; exact hμA
    · intro v ε₁ ε₂ S hv
      exact ⟨LRel.lfp.kripke _ _ _ S hv.1, hXwf _ _ _ S hv.2⟩
    · intro ε₁ w hw
      have h1 := hw.1
      rw [← VRel.mu_def] at h1
      exact VRel.HasType_open (fun u hu => by simp at hu) (by simpa using hμA) h1
  have WSP : LRelSubs.Kripke (eP :: ρ0) := by
    intro u hu
    headTail hu
    · exact hGeP.wf
    · simp at hu
  -- the key: every µ-value satisfies the Park predicate
  have key : ∀ {ε₂ : Env} {v : MVal}, _root_.VRel (μ A) ρ0 ε₂ v → X ε₂ v := by
    intro ε₂ v hv
    rw [VRel.mu_def] at hv
    refine LRel.lfp.strong_induction hmono hXwf ?_ ε₂ v hv
    intro ε₂' a ha
    obtain ⟨u₄, hcons, Ha'⟩ := ha
    rw [show A.substAll (Typ.var 0 :: (LRelSubs.types ρ0).map (Typ.shift 0)) = A from
        Typ.substAll_var0] at hcons
    subst hcons
    intro ε₄ S24 Sε₄
    have Hu₄ := VRel.kripke WSP Ha' S24
    -- the step-function realiser over the meet entry
    have Hstepfn : MVal.lam (Term.pair (Term.var 0) (Term.recur A B s (Term.var 0)))
        ∈ V⟦Typ.var 0 ⟶ Typ.var 0 ⨂ B⟧(eP :: ρ0)#ε₄ := by
      vrel
      constructor
      · have e1 : (Typ.var 0 ⟶ Typ.var 0 ⨂ B).substAll (LRelSubs.types (eP :: ρ0))
            = (μ A) ⟶ ((μ A) ⨂ B) := by
          simp only [LRelSubs.types_cons, LRelSubs.types_nil, Typ.substAll,
            List.getD_cons_zero, Typ.substAll_closed WFB, hePty]
        rw [e1]
        refine HasType.lam hμA (HasType.pair (HasType.var rfl) ?_)
        refine HasType.recur hμA WFB ?_ (HasType.var rfl)
        have hT := HasType.weaken (Γ' := [μ A]) (Ts.le' Sε₄)
        simpa using hT
      · refine ⟨_, rfl, ?_⟩
        intro ε₅ S₅ a₁ Va₁
        obtain ⟨s₀, hs₀, Ta₁, Ra₁⟩ := Va₁
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hs₀
        subst hs₀
        have hsub1 : (Term.pair (Term.var 0) (Term.recur A B s (Term.var 0))).sub a₁.val
            = Term.pair a₁.val (Term.recur A B s a₁.val) := by
          simp only [Term.sub, Term.subs]
          rw [HasType.closed' Ts (by simp)]
          simp
        rw [hsub1]
        have Hpair : Term.pair a₁.val (Term.recur A B s a₁.val)
            ∈ T⟦Typ.var 0 ⨂ B⟧(eP :: ρ0)#ε₅ := by
          refine TRel.pair WSP ?_ ?_ (Env.refl ε₅)
          · refine TRel'.VRel WSP (?_ : a₁ ∈ V⟦Typ.var 0⟧(eP :: ρ0)#ε₅)
            vrel
            exact ⟨eP, rfl, Ta₁, Ra₁⟩
          · intro ε₆ S₆
            have hrec := Ra₁.2 ε₆ S₆ ((Sε₄.trans S₅).trans S₆)
            exact hrec.type_closed WFB
        exact Hpair
    -- the fmap₁ step over the meet entry
    have hfm := VRel.fmap₁ (e := eP) (A := A) (A' := A) (B := B) (ε := ε₄)
      WFA WFA WFB hePty hGeP
    rw [Typ.sub_closed WFB] at hfm
    have hap : ((Term.fmap₁ A (μ A) (μ A ⨂ B)).app
          (Term.lam (Term.pair (Term.var 0) (Term.recur A B s (Term.var 0))))).app u₄.val
        ∈ T'⟦A.sub (Typ.var 0 ⨂ B)⟧(eP :: ρ0)#ε₄ :=
      TRel.app (TRel.app (TRel'.VRel WSP hfm) (TRel'.VRel WSP Hstepfn))
        (TRel'.VRel WSP Hu₄)
    obtain ⟨w, ε₅, R2, Vw⟩ := (hap (Env.refl ε₄)).elim
    -- convert the output to the canonical environment for IH2
    have hLe : LRelSubs.Le (eP :: ρ0) (LRelOf.mu A ρ0 :: ρ0) := by
      refine ⟨rfl, ?_⟩
      intro k s₁ s₂ hk1 hk2 ε₆ v₆ hv₆
      cases k with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hk1 hk2
          subst hk1
          subst hk2
          simp only [LRelOf.mu_rel]
          rw [VRel.mu_def]
          exact hv₆.1
      | succ k => simp at hk1
    have hsubWf : (A.sub (Typ.var 0 ⨂ B)).Wf ((eP :: ρ0 : LRelSubs).length) := by
      have h := Typ.Wf.subAt (show A.Wf (1+1) from WFA.mono (by omega))
        (show (0:Nat) ≤ 1 by omega)
        (show (Typ.var 0 ⨂ B).Wf 1 from
          Typ.Wf.prod (Typ.Wf.var (by omega)) (WFB.mono (Nat.zero_le _)))
      simpa using h
    have Vw' := VRel.mono_env hLe hsubWf Vw
    obtain ⟨u', εu', R3, Vu'⟩ := (IH2 (Sε₄.trans R2.incr) Vw').elim
    exact TRel.intro (Eval.recur (Eval.value (MVal.cons A u₄).2) R2 R3)
      (Vu'.type_closed WFB)
  -- conclude from the key
  intro ε₂ v S0 Vv
  exact key Vv ε₂ (Env.refl ε₂) S0

/-- Semantic counterpart of the `recur` typing rule. -/
lemma TRel.recur {s t}:
    1 ⊢ A ⦂type →
    ⊢ B ⦂type →
    [A.sub (μ A ⨂ B)] ⊢{ε} s ⦂ B →
    t ∈ T'⟦Typ.var 0⟧(LRelOf.mu A ρ0 :: ρ0) # ε →
    (∀ {v ε'}, ε.le ε' → v ∈ V⟦A.sub (Typ.var 0 ⨂ B)⟧(LRelOf.mu A ρ0 :: ρ0) # ε' →
      s.sub v ∈ T⟦B⟧(LRelOf.mu A ρ0 :: ρ0) # ε') →
    Term.recur A B s t ∈ T'⟦B⟧(LRelOf.mu A ρ0 :: ρ0) # ε := by
  intro WFA WFB Ts IH1 IH2 ε1 S0
  obtain ⟨v, ε2, R1, U⟩ := (IH1 S0).elim
  have S1 := R1.incr
  simp only [_root_.VRel, List.getElem?_cons_zero, Option.some.injEq] at U
  obtain ⟨s₀, hs₀, Tv, R⟩ := U
  subst hs₀
  simp only [LRelOf.mu_rel] at R
  have hrec := TRel.recur_key WFA WFB (Ts.le' S0) (fun S V => IH2 (S0.trans S) V)
    v S1 R
  have := TRel.recur_val R1 hrec
  exact this.type_closed WFB
