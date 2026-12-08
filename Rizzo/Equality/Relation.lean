import Rizzo.Equality.WorldSwap

/-!
The binary, step-indexed Kripke logical relation of full Rizzo, where updates may allocate.
`sig` relates heads and links tails through an island of the world; stored tails, well-formed
worlds and tick worlds are defined together by recursion on the index (`Once`, `WfW`,
`TickL`), and each level of the relation is built from the levels below (`VRelE.level`).
μ-types are least fixed points of one `cons` layer.
-/

open Typ

namespace Equality

--------------------------------
-- Relations and environments --
--------------------------------

/-- An index-family of relations between the values of the two machines of a world. -/
abbrev Rel := Nat → World → MVal → MVal → Prop

/-- A relation between the values of the two machines of a world, at one index. -/
abbrev IRel := World → MVal → MVal → Prop

/-- A semantic type: the closed type a type variable stands for, and a relation. -/
structure SemTy where
  type : Typ
  rel : Rel

/-- An interpretation of the free type variables `var 0, var 1, …`. -/
abbrev SemEnv := List SemTy

/-- The types an environment substitutes for the type variables. -/
def SemEnv.types (ρ : SemEnv) : List Typ := ρ.map SemTy.type

@[simp] lemma SemEnv.types_nil : SemEnv.types [] = [] := rfl

@[simp] lemma SemEnv.types_cons {E : SemTy} {ρ : SemEnv} :
    SemEnv.types (E :: ρ) = E.type :: SemEnv.types ρ := rfl

@[simp] lemma SemEnv.types_length {ρ : SemEnv} : (SemEnv.types ρ).length = ρ.length := by
  simp [SemEnv.types]

lemma SemEnv.types_getElem? {ρ : SemEnv} {k : Nat} :
    (SemEnv.types ρ)[k]? = (ρ[k]?).map SemTy.type := by
  simp [SemEnv.types]

@[simp] lemma SemEnv.types_append {ρ ρ' : SemEnv} :
    SemEnv.types (ρ ++ ρ') = ρ.types ++ ρ'.types := by
  simp [SemEnv.types]

lemma SemEnv.types_take {ρ : SemEnv} {d} : (SemEnv.types (ρ.take d)) = ρ.types.take d :=
  List.map_take

lemma SemEnv.types_drop {ρ : SemEnv} {d} : (SemEnv.types (ρ.drop d)) = ρ.types.drop d :=
  List.map_drop

-----------------------------------------------------
-- Stored tails, well-formed worlds and tick worlds --
-----------------------------------------------------

/-- **The relation between stored tails** at `Ⓔ A`, index `j`, given `relC` below `j`: the
`Ⓔ` clause, persistent only while the tail has not ticked. The pair may own a signal on
each side (`o₁`, `o₂`, e.g. the one `tail (s :: t)` allocates), whose allocations its own
advance pairs (`Seen`, `World.ExtK`, `Pass`). -/
def Once (relC : Nat → Typ → IRel) (j : Nat) (A : Typ) (W : World) (o₁ o₂ : Option Loc)
    (v₁ v₂ : MVal) : Prop :=
  (⊢[W.Δ₁, W.ε₁.now.type] v₁.val ⦂ Ⓔ A) ∧ (⊢[W.Δ₂, W.ε₂.now.type] v₂.val ⦂ Ⓔ A) ∧
  ∀ k, k < j → ∀ τ P M A₁ A₂,
    TickW (relC k) (World.WfAt fun A W o₁ o₂ v₁ v₂ => Once relC k A W o₁ o₂ v₁ v₂) W τ P →
    Seen (TickW (relC k) (World.WfAt fun A W o₁ o₂ v₁ v₂ => Once relC k A W o₁ o₂ v₁ v₂))
      W o₁ o₂ τ P M A₁ A₂ →
    (v₁.tickedOn P.ε₁.now τ.ev₁ = v₂.tickedOn P.ε₂.now τ.ev₂) ∧
    (∀ e₁ e₂, τ = .both e₁ e₂ → v₁.ticked P.ε₁.now e₁.chan = true →
      ∃ w₁ w₂ P',
        World.ExtK (World.WfAt fun A W o₁ o₂ v₁ v₂ => Once relC k A W o₁ o₂ v₁ v₂)
          M A₁ A₂ o₁ o₂ P P' ∧
        (v₁, P.ε₁) [e₁]⇘ (w₁, P'.ε₁) ∧ (v₂, P.ε₂) [e₂]⇘ (w₂, P'.ε₂) ∧
        relC k A P' w₁ w₂) ∧
    (v₁.tickedOn P.ε₁.now τ.ev₁ = false →
      ∃ o₁' o₂', Pass M A₁ A₂ o₁ o₂ o₁' o₂' ∧ Once relC k A P o₁' o₂' v₁ v₂)
  termination_by j

/-- **Well-formed worlds** at index `j`: islands' stored tails related once at `j`. -/
def WfW (relC : Nat → Typ → IRel) (j : Nat) : World → Prop := World.WfAt (Once relC j)

/-- **Tick worlds** at index `j`: re-establish islands with heads related at `j`, well
formed at `j`. -/
def TickL (relC : Nat → Typ → IRel) (j : Nat) : World → TickEv → World → Prop :=
  TickW (relC j) (WfW relC j)

lemma Once_def {relC : Nat → Typ → IRel} {j A W o₁ o₂} {v₁ v₂ : MVal} :
    Once relC j A W o₁ o₂ v₁ v₂ ↔
      (⊢[W.Δ₁, W.ε₁.now.type] v₁.val ⦂ Ⓔ A) ∧ (⊢[W.Δ₂, W.ε₂.now.type] v₂.val ⦂ Ⓔ A) ∧
      ∀ k, k < j → ∀ τ P M A₁ A₂, TickL relC k W τ P →
        Seen (TickL relC k) W o₁ o₂ τ P M A₁ A₂ →
        (v₁.tickedOn P.ε₁.now τ.ev₁ = v₂.tickedOn P.ε₂.now τ.ev₂) ∧
        (∀ e₁ e₂, τ = .both e₁ e₂ → v₁.ticked P.ε₁.now e₁.chan = true →
          ∃ w₁ w₂ P', World.ExtK (WfW relC k) M A₁ A₂ o₁ o₂ P P' ∧
            (v₁, P.ε₁) [e₁]⇘ (w₁, P'.ε₁) ∧ (v₂, P.ε₂) [e₂]⇘ (w₂, P'.ε₂) ∧
            relC k A P' w₁ w₂) ∧
        (v₁.tickedOn P.ε₁.now τ.ev₁ = false →
          ∃ o₁' o₂', Pass M A₁ A₂ o₁ o₂ o₁' o₂' ∧ Once relC k A P o₁' o₂' v₁ v₂) := by
  rw [Once]; rfl

/-- `Once` at `j` depends on `relC` only below `j`. -/
lemma Once_congr {relC relC' : Nat → Typ → IRel} : ∀ j, (∀ k, k < j → relC k = relC' k) →
    Once relC j = Once relC' j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro h
    have hs : ∀ k, k < j → Once relC k = Once relC' k :=
      fun k hk => ih k hk fun k' hk' => h k' (by omega)
    funext A W o₁ o₂ v₁ v₂
    rw [Once, Once]
    simp +contextual only [h, hs]

lemma WfW_congr {relC relC' : Nat → Typ → IRel} {j} : (∀ k, k < j → relC k = relC' k) →
    WfW relC j = WfW relC' j := by
  intro h
  unfold WfW; rw [Once_congr j h]

lemma TickL_congr {relC relC' : Nat → Typ → IRel} {j} : (∀ k, k ≤ j → relC k = relC' k) →
    TickL relC j = TickL relC' j := by
  intro h
  unfold TickL; rw [h j le_rfl, WfW_congr fun k hk => h k (by omega)]

/-- **A frame**: the tick worlds and well-formed worlds the clauses consult, by index. -/
structure Frame where
  /-- The tick worlds at an index. -/
  tick : Nat → World → TickEv → World → Prop
  /-- The well-formed worlds at an index. -/
  wf : Nat → World → Prop

/-- The frame of a relation at closed types. -/
def Frame.of (relC : Nat → Typ → IRel) : Frame := ⟨TickL relC, WfW relC⟩

/-- Two frames agree on the tick worlds below `i` and the well-formed worlds up to `i`. -/
def Frame.EqUpTo (i : Nat) (F F' : Frame) : Prop :=
  (∀ j, j < i → F.tick j = F'.tick j) ∧ (∀ j, j ≤ i → F.wf j = F'.wf j)

lemma Frame.EqUpTo.refl {i} {F : Frame} : Frame.EqUpTo i F F := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

lemma Frame.EqUpTo.down {i j} {F F' : Frame} : Frame.EqUpTo i F F' → j ≤ i → Frame.EqUpTo j F F' :=
  fun h hj => ⟨fun k hk => h.1 k (by omega), fun k hk => h.2 k (by omega)⟩

lemma Frame.of_eqUpTo {relC relC' : Nat → Typ → IRel} {i} : (∀ k, k < i → relC k = relC' k) →
    Frame.EqUpTo i (Frame.of relC) (Frame.of relC') :=
  fun h => ⟨fun j hj => TickL_congr fun k hk => h k (by omega),
    fun j hj => WfW_congr fun k hk => h k (by omega)⟩

/-- The term relation of a value relation: both terms evaluate to related values in a
well-formed extension adding only what is new on both sides. -/
def Rel.term (F : Frame) (R : Rel) (i : Nat) (W : World) (s t : Term) : Prop :=
  ∃ (v₁ v₂ : MVal) (W' : World),
    (s, W.ε₁) ⇓ (v₁, W'.ε₁) ∧ (t, W.ε₂) ⇓ (v₂, W'.ε₂) ∧
    World.ExtW (F.wf i) W W' ∧ R i W' v₁ v₂

lemma Rel.term_congr {F F' : Frame} {R R' : Rel} {i} : F.wf i = F'.wf i → R i = R' i →
    R.term F i = R'.term F' i := by
  intro hF h
  funext W s t; simp only [Rel.term, h, hF]

-------------------------------
-- The clauses of the relation --
-------------------------------

/-- The clause for a function type (closed form `T`): related arguments in any
well-formed future world give related results; persistent across ticks. -/
def Rel.arr (F : Frame) (T : Typ) (RA RB : Rel) (i : Nat) (W : World) (v₁ v₂ : MVal) : Prop :=
  ∃ t₁ t₂, v₁ = .lam t₁ ∧ v₂ = .lam t₂ ∧
    (⊢[W.Δ₁, W.ε₁.now.type] Term.lam t₁ ⦂ T) ∧ (⊢[W.Δ₂, W.ε₂.now.type] Term.lam t₂ ⦂ T) ∧
    (∀ j, j ≤ i → ∀ W', W.le W' → F.wf j W' → ∀ u₁ u₂, RA j W' u₁ u₂ →
      RB.term F j W' (t₁.sub u₁.val) (t₂.sub u₂.val)) ∧
    (∀ j, j < i → ∀ τ W', F.tick j W τ W' → Rel.arr F T RA RB j W' v₁ v₂)
  termination_by i

/-- The clause for `Ⓐ A`: `delay`s of well-typed terms that evaluate to related values at
every tick, and stay related across it. -/
def Rel.laterA (F : Frame) (A : Typ) (R : Rel) (i : Nat) (W : World) (v₁ v₂ : MVal) : Prop :=
  ∃ t₁ t₂, v₁ = .delay t₁ ∧ v₂ = .delay t₂ ∧
    (⊢[W.Δ₁, W.ε₁.now.type] t₁ ⦂ A) ∧ (⊢[W.Δ₂, W.ε₂.now.type] t₂ ⦂ A) ∧
    ∀ j, j < i → ∀ τ W', F.tick j W τ W' →
      R.term F j W' t₁ t₂ ∧ Rel.laterA F A R j W' v₁ v₂
  termination_by i

/-- The clause for `Ⓔ A`: at each tick both tick or neither, advances are related (asked
only where both machines receive an event), and the pair stays related. -/
def Rel.laterE (F : Frame) (A : Typ) (R : Rel) (i : Nat) (W : World) (v₁ v₂ : MVal) : Prop :=
  (⊢[W.Δ₁, W.ε₁.now.type] v₁.val ⦂ Ⓔ A) ∧ (⊢[W.Δ₂, W.ε₂.now.type] v₂.val ⦂ Ⓔ A) ∧
  ∀ j, j < i → ∀ τ W', F.tick j W τ W' →
    (v₁.tickedOn W'.ε₁.now τ.ev₁ = v₂.tickedOn W'.ε₂.now τ.ev₂) ∧
    (∀ e₁ e₂, τ = .both e₁ e₂ → v₁.ticked W'.ε₁.now e₁.chan = true →
      ∃ w₁ w₂ W'', World.ExtW (F.wf j) W' W'' ∧
        (v₁, W'.ε₁) [e₁]⇘ (w₁, W''.ε₁) ∧ (v₂, W'.ε₂) [e₂]⇘ (w₂, W''.ε₂) ∧
        R j W'' w₁ w₂) ∧
    Rel.laterE F A R j W' v₁ v₂
  termination_by i

/-- The clause for `Sig B`: related heads and linked tails (`World.Linked`); the future is
the business of the island that links them. -/
def Rel.sig (B : Typ) (RB : Rel) (i : Nat) (W : World) (v₁ v₂ : MVal) : Prop :=
  ∃ l₁ l₂ s₁ s₂,
    v₁ = .loc l₁ ∧ v₂ = .loc l₂ ∧
    W.ε₁.now.lookup l₁ = some s₁ ∧ W.ε₂.now.lookup l₂ = some s₂ ∧
    s₁.type = B ∧ s₂.type = B ∧
    RB i W s₁.head s₂.head ∧ W.Linked B (MVal.tail l₁) (MVal.tail l₂)

/-! A clause at index `i` depends on its arguments only up to `i`. -/

lemma Rel.arr_congr {F F' : Frame} {T} {RA RA' RB RB' : Rel} :
    ∀ {i}, Frame.EqUpTo i F F' →
    (∀ j, j ≤ i → RA j = RA' j) → (∀ j, j ≤ i → RB j = RB' j) →
    Rel.arr F T RA RB i = Rel.arr F' T RA' RB' i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hF hA hB
    have ht : ∀ j, j ≤ i → RB.term F j = RB'.term F' j :=
      fun j hj => Rel.term_congr (hF.2 j hj) (hB j hj)
    have hs : ∀ j, j < i → Rel.arr F T RA RB j = Rel.arr F' T RA' RB' j :=
      fun j hj => ih j hj (hF.down (by omega)) (fun k hk => hA k (by omega))
        (fun k hk => hB k (by omega))
    have hk := hF.1
    have hw := hF.2
    funext W v₁ v₂
    rw [Rel.arr, Rel.arr]
    simp +contextual only [hA, ht, hs, hk, hw]

lemma Rel.laterA_congr {F F' : Frame} {A} {R R' : Rel} :
    ∀ {i}, Frame.EqUpTo i F F' →
    (∀ j, j < i → R j = R' j) → Rel.laterA F A R i = Rel.laterA F' A R' i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hF h
    have ht : ∀ j, j < i → R.term F j = R'.term F' j :=
      fun j hj => Rel.term_congr (hF.2 j (by omega)) (h j hj)
    have hs : ∀ j, j < i → Rel.laterA F A R j = Rel.laterA F' A R' j :=
      fun j hj => ih j hj (hF.down (by omega)) (fun k hk => h k (by omega))
    have hk := hF.1
    funext W v₁ v₂
    rw [Rel.laterA, Rel.laterA]
    simp +contextual only [ht, hs, hk]

lemma Rel.laterE_congr {F F' : Frame} {A} {R R' : Rel} :
    ∀ {i}, Frame.EqUpTo i F F' →
    (∀ j, j < i → R j = R' j) → Rel.laterE F A R i = Rel.laterE F' A R' i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hF h
    have hs : ∀ j, j < i → Rel.laterE F A R j = Rel.laterE F' A R' j :=
      fun j hj => ih j hj (hF.down (by omega)) (fun k hk => h k (by omega))
    have hk := hF.1
    have hw : ∀ j, j < i → F.wf j = F'.wf j := fun j hj => hF.2 j (by omega)
    funext W v₁ v₂
    rw [Rel.laterE, Rel.laterE]
    simp +contextual only [h, hs, hk, hw]

lemma Rel.sig_congr {B} {RB RB' : Rel} {i} : RB i = RB' i → Rel.sig B RB i = Rel.sig B RB' i := by
  intro h
  funext W v₁ v₂
  simp only [Rel.sig, h]

-------------------------------
-- Least fixed points          --
-------------------------------

/-- Inclusion of relations. -/
def Rel.Le (R S : Rel) : Prop := ∀ ⦃i W⦄ ⦃v₁ v₂ : MVal⦄, R i W v₁ v₂ → S i W v₁ v₂

lemma Rel.Le.refl (R : Rel) : Rel.Le R R := fun _ _ _ _ h => h

/-- The intersection of two relations. -/
def Rel.inf (R S : Rel) : Rel := fun i W v₁ v₂ => R i W v₁ v₂ ∧ S i W v₁ v₂

/-- A monotone operator on relations. -/
def Rel.MonoOp (Φ : Rel → Rel) : Prop := ∀ ⦃X Y : Rel⦄, Rel.Le X Y → Rel.Le (Φ X) (Φ Y)

/-- The least fixed point of an operator on relations: the intersection of its prefixed
points. -/
def Rel.lfp (Φ : Rel → Rel) : Rel := fun i W v₁ v₂ =>
  ∀ X : Rel, Rel.Le (Φ X) X → X i W v₁ v₂

lemma Rel.lfp_le {Φ : Rel → Rel} {X : Rel} : Rel.Le (Φ X) X → Rel.Le (Rel.lfp Φ) X :=
  fun h _ _ _ _ hv => hv X h

lemma Rel.lfp_fold {Φ : Rel → Rel} : Rel.MonoOp Φ → Rel.Le (Φ (Rel.lfp Φ)) (Rel.lfp Φ) :=
  fun hΦ => fun _ _ _ _ hv _X hX => hX (hΦ (Rel.lfp_le hX) hv)

lemma Rel.lfp_unfold {Φ : Rel → Rel} : Rel.MonoOp Φ → Rel.Le (Rel.lfp Φ) (Φ (Rel.lfp Φ)) :=
  fun hΦ => Rel.lfp_le (hΦ (Rel.lfp_fold hΦ))

/-- Park induction, in the strong form (arguments already known to be in the fixed point). -/
lemma Rel.lfp_induct {Φ : Rel → Rel} {P : Rel} : Rel.MonoOp Φ →
    Rel.Le (Φ (Rel.inf (Rel.lfp Φ) P)) P → Rel.Le (Rel.lfp Φ) P := by
  intro hΦ h
  have hY : Rel.Le (Φ (Rel.inf (Rel.lfp Φ) P)) (Rel.inf (Rel.lfp Φ) P) := fun _ _ _ _ hv =>
    ⟨Rel.lfp_fold hΦ (hΦ (fun _ _ _ _ x => x.1) hv), h hv⟩
  exact fun _ _ _ _ hv => (Rel.lfp_le hY hv).2

/-- The least fixed point of an operator on the relations at one index. -/
def IRel.lfp (Φ : IRel → IRel) : IRel := fun W v₁ v₂ =>
  ∀ Z : IRel, (∀ W' u₁ u₂, Φ Z W' u₁ u₂ → Z W' u₁ u₂) → Z W v₁ v₂

/-- One `cons` layer, annotated `F`, over a relation for the body of a μ-type. -/
def Rel.muOper (F : Typ) (RF : Rel) : Rel := fun i W v₁ v₂ =>
  ∃ u₁ u₂, v₁ = MVal.cons F u₁ ∧ v₂ = MVal.cons F u₂ ∧ RF i W u₁ u₂


------------------
-- The relation --
------------------

/-- A level of the relation: what it relates at one index, at every type and environment. -/
abbrev Level := Typ → SemEnv → IRel

/-- `R` below `i`, and `Z` (the level being defined) from `i` on. -/
def Rel.upto (i : Nat) (R : Rel) (Z : IRel) : Rel := fun j => if j < i then R j else Z

lemma Rel.upto_lt {i j} {R : Rel} {Z : IRel} : j < i → Rel.upto i R Z j = R j := fun h => ite_eq_left h

lemma Rel.upto_ge {i j} {R : Rel} {Z : IRel} : i ≤ j → Rel.upto i R Z j = Z :=
  fun h => ite_eq_right (by omega)

/-- Level `i` of the relation in the frame `F`, given the levels below; by structural
recursion on the type. -/
def VRelE.levelStepF (F : Frame) (i : Nat) (lower : Nat → Level) : Level
  | 𝟭, _ => fun _ v₁ v₂ => v₁.val = .unit ∧ v₂.val = .unit
  | A ⨂ B, ρ => fun W v₁ v₂ => ∃ a₁ a₂ b₁ b₂,
      v₁ = .pair a₁ b₁ ∧ v₂ = .pair a₂ b₂ ∧
      VRelE.levelStepF F i lower A ρ W a₁ a₂ ∧ VRelE.levelStepF F i lower B ρ W b₁ b₂
  | A ⨁ B, ρ => fun W v₁ v₂ =>
      (∃ a₁ a₂, v₁ = .in1 a₁ ∧ v₂ = .in1 a₂ ∧ VRelE.levelStepF F i lower A ρ W a₁ a₂) ∨
      (∃ b₁ b₂, v₁ = .in2 b₁ ∧ v₂ = .in2 b₂ ∧ VRelE.levelStepF F i lower B ρ W b₁ b₂)
  | A ⟶ B, ρ => Rel.arr F ((A ⟶ B).substAll ρ.types)
      (Rel.upto i (fun j => lower j A ρ) (VRelE.levelStepF F i lower A ρ))
      (Rel.upto i (fun j => lower j B ρ) (VRelE.levelStepF F i lower B ρ)) i
  | .chan A, ρ => fun W v₁ v₂ =>
      ∃ κ₁ κ₂, v₁.val = .chan κ₁ ∧ v₂.val = .chan κ₂ ∧ W.ρ κ₁ κ₂ ∧
        W.Δ₁.lookup κ₁ = some (A.substAll ρ.types) ∧ W.Δ₂.lookup κ₂ = some (A.substAll ρ.types)
  | .sig B, ρ => Rel.sig (B.substAll ρ.types)
      (Rel.upto i (fun j => lower j B ρ) (VRelE.levelStepF F i lower B ρ)) i
  | Ⓐ A, ρ => Rel.laterA F (A.substAll ρ.types) (fun j => lower j A ρ) i
  | Ⓔ A, ρ => Rel.laterE F (A.substAll ρ.types) (fun j => lower j A ρ) i
  | .var n, ρ => fun W v₁ v₂ => ∃ E, ρ[n]? = some E ∧ E.rel i W v₁ v₂
  | μ F', ρ => fun W v₁ v₂ => (μ F').Wf ρ.length ∧
      IRel.lfp (fun Z W' u₁ u₂ => ∃ a₁ a₂,
        u₁ = MVal.cons (F'.muBody ρ.types) a₁ ∧ u₂ = MVal.cons (F'.muBody ρ.types) a₂ ∧
        VRelE.levelStepF F i lower F'
          (⟨(μ F').substAll ρ.types, Rel.upto i (fun j => lower j (μ F') ρ) Z⟩ :: ρ) W' a₁ a₂)
        W v₁ v₂

/-- Level `i`, in the frame of the levels below at closed types. -/
def VRelE.levelStep (i : Nat) (lower : Nat → Level) : Level :=
  VRelE.levelStepF (Frame.of fun j A => lower j A []) i lower

/-- The levels of the relation, by recursion on the index. -/
def VRelE.level (i : Nat) : Level :=
  VRelE.levelStep i fun j => if j < i then VRelE.level j else fun _ _ _ _ _ => False
  termination_by i

/-- The value relation at a type with free variables interpreted by `ρ`. -/
def VRelE (A : Typ) (ρ : SemEnv) : Rel := fun i => VRelE.level i A ρ

/-- The levels below `i`, as `VRelE.level` passes them. -/
abbrev VRelE.lower (i : Nat) : Nat → Level :=
  fun j => if j < i then VRelE.level j else fun _ _ _ _ _ => False

/-- The relation at closed types, by index. -/
def relStd : Nat → Typ → IRel := fun j A => VRelE A [] j

/-- **The frame of the relation**, built from the relation itself at closed types. -/
def Frame.std : Frame := Frame.of relStd

/-- The frame of level `i`. -/
abbrev VRelE.frame (i : Nat) : Frame := Frame.of fun j A => VRelE.lower i j A []

lemma VRelE.level_eq (i : Nat) : VRelE.level i = VRelE.levelStep i (VRelE.lower i) := by
  rw [VRelE.level]

lemma VRelE.eq_levelStep {A} {ρ : SemEnv} {i} :
    VRelE A ρ i = VRelE.levelStepF (VRelE.frame i) i (VRelE.lower i) A ρ := by
  show VRelE.level i A ρ = _
  rw [VRelE.level_eq]; rfl

lemma VRelE.lower_lt {i j} (h : j < i) {A} {ρ : SemEnv} : VRelE.lower i j A ρ = VRelE A ρ j := by
  simp only [VRelE.lower, ite_eq_left h]; rfl

/-- The frame of level `i` is the frame of the relation, up to `i`. -/
lemma VRelE.frame_eqUpTo (i : Nat) : Frame.EqUpTo i (VRelE.frame i) Frame.std :=
  Frame.of_eqUpTo fun k hk => by funext A; exact VRelE.lower_lt hk

/-- The family level `i` passes to a clause is the relation itself, up to `i`. -/
lemma VRelE.upto_eq {i A} {ρ : SemEnv} :
    ∀ j, j ≤ i →
    Rel.upto i (fun j => VRelE.lower i j A ρ)
      (VRelE.levelStepF (VRelE.frame i) i (VRelE.lower i) A ρ) j = VRelE A ρ j := by
  intro j hj
  rcases Nat.lt_or_ge j i with h | h
  · rw [Rel.upto_lt h, VRelE.lower_lt h]
  · obtain rfl : j = i := by omega
    rw [Rel.upto_ge le_rfl, VRelE.eq_levelStep]

/-! The relation at each type former is its clause over the components. -/

lemma VRelE.unit_eq {ρ : SemEnv} :
    VRelE 𝟭 ρ = fun _ _ v₁ v₂ => v₁.val = .unit ∧ v₂.val = .unit := by
  funext i; rw [VRelE.eq_levelStep]; rfl

lemma VRelE.prod_eq {A B} {ρ : SemEnv} :
    VRelE (A ⨂ B) ρ = fun i W v₁ v₂ => ∃ a₁ a₂ b₁ b₂,
      v₁ = .pair a₁ b₁ ∧ v₂ = .pair a₂ b₂ ∧ VRelE A ρ i W a₁ a₂ ∧ VRelE B ρ i W b₁ b₂ := by
  funext i; rw [VRelE.eq_levelStep, VRelE.eq_levelStep (A := A), VRelE.eq_levelStep (A := B)]; rfl

lemma VRelE.sum_eq {A B} {ρ : SemEnv} :
    VRelE (A ⨁ B) ρ = fun i W v₁ v₂ =>
      (∃ a₁ a₂, v₁ = .in1 a₁ ∧ v₂ = .in1 a₂ ∧ VRelE A ρ i W a₁ a₂) ∨
      (∃ b₁ b₂, v₁ = .in2 b₁ ∧ v₂ = .in2 b₂ ∧ VRelE B ρ i W b₁ b₂) := by
  funext i; rw [VRelE.eq_levelStep, VRelE.eq_levelStep (A := A), VRelE.eq_levelStep (A := B)]; rfl

lemma VRelE.arr_eq {A B} {ρ : SemEnv} :
    VRelE (A ⟶ B) ρ = Rel.arr Frame.std ((A ⟶ B).substAll ρ.types) (VRelE A ρ) (VRelE B ρ) := by
  funext i
  rw [VRelE.eq_levelStep]
  exact Rel.arr_congr (VRelE.frame_eqUpTo i) VRelE.upto_eq VRelE.upto_eq

lemma VRelE.chan_eq {A : Typ} {ρ : SemEnv} :
    VRelE (.chan A) ρ = fun _ W v₁ v₂ =>
      ∃ κ₁ κ₂, v₁.val = .chan κ₁ ∧ v₂.val = .chan κ₂ ∧ W.ρ κ₁ κ₂ ∧
        W.Δ₁.lookup κ₁ = some (A.substAll ρ.types) ∧ W.Δ₂.lookup κ₂ = some (A.substAll ρ.types) := by
  funext i; rw [VRelE.eq_levelStep]; rfl

lemma VRelE.sig_eq {B : Typ} {ρ : SemEnv} :
    VRelE (.sig B) ρ = Rel.sig (B.substAll ρ.types) (VRelE B ρ) := by
  funext i
  rw [VRelE.eq_levelStep]
  exact Rel.sig_congr (VRelE.upto_eq i le_rfl)

lemma VRelE.delayA_eq {A : Typ} {ρ : SemEnv} :
    VRelE (Ⓐ A) ρ = Rel.laterA Frame.std (A.substAll ρ.types) (VRelE A ρ) := by
  funext i
  rw [VRelE.eq_levelStep]
  exact Rel.laterA_congr (VRelE.frame_eqUpTo i) fun _ h => VRelE.lower_lt h

lemma VRelE.delayE_eq {A : Typ} {ρ : SemEnv} :
    VRelE (Ⓔ A) ρ = Rel.laterE Frame.std (A.substAll ρ.types) (VRelE A ρ) := by
  funext i
  rw [VRelE.eq_levelStep]
  exact Rel.laterE_congr (VRelE.frame_eqUpTo i) fun _ h => VRelE.lower_lt h

lemma VRelE.var_eq {n} {ρ : SemEnv} :
    VRelE (.var n) ρ = fun i W v₁ v₂ => ∃ E, ρ[n]? = some E ∧ E.rel i W v₁ v₂ := by
  funext i; rw [VRelE.eq_levelStep]; rfl

lemma VRelE.var_def {n} {ρ : SemEnv} {i W} {v₁ v₂ : MVal} :
    VRelE (.var n) ρ i W v₁ v₂ ↔ ∃ E, ρ[n]? = some E ∧ E.rel i W v₁ v₂ := by
  rw [VRelE.var_eq]

/-- Values related at `μ F` imply `μ F` is well formed. -/
lemma VRelE.mu_wf {F} {ρ : SemEnv} {i W} {v₁ v₂ : MVal} :
    VRelE (μ F) ρ i W v₁ v₂ → (μ F).Wf ρ.length := by
  rw [VRelE.eq_levelStep]; exact fun h => h.1

/-- The relation at closed types: the empty environment. -/
def VRel (i : Nat) (A : Typ) (W : World) (v₁ v₂ : MVal) : Prop := VRelE A [] i W v₁ v₂

/-- **Stored tails** related once at `i`, owning `o₁` and `o₂`. -/
def OwnRel (i : Nat) (A : Typ) (W : World) (o₁ o₂ : Option Loc) (v₁ v₂ : MVal) : Prop :=
  Once relStd i A W o₁ o₂ v₁ v₂

/-- Stored tails related once that own no signal. -/
def OnceRel (i : Nat) (A : Typ) (W : World) (v₁ v₂ : MVal) : Prop := OwnRel i A W none none v₁ v₂

/-- **Well-formed worlds** at index `i`. -/
def World.Wf (i : Nat) (W : World) : Prop := WfW relStd i W

/-- **Tick worlds** at index `i`: a reactive step re-establishing every island at `i`. -/
abbrev Tick (i : Nat) (W : World) (τ : TickEv) (W' : World) : Prop :=
  TickW (relStd i) (World.Wf i) W τ W'

/-- **A result** from `W`: a future world, well formed at `i`, adding only what is new on
both sides. -/
abbrev World.Ext (i : Nat) (W W' : World) : Prop := World.ExtW (World.Wf i) W W'

/-- The term relation: both terms evaluate to related values in a result of the world. -/
def TRel (i : Nat) (A : Typ) (W : World) (s t : Term) : Prop :=
  (VRelE A []).term Frame.std i W s t

-----------------------------
-- Unfolding the relation --
-----------------------------

/-! At the empty environment the recorded substitutions are the identity. -/

lemma VRelE.nil_arr {A B} :
    VRelE (A ⟶ B) [] = Rel.arr Frame.std (A ⟶ B) (VRelE A []) (VRelE B []) := by
  rw [VRelE.arr_eq, SemEnv.types_nil, Typ.substAll_nil]

lemma VRelE.nil_sig {B} : VRelE (.sig B) [] = Rel.sig B (VRelE B []) := by
  rw [VRelE.sig_eq, SemEnv.types_nil, Typ.substAll_nil]

lemma VRelE.nil_delayA {A} : VRelE (Ⓐ A) [] = Rel.laterA Frame.std A (VRelE A []) := by
  rw [VRelE.delayA_eq, SemEnv.types_nil, Typ.substAll_nil]

lemma VRelE.nil_delayE {A} : VRelE (Ⓔ A) [] = Rel.laterE Frame.std A (VRelE A []) := by
  rw [VRelE.delayE_eq, SemEnv.types_nil, Typ.substAll_nil]

lemma VRel.unit_def {i W} {v₁ v₂ : MVal} :
    VRel i 𝟭 W v₁ v₂ ↔ v₁.val = .unit ∧ v₂.val = .unit := by rw [VRel, VRelE.unit_eq]

lemma VRel.prod_def {i A B W} {v₁ v₂ : MVal} :
    VRel i (A ⨂ B) W v₁ v₂ ↔ ∃ a₁ a₂ b₁ b₂,
      v₁ = .pair a₁ b₁ ∧ v₂ = .pair a₂ b₂ ∧ VRel i A W a₁ a₂ ∧ VRel i B W b₁ b₂ := by
  rw [VRel, VRelE.prod_eq]; rfl

lemma VRel.sum_def {i A B W} {v₁ v₂ : MVal} :
    VRel i (A ⨁ B) W v₁ v₂ ↔
      (∃ a₁ a₂, v₁ = .in1 a₁ ∧ v₂ = .in1 a₂ ∧ VRel i A W a₁ a₂) ∨
      (∃ b₁ b₂, v₁ = .in2 b₁ ∧ v₂ = .in2 b₂ ∧ VRel i B W b₁ b₂) := by
  rw [VRel, VRelE.sum_eq]; rfl

/-- Injections, and pairs, of related values are related. -/
lemma VRel.in1 {i A B W} {v₁ v₂ : MVal} : VRel i A W v₁ v₂ →
    VRel i (A ⨁ B) W (MVal.in1 v₁) (MVal.in1 v₂) :=
  fun V => VRel.sum_def.mpr (.inl ⟨_, _, rfl, rfl, V⟩)

lemma VRel.in2 {i A B W} {v₁ v₂ : MVal} : VRel i B W v₁ v₂ →
    VRel i (A ⨁ B) W (MVal.in2 v₁) (MVal.in2 v₂) :=
  fun V => VRel.sum_def.mpr (.inr ⟨_, _, rfl, rfl, V⟩)

lemma VRel.pair {i A B W} {u₁ u₂ v₁ v₂ : MVal} : VRel i A W u₁ u₂ → VRel i B W v₁ v₂ →
    VRel i (A ⨂ B) W (MVal.pair u₁ v₁) (MVal.pair u₂ v₂) :=
  fun U V => VRel.prod_def.mpr ⟨_, _, _, _, rfl, rfl, U, V⟩

lemma VRel.arr_def {i A B W} {v₁ v₂ : MVal} :
    VRel i (A ⟶ B) W v₁ v₂ ↔ ∃ t₁ t₂,
      v₁ = .lam t₁ ∧ v₂ = .lam t₂ ∧
      (⊢[W.Δ₁, W.ε₁.now.type] Term.lam t₁ ⦂ A ⟶ B) ∧ (⊢[W.Δ₂, W.ε₂.now.type] Term.lam t₂ ⦂ A ⟶ B) ∧
      (∀ j, j ≤ i → ∀ W', W.le W' → W'.Wf j → ∀ u₁ u₂, VRel j A W' u₁ u₂ →
        TRel j B W' (t₁.sub u₁.val) (t₂.sub u₂.val)) ∧
      (∀ j, j < i → ∀ τ W', Tick j W τ W' → VRel j (A ⟶ B) W' v₁ v₂) := by
  simp only [VRel, TRel, VRelE.nil_arr]; rw [Rel.arr]; rfl

lemma VRel.chan_def {i A W} {v₁ v₂ : MVal} :
    VRel i (.chan A) W v₁ v₂ ↔ ∃ κ₁ κ₂, v₁.val = .chan κ₁ ∧ v₂.val = .chan κ₂ ∧ W.ρ κ₁ κ₂ ∧
      W.Δ₁.lookup κ₁ = some A ∧ W.Δ₂.lookup κ₂ = some A := by
  rw [VRel, VRelE.chan_eq, SemEnv.types_nil, Typ.substAll_nil]

lemma VRel.sig_def {i B W} {v₁ v₂ : MVal} :
    VRel i (.sig B) W v₁ v₂ ↔ ∃ l₁ l₂ s₁ s₂,
      v₁ = .loc l₁ ∧ v₂ = .loc l₂ ∧
      W.ε₁.now.lookup l₁ = some s₁ ∧ W.ε₂.now.lookup l₂ = some s₂ ∧
      s₁.type = B ∧ s₂.type = B ∧
      VRel i B W s₁.head s₂.head ∧ W.Linked B (MVal.tail l₁) (MVal.tail l₂) := by
  simp only [VRel, VRelE.nil_sig]; rfl

lemma VRel.delayA_def {i A W} {v₁ v₂ : MVal} :
    VRel i (Ⓐ A) W v₁ v₂ ↔ ∃ t₁ t₂,
      v₁ = .delay t₁ ∧ v₂ = .delay t₂ ∧
      (⊢[W.Δ₁, W.ε₁.now.type] t₁ ⦂ A) ∧ (⊢[W.Δ₂, W.ε₂.now.type] t₂ ⦂ A) ∧
      ∀ j, j < i → ∀ τ W', Tick j W τ W' →
        TRel j A W' t₁ t₂ ∧ VRel j (Ⓐ A) W' v₁ v₂ := by
  simp only [VRel, TRel, VRelE.nil_delayA]; rw [Rel.laterA]; rfl

lemma VRel.delayA_zero_def {A W} {v₁ v₂ : MVal} :
    VRel 0 (Ⓐ A) W v₁ v₂ ↔ ∃ t₁ t₂,
      v₁ = .delay t₁ ∧ v₂ = .delay t₂ ∧
      (⊢[W.Δ₁, W.ε₁.now.type] t₁ ⦂ A) ∧ (⊢[W.Δ₂, W.ε₂.now.type] t₂ ⦂ A) := by
  rw [VRel.delayA_def]
  simp only [Nat.not_lt_zero, false_implies, implies_true, and_true]

lemma VRel.delayE_def {i A W} {v₁ v₂ : MVal} :
    VRel i (Ⓔ A) W v₁ v₂ ↔
      (⊢[W.Δ₁, W.ε₁.now.type] v₁.val ⦂ Ⓔ A) ∧ (⊢[W.Δ₂, W.ε₂.now.type] v₂.val ⦂ Ⓔ A) ∧
      ∀ j, j < i → ∀ τ W', Tick j W τ W' →
        (v₁.tickedOn W'.ε₁.now τ.ev₁ = v₂.tickedOn W'.ε₂.now τ.ev₂) ∧
        (∀ e₁ e₂, τ = .both e₁ e₂ → v₁.ticked W'.ε₁.now e₁.chan = true →
          ∃ w₁ w₂ W'', World.Ext j W' W'' ∧
            (v₁, W'.ε₁) [e₁]⇘ (w₁, W''.ε₁) ∧ (v₂, W'.ε₂) [e₂]⇘ (w₂, W''.ε₂) ∧
            VRel j A W'' w₁ w₂) ∧
        VRel j (Ⓔ A) W' v₁ v₂ := by
  simp only [VRel, VRelE.nil_delayE]; rw [Rel.laterE]; rfl

lemma OwnRel_def {i A W o₁ o₂} {v₁ v₂ : MVal} :
    OwnRel i A W o₁ o₂ v₁ v₂ ↔
      (⊢[W.Δ₁, W.ε₁.now.type] v₁.val ⦂ Ⓔ A) ∧ (⊢[W.Δ₂, W.ε₂.now.type] v₂.val ⦂ Ⓔ A) ∧
      ∀ j, j < i → ∀ τ P M A₁ A₂, Tick j W τ P → Seen (Tick j) W o₁ o₂ τ P M A₁ A₂ →
        (v₁.tickedOn P.ε₁.now τ.ev₁ = v₂.tickedOn P.ε₂.now τ.ev₂) ∧
        (∀ e₁ e₂, τ = .both e₁ e₂ → v₁.ticked P.ε₁.now e₁.chan = true →
          ∃ w₁ w₂ P', World.ExtK (World.Wf j) M A₁ A₂ o₁ o₂ P P' ∧
            (v₁, P.ε₁) [e₁]⇘ (w₁, P'.ε₁) ∧ (v₂, P.ε₂) [e₂]⇘ (w₂, P'.ε₂) ∧
            VRel j A P' w₁ w₂) ∧
        (v₁.tickedOn P.ε₁.now τ.ev₁ = false →
          ∃ o₁' o₂', Pass M A₁ A₂ o₁ o₂ o₁' o₂' ∧ OwnRel j A P o₁' o₂' v₁ v₂) := by
  rw [OwnRel, Once_def]; rfl

/-- Stored tails that own nothing, unfolded without `Seen`/`Pass`. -/
lemma OnceRel_def {i A W} {v₁ v₂ : MVal} :
    OnceRel i A W v₁ v₂ ↔
      (⊢[W.Δ₁, W.ε₁.now.type] v₁.val ⦂ Ⓔ A) ∧ (⊢[W.Δ₂, W.ε₂.now.type] v₂.val ⦂ Ⓔ A) ∧
      ∀ j, j < i → ∀ τ W', Tick j W τ W' →
        (v₁.tickedOn W'.ε₁.now τ.ev₁ = v₂.tickedOn W'.ε₂.now τ.ev₂) ∧
        (∀ e₁ e₂, τ = .both e₁ e₂ → v₁.ticked W'.ε₁.now e₁.chan = true →
          ∃ w₁ w₂ W'', World.Ext j W' W'' ∧
            (v₁, W'.ε₁) [e₁]⇘ (w₁, W''.ε₁) ∧ (v₂, W'.ε₂) [e₂]⇘ (w₂, W''.ε₂) ∧
            VRel j A W'' w₁ w₂) ∧
        (v₁.tickedOn W'.ε₁.now τ.ev₁ = false → OnceRel j A W' v₁ v₂) := by
  rw [OnceRel, OwnRel_def]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h j hj τ W' T => ?_,
    fun h j hj τ P M A₁ A₂ T _ => ?_⟩
  · obtain ⟨ag, adv, pers⟩ := h j hj τ W' W' W'.ε₁ W'.ε₂ T (Seen.none T)
    refine ⟨ag, fun e₁ e₂ hτ ht => ?_, fun hf => ?_⟩
    · obtain ⟨w₁, w₂, W'', X, R₁, R₂, V⟩ := adv e₁ e₂ hτ ht
      exact ⟨w₁, w₂, W'', X.toExtW, R₁, R₂, V⟩
    · obtain ⟨o₁', o₂', hp, O⟩ := pers hf
      obtain ⟨rfl, rfl⟩ := hp.eq_none
      exact O
  · obtain ⟨ag, adv, pers⟩ := h j hj τ P T
    refine ⟨ag, fun e₁ e₂ hτ ht => ?_, fun hf => ⟨none, none, Pass.refl, pers hf⟩⟩
    obtain ⟨w₁, w₂, W'', X, R₁, R₂, V⟩ := adv e₁ e₂ hτ ht
    exact ⟨w₁, w₂, W'', X.toK, R₁, R₂, V⟩

@[simp] lemma VRel.var_def {i n W} {v₁ v₂ : MVal} :
    VRel i (.var n) W v₁ v₂ ↔ False := by simp [VRel, VRelE.var_def]

lemma TRel_def {i A W s t} : TRel i A W s t ↔
    ∃ (v₁ v₂ : MVal) (W' : World),
      (s, W.ε₁) ⇓ (v₁, W'.ε₁) ∧ (t, W.ε₂) ⇓ (v₂, W'.ε₂) ∧
      World.Ext i W W' ∧ VRel i A W' v₁ v₂ := by
  rw [TRel, Rel.term]; rfl

lemma TRel.intro {i A W W' s t} {v₁ v₂ : MVal} :
    (s, W.ε₁) ⇓ (v₁, W'.ε₁) → (t, W.ε₂) ⇓ (v₂, W'.ε₂) →
    World.Ext i W W' → VRel i A W' v₁ v₂ → TRel i A W s t :=
  fun R₁ R₂ X V => TRel_def.mpr ⟨v₁, v₂, W', R₁, R₂, X, V⟩

lemma TRel.elim {i A W s t} : TRel i A W s t →
    ∃ (v₁ v₂ : MVal) (W' : World),
      (s, W.ε₁) ⇓ (v₁, W'.ε₁) ∧ (t, W.ε₂) ⇓ (v₂, W'.ε₂) ∧
      World.Ext i W W' ∧ VRel i A W' v₁ v₂ :=
  fun h => TRel_def.mp h

/-- Related values are related as terms. -/
lemma VRel.toTRel {i A W} {v₁ v₂ : MVal} : VRel i A W v₁ v₂ → W.Wf i → TRel i A W v₁.val v₂.val :=
  fun V hW => TRel.intro (W' := W) (.value v₁.property) (.value v₂.property) (World.ExtW.refl hW) V

lemma Rel.term.intro {F : Frame} {R : Rel} {i W W' s t} {v₁ v₂ : MVal} :
    (s, W.ε₁) ⇓ (v₁, W'.ε₁) → (t, W.ε₂) ⇓ (v₂, W'.ε₂) →
    World.ExtW (F.wf i) W W' → R i W' v₁ v₂ → R.term F i W s t :=
  fun R₁ R₂ X V => ⟨v₁, v₂, W', R₁, R₂, X, V⟩

---------------------------------
-- Contexts and open equations --
---------------------------------

/-- Closing substitutions of machine values, related pointwise. -/
inductive CRel : Nat → Ctx → World → List Term → List Term → Prop
  | nil {i W} : CRel i [] W [] []
  | cons {i A Γ W} {u₁ u₂ : Term} {p₁ : IsMValue u₁} {p₂ : IsMValue u₂} {γ₁ γ₂} :
      VRel i A W ⟨u₁, p₁⟩ ⟨u₂, p₂⟩ → CRel i Γ W γ₁ γ₂ →
      CRel i (A :: Γ) W (u₁ :: γ₁) (u₂ :: γ₂)

/-- Two terms related at every index up to `i`, in every well-formed world over `Δ`, under
closing substitutions related by `R` (not necessarily values). -/
def LogEqR (Δ : ChanCtx) (R : Nat → World → List Term → List Term → Prop) (i : Nat)
    (s t : Term) (A : Typ) : Prop :=
  ∀ j, j ≤ i → ∀ W, W.Wf j → W.Over Δ → ∀ γ₁ γ₂, R j W γ₁ γ₂ →
    TRel j A W (s.subs γ₁ 0) (t.subs γ₂ 0)

/-- The semantics of an open equation at one index: `LogEqR` under `CRel`. -/
def LogEq (Δ : ChanCtx) (Γ : Ctx) (i : Nat) (s t : Term) (A : Typ) : Prop :=
  LogEqR Δ (fun j W => CRel j Γ W) i s t A

/-- A chain of `R`-links, each middle term satisfying `T`. -/
inductive Chain (R : Term → Term → Prop) (T : Term → Prop) : Term → Term → Prop
  | single {s t} : R s t → Chain R T s t
  | step {s t u} : R s t → T t → Chain R T t u → Chain R T s u

namespace Chain

variable {R R' : Term → Term → Prop} {T T' : Term → Prop}

/-- Chains compose, through a term satisfying `T`. -/
lemma trans {s t u} : Chain R T s t → T t → Chain R T t u → Chain R T s u := by
  intro h
  induction h with
  | single h => exact fun T h' => .step h T h'
  | step h T _ ih => exact fun T' h' => .step h T (ih T' h')

/-- A chain of a symmetric relation is reversed link by link. -/
lemma symm {s t} : Chain R T s t → T s → (∀ {s t}, R s t → R t s) → Chain R T t s := by
  intro h Ts hR
  induction h with
  | single h => exact .single (hR h)
  | step h T _ ih => exact (ih T).trans T (.single (hR h))

/-- A chain whose ends satisfy `T` is mapped by `F` link by link. -/
lemma map {F : Term → Term} {s t} : Chain R T s t → T s → T t →
    (∀ {s t}, T s → T t → R s t → R' (F s) (F t)) → (∀ {s}, T s → T' (F s)) →
    Chain R' T' (F s) (F t) := by
  intro h Ts Tt hF hT
  induction h with
  | single h => exact .single (hF Ts Tt h)
  | step h Tm _ ih => exact .step (hF Ts Tm h) (hT Tm) (ih Tm Tt)

end Chain

/-- Chains of `LogEq` through well-typed terms: what the theory is valid in (the relation
cannot supply the middle term of `trans`). -/
abbrev LogEq.Plus (Δ : ChanCtx) (Γ : Ctx) (i : Nat) (s t : Term) (A : Typ) : Prop :=
  Chain (LogEq Δ Γ i · · A) (Γ ⊢[Δ] · ⦂ A) s t

end Equality
