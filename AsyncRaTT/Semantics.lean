import AsyncRaTT.Substitution
import AsyncRaTT.Typing
import Rizzo.AList
import Mathlib.Data.Finset.Basic

/-!
The operational semantics of Async RaTT: evaluation (Fig. 6 of the paper)
and reactive semantics (Fig. 7). No pull channels, hence no input buffer;
locations carry their clock, so allocation is deterministic; a
`ReactStep` combines the input transition with the output transitions.
-/

namespace AsyncRaTT

-----------
-- Heaps --
-----------

/-- Heaps map locations to (delayed) terms. -/
abbrev Heap : Type := AList (fun _ : Loc => Term)

/-- An index that is larger than the index of every location in the heap. -/
def Heap.nextIdx (η : Heap) : Nat := (η.keys.map Loc.idx).foldr max 0 + 1

lemma Heap.idx_lt_nextIdx {η : Heap} : l ∈ η → l.idx < η.nextIdx := by
  intro M
  have : ∀ xs : List Loc, l ∈ xs → l.idx ≤ (xs.map Loc.idx).foldr max 0 := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih => intro M; rcases List.mem_cons.mp M with rfl | M <;> simp [*]
  exact Nat.lt_succ_of_le (this _ (AList.mem_keys.mpr M))

/-- The part of the heap whose locations satisfy `p`. -/
def Heap.restrict (η : Heap) (p : Loc → Prop) [DecidablePred p] : Heap :=
  ⟨η.entries.filter (fun e => decide (p e.1)), η.nodupKeys.sublist List.filter_sublist⟩

------------
-- Stores --
------------

/-- A store `ηL` or `ηN ⟨κ ↦ w⟩ ηL`, where the now heap `ηN` holds the
computations resumable after `κ` received `w`. The paper's
`dom(ηN) ∩ dom(ηL) = ∅` is an invariant of reachable stores, not imposed. -/
inductive Store : Type where
  /-- The store `ηL`. -/
  | later : Heap → Store
  /-- The store `ηN ⟨κ ↦ w⟩ ηL`. -/
  | tick : Heap → Chan → Term → Heap → Store

/-- Garbage collection removes the now heap and the tick. -/
def Store.gc : Store → Heap
  | .later ηL | .tick _ _ _ ηL => ηL

def Store.nextIdx : Store → Nat
  | .later ηL => ηL.nextIdx
  | .tick ηN _ _ ηL => max ηN.nextIdx ηL.nextIdx

/-- A location with clock `Θ` that is fresh for the store `σ`. -/
def Store.fresh (σ : Store) (Θ : Finset Chan) : Loc := ⟨Θ, σ.nextIdx⟩

/-- Store `t` at location `l` in the later heap of `σ`. -/
def Store.allocLater (σ : Store) (l : Loc) (t : Term) : Store :=
  match σ with
  | .later ηL => .later (ηL.insert l t)
  | .tick ηN κ w ηL => .tick ηN κ w (ηL.insert l t)

/-- `[η]κ∈ ⟨κ ↦ w⟩ [η]κ∉`: the store after `κ` received `w`. -/
def Heap.tick (η : Heap) (κ : Chan) (w : Term) : Store :=
  .tick (η.restrict (κ ∈ ·.clock)) κ w (η.restrict (κ ∉ ·.clock))

/-- Extension of stores by allocation. -/
inductive Store.le : Store → Store → Prop where
  | later : ηL.le ηL' → Store.le (.later ηL) (.later ηL')
  | tick : ηN.le ηN' → ηL.le ηL' → Store.le (.tick ηN κ w ηL) (.tick ηN' κ w ηL')

lemma Store.fresh_not_mem_gc (σ : Store) (Θ : Finset Chan) : σ.fresh Θ ∉ σ.gc := by
  intro M
  have := Heap.idx_lt_nextIdx M
  cases σ <;> simp [Store.fresh, Store.nextIdx, Store.gc] at *

lemma Store.le.refl : ∀ σ : Store, σ.le σ
  | .later _ => .later (AList.refl _)
  | .tick .. => .tick (AList.refl _) (AList.refl _)

lemma Store.le.trans {σ σ' σ'' : Store} : σ.le σ' → σ'.le σ'' → σ.le σ'' := by
  intro h h'
  cases h <;> cases h' <;> constructor <;> apply AList.le.trans <;> assumption

lemma Store.le.gc {σ σ' : Store} : σ.le σ' → σ.gc.le σ'.gc := by
  intro h; cases h <;> assumption

lemma Store.le.allocLater {σ : Store} {t} : σ.le (σ.allocLater (σ.fresh Θ) t) := by
  have F := σ.fresh_not_mem_gc Θ
  cases σ <;> simp only [Store.allocLater, Store.gc] at * <;> constructor <;>
    first
    | exact AList.refl _
    | simp [AList.le, List.kerase_of_notMem_keys (AList.mem_keys.not.mp F)]

@[simp] lemma Store.allocLater_gc {σ : Store} {l t} :
    (σ.allocLater l t).gc = σ.gc.insert l t := by
  cases σ <;> rfl

/-- The term stored by `allocLater` is found in the later heap. -/
lemma Store.lookup_allocLater {σ : Store} {l t} :
    (σ.allocLater l t).gc.lookup l = some t := by
  rw [Store.allocLater_gc]; exact AList.lookup_insert ..

lemma Heap.lookup_restrict {η : Heap} {p : Loc → Prop} [DecidablePred p] :
    p l → (η.restrict p).lookup l = η.lookup l := by
  intro hp
  refine Option.ext fun t => ?_
  simp only [← Option.mem_def, AList.mem_lookup_iff, Heap.restrict, List.mem_filter, hp,
    decide_true, and_true]

@[simp] lemma Heap.tick_gc {η : Heap} : (η.tick κ w).gc = η.restrict (κ ∉ ·.clock) := rfl

/-- A tick on `κ` in any larger store is still a tick on `κ`. -/
lemma Store.tick_le_inv {ηN ηL σ' κ w} :
    (Store.tick ηN κ w ηL).le σ' → ∃ ηN' ηL', σ' = .tick ηN' κ w ηL' := by
  intro h; cases h; exact ⟨_, _, rfl⟩

/-- A later-heap location `l` with `κ ∈ cl(l)` is in the now heap after a
tick on `κ`. -/
lemma Store.lookup_tick {σ σ' : Store} {η : Heap} :
    σ.gc.lookup l = some t → κ ∈ l.clock → σ.gc.le η → (η.tick κ w).le σ' →
    ∃ ηN ηL, σ' = .tick ηN κ w ηL ∧ ηN.lookup l = some t := by
  intro hl hκ hη hσ'
  cases hσ' with
  | tick hN _ =>
    refine ⟨_, _, rfl, AList.le.lookup hN ?_⟩
    rw [Heap.lookup_restrict hκ]
    exact AList.le.lookup hη hl

-------------------------------
-- Clocks of runtime values  --
-------------------------------

/-- The clock `|cl(v)|` of a closed value `v ⦂ Ⓔ A` (a location or `wait κ`). -/
def Term.clockOf : Term → Finset Chan
  | .loc l => l.clock
  | .wait κ => {κ}
  | _ => ∅

/-- The clock `|θ|` of a closed clock expression `θ`. -/
def ClockExp.clockOf : ClockExp → Finset Chan
  | .cl v => v.clockOf
  | .union θ θ' => θ.clockOf ∪ θ'.clockOf

--------------------------------------------
-- The evaluation semantics               --
-- (Fig. 6)                               --
--------------------------------------------

/-- The closed term `t` evaluates in store `σ` to value `v` and store `σ'`. -/
inductive Eval : Term → Store → Term → Store → Prop where
  | value : v.IsValue → Eval v σ v σ
  | suc : Eval t σ v σ' → Eval (.suc t) σ (.suc v) σ'
  | recNatZero : Eval u σ .zero σ' → Eval s σ' v σ'' → Eval (.recNat A s t u) σ v σ''
  /-- In `t`, `var 0` is the recursive result and `var 1` the predecessor. -/
  | recNatSuc : Eval u σ (.suc v) σ' → Eval (.recNat A s t v) σ' v' σ'' →
      Eval (t.subst [v', v] 0) σ'' w σ''' → Eval (.recNat A s t u) σ w σ'''
  | app : Eval s σ (.lam s') σ' → Eval t σ' v σ'' → Eval (s'.subst [v] 0) σ'' w σ''' →
      Eval (.app s t) σ w σ'''
  | pair : Eval s σ v σ' → Eval t σ' w σ'' → Eval (.pair s t) σ (.pair v w) σ''
  | pr1 : Eval t σ (.pair v w) σ' → Eval (.pr1 t) σ v σ'
  | pr2 : Eval t σ (.pair v w) σ' → Eval (.pr2 t) σ w σ'
  | in1 : Eval t σ v σ' → Eval (.in1 t) σ (.in1 v) σ'
  | in2 : Eval t σ v σ' → Eval (.in2 t) σ (.in2 v) σ'
  | case1 : Eval t σ (.in1 v) σ' → Eval (t₁.subst [v] 0) σ' w σ'' → Eval (.case t t₁ t₂) σ w σ''
  | case2 : Eval t σ (.in2 v) σ' → Eval (t₂.subst [v] 0) σ' w σ'' → Eval (.case t t₁ t₂) σ w σ''
  | letin : Eval s σ v σ' → Eval (t.subst [v] 0) σ' w σ'' → Eval (.letin s t) σ w σ''
  | delay : Eval (.delay θ t) σ (.loc (σ.fresh θ.clockOf)) (σ.allocLater (σ.fresh θ.clockOf) t)
  | never : Eval .never σ (.loc (σ.fresh ∅)) σ
  | advWait : Eval (.adv (.wait κ)) (.tick ηN κ w ηL) w (.tick ηN κ w ηL)
  | advLoc : ηN.lookup l = some t → Eval t (.tick ηN κ w ηL) v σ' →
      Eval (.adv (.loc l)) (.tick ηN κ w ηL) v σ'
  | select1 : κ ∈ v₁.clockOf → κ ∉ v₂.clockOf → Eval (.adv v₁) (.tick ηN κ w ηL) u σ' →
      Eval (.select v₁ v₂) (.tick ηN κ w ηL) (.in1 (.in1 (.pair u v₂))) σ'
  | select2 : κ ∉ v₁.clockOf → κ ∈ v₂.clockOf → Eval (.adv v₂) (.tick ηN κ w ηL) u σ' →
      Eval (.select v₁ v₂) (.tick ηN κ w ηL) (.in1 (.in2 (.pair v₁ u))) σ'
  | select3 : κ ∈ v₁.clockOf → κ ∈ v₂.clockOf → Eval (.adv v₁) (.tick ηN κ w ηL) u₁ σ' →
      Eval (.adv v₂) σ' u₂ σ'' → Eval (.select v₁ v₂) (.tick ηN κ w ηL) (.in2 (.pair u₁ u₂)) σ''
  | advA : Eval (t.subst [.dfix t] 0) σ v σ' → Eval (.advA (.dfix t)) σ v σ'
  | fix : Eval (t.subst [.dfix t] 0) σ v σ' → Eval (.fix t) σ v σ'
  | unbox : Eval t σ (.box t') σ' → Eval t' σ' v σ'' → Eval (.unbox t) σ v σ''
  | into : Eval t σ v σ' → Eval (.into A t) σ (.into A v) σ'
  | out : Eval t σ (.into A v) σ' → Eval (.out t) σ v σ'

/-- Evaluation only extends the store. -/
lemma Eval.incr : Eval t σ v σ' → σ.le σ' := by
  intro R
  induction R with
  | value | never | advWait => exact Store.le.refl _
  | delay => exact Store.le.allocLater
  | suc _ ih | pr1 _ ih | pr2 _ ih | in1 _ ih | in2 _ ih | into _ ih | out _ ih | advA _ ih
  | fix _ ih | advLoc _ _ ih | select1 _ _ _ ih | select2 _ _ _ ih => exact ih
  | recNatZero _ _ ih₁ ih₂ | pair _ _ ih₁ ih₂ | case1 _ _ ih₁ ih₂ | case2 _ _ ih₁ ih₂
  | letin _ _ ih₁ ih₂ | unbox _ _ ih₁ ih₂ | select3 _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | recNatSuc _ _ _ ih₁ ih₂ ih₃ | app _ _ _ ih₁ ih₂ ih₃ => exact (ih₁.trans ih₂).trans ih₃

-----------------------------------------
-- The reactive semantics              --
-- (Fig. 7)                            --
-----------------------------------------

/-- An input value `κ ↦ v` received on the push channel `κ`. -/
structure Event : Type where
  chan : Chan
  val : Term

/-- The channel has a value type and the value is a closed value of it. -/
def Event.WellTyped (Δ : ChanCtx) (e : Event) : Prop :=
  ∃ A, Δ.lookup e.chan = some A ∧ A.IsValueType ∧ e.val.IsValue ∧ ⊪[Δ] e.val ⦂ A

/-- Machine state: one location per output signal (its next value), and
the heap. -/
abbrev State : Type := List Loc × Heap

/-- Decomposes a program's value `w` into the current output values `vs`
and the locations `ls` of their tails. Tails must be locations, not
`wait κ`: this relies on input channels having value types. -/
inductive SigsVal : Term → List Term → List Loc → Prop where
  | unit : SigsVal .unit [] []
  | sig : SigsVal (.into A (.pair v (.loc l))) [v] [l]
  | pair : SigsVal w vs ls → SigsVal w' vs' ls' →
      SigsVal (.pair w w') (vs ++ vs') (ls ++ ls')

/-- Initialisation: the program evaluates to signals whose current values
`vs` are the initial outputs. -/
inductive InitStep : Term → List Term → State → Prop where
  | init : Eval t (.later ∅) w σ → SigsVal w vs ls → InitStep t vs (ls, σ.gc)

/-- Output transitions: the signals whose clock contains `κ` are advanced
left to right (output `some v`), the others are skipped (`none`). -/
inductive ReactSigs (κ : Chan) :
    Store → List Loc → List (Option Term) → List Loc → Store → Prop where
  | nil : ReactSigs κ σ [] [] [] σ
  | skip : κ ∉ l.clock → ReactSigs κ σ ls os ls' σ' →
      ReactSigs κ σ (l :: ls) (none :: os) (l :: ls') σ'
  | compute : κ ∈ l.clock → Eval (.adv (.loc l)) σ (.into A (.pair v (.loc l₁))) σ₁ →
      ReactSigs κ σ₁ ls os ls' σ' →
      ReactSigs κ σ (l :: ls) (some v :: os) (l₁ :: ls') σ'

/-- The output transitions only extend the store. -/
lemma ReactSigs.incr : ReactSigs κ σ ls os ls' σ' → σ.le σ' := by
  intro R
  induction R with
  | nil => exact Store.le.refl _
  | skip _ _ ih => exact ih
  | compute _ E _ ih => exact E.incr.trans ih

/-- An input transition for `e` followed by the output transitions. -/
inductive ReactStep : State → Event → List (Option Term) → State → Prop where
  | react : ReactSigs e.chan (η.tick e.chan e.val) ls os ls' σ →
      ReactStep (ls, η) e os (ls', σ.gc)

/-- Running `t` on the events `es` (**in reverse order**) yields state `s`,
latest outputs `vs`, and `bs`, which outputs the last event updated. -/
inductive Steps : Term → List Event → List Term → List Bool → State → Prop where
  | init : InitStep t vs s → Steps t [] vs (List.replicate vs.length false) s
  | react : Steps t es vs bs s → ReactStep s e os s' →
      Steps t (e :: es) (List.zipWith (fun o v => o.getD v) os vs) (os.map Option.isSome) s'

/-- A run on the events `es` (**in reverse order**) with the outputs `Os` of
its transitions, latest first; the initialisation outputs every channel. -/
inductive Run : Term → List Event → List (List (Option Term)) → State → Prop where
  | init : InitStep t vs s → Run t [] [vs.map some] s
  | react : Run t es Os s → ReactStep s e os s' → Run t (e :: es) (os :: Os) s'

/-- The latest value among the outputs `Os` (latest first) on output channel `i`. -/
def latestOut : List (List (Option Term)) → Nat → Option Term
  | [], _ => none
  | O :: Os, i => O[i]?.join.or (latestOut Os i)

/-- `Steps` records the latest outputs of a run and which of them its last
transition produced. -/
lemma Run.steps : Run t es Os s → ∃ vs bs O Os', Steps t es vs bs s ∧ Os = O :: Os' ∧
    (∀ i < vs.length, latestOut Os i = vs[i]?) ∧
    bs = if es = [] then O.map (fun _ => false) else O.map Option.isSome := by
  intro R
  induction R with
  | init I =>
    refine ⟨_, _, _, [], .init I, rfl, fun i hi => ?_, by simp⟩
    simp [latestOut, List.getElem?_eq_getElem hi]
  | react _ S ih =>
    rename_i os _ _
    obtain ⟨vs, bs, O, Os', St, rfl, hl, -⟩ := ih
    refine ⟨_, _, _, _, St.react S, rfl, fun i hi => ?_, by simp⟩
    simp only [List.length_zipWith, Nat.lt_min] at hi
    rw [latestOut, hl i hi.2, List.getElem?_zipWith, List.getElem?_eq_getElem hi.1,
      List.getElem?_eq_getElem hi.2]
    cases os[i] <;> simp_all

end AsyncRaTT
