import Rizzo.Util.Combinators
import AsyncRaTT.Typing

/-!
A type-preserving translation of Async RaTT into Rizzo. `□ A` becomes the
thunk type `𝟭 ⟶ A`, since Async RaTT re-evaluates a boxed term at each
`unbox` (see `AsyncRaTT.boxCex`). The key case is

  |delay_θ t| = delay (λ z₁ ... zₙ x. |t|) <*> z₁ <*> ... <*> zₙ *> |θ|

where `x` holds the tick's value and replaces the `adv`/`select` consuming
it, and the `zᵢ` are the variables with `adv∀ zᵢ` in `t`.
-/

open RizzoNotation

namespace ToRizzo

-----------------------
-- Translating types --
-----------------------

/-- Homomorphic, except that `□ A` becomes the thunk type `𝟭 ⟶ A`. -/
def trTyp : AsyncRaTT.Typ → Typ
  | .unit => 𝟭
  | .nat => NatTy
  | .prod A B => trTyp A ⨂ trTyp B
  | .sum A B => trTyp A ⨁ trTyp B
  | .arr A B => trTyp A ⟶ trTyp B
  | .later A => Ⓔ (trTyp A)
  | .always A => Ⓐ (trTyp A)
  | .box A => 𝟭 ⟶ trTyp A
  | .sig A => .sig (trTyp A)

lemma trTyp_closed (A : AsyncRaTT.Typ) : (trTyp A).Closed := by
  induction A <;> first | exact NatTy.closed | assumption | constructor <;> first | assumption | constructor

------------------------------------
-- Translating channel contexts   --
------------------------------------

def trChanCtx (Δ : AsyncRaTT.ChanCtx) : ChanCtx :=
  ⟨Δ.entries.entryMap trTyp, List.entryMap_NodupKeys _ _ Δ.nodupKeys⟩

lemma trChanCtx_lookup (Δ : AsyncRaTT.ChanCtx) (κ : Chan) :
    (trChanCtx Δ).lookup κ = (Δ.lookup κ).map trTyp := by
  simp [AList.lookup, trChanCtx, List.dlookup_entryMap]

------------------------------
-- Auxiliary Rizzo terms    --
------------------------------

/-- `select' : Ⓔ A → Ⓔ B → Ⓔ (((A × Ⓔ B) + (Ⓔ A × B)) + (A × B))`, as in
the paper. -/
termdef selectFn : Term :=
  λ s t . (λ r . case r of
      in1 r' . (case r' of in1 a . in1 (in1 (a, t)) | in2 b . in1 (in2 (s, b)))
    | in2 p . in2 p) ▹ select s t

------------------------------
-- Translating terms        --
------------------------------

/-- Moves variables out of a binder: drops `0`, decrements the rest. -/
def unlift (zs : List Nat) : List Nat := zs.filterMap fun | 0 => none | n + 1 => some n

mutual

/-- The `z` with `adv∀ z` in a term, outside `delay`, `box` and `fix`. -/
def advAVars : AsyncRaTT.Term → List Nat
  | .advA (.var z) => [z]
  | .var _ | .unit | .zero | .never | .wait _ | .adv _ | .select _ _ | .advA _ | .box _ | .fix _
  | .loc _ | .dfix _ => []
  | .suc t | .pr1 t | .pr2 t | .in1 t | .in2 t | .unbox t | .into _ t | .out t => advAVars t
  | .delay θ _ => advAVarsClock θ
  | .lam t => unlift (advAVars t)
  | .recNat _ s t u => advAVars s ++ unlift (unlift (advAVars t)) ++ advAVars u
  | .app s t | .pair s t => advAVars s ++ advAVars t
  | .case t t₁ t₂ => advAVars t ++ unlift (advAVars t₁) ++ unlift (advAVars t₂)
  | .letin s t => advAVars s ++ unlift (advAVars t)

/-- The variables `z` for which `adv∀ z` occurs in a clock expression. -/
def advAVarsClock : AsyncRaTT.ClockExp → List Nat
  | .cl t => advAVars t
  | .union θ θ' => advAVarsClock θ ++ advAVarsClock θ'

end

/-- Translation environment: `ρ` maps variables, `τ` holds the last tick's
value, `α z` holds the value of `adv∀ z` after the last tick. -/
structure TrEnv : Type where
  ρ : Nat → Nat
  α : Nat → Nat
  τ : Nat

def TrEnv.lift (e : TrEnv) : TrEnv := ⟨AsyncRaTT.Ren.lift e.ρ, AsyncRaTT.Ren.lift e.α, e.τ + 1⟩

/-- Under a Rizzo-only binder (the thunk `λ_. |t|` for `box t`). -/
def TrEnv.weaken (e : TrEnv) : TrEnv := ⟨fun x => e.ρ x + 1, fun z => e.α z + 1, e.τ + 1⟩

/-- For a `delay` body, binding the `adv∀` variables `zs` and the tick. -/
def TrEnv.enter (e : TrEnv) (zs : List Nat) : TrEnv :=
  ⟨fun x => e.ρ x + zs.length + 1, fun z => zs.reverse.idxOf z + 1, 0⟩

/-- In the body of a `delay`, `adv∀ z` is looked up among the values bound for `zs`. -/
lemma TrEnv.enter_α {e : TrEnv} {zs : List Nat} {z} {x : Y} {xs : List X} {f : X → Y} {Γ} :
    zs.reverse.idxOf z < xs.length →
    (x :: (xs.map f).reverse ++ Γ)[(e.enter zs).α z]? = xs.reverse[zs.reverse.idxOf z]?.map f := by
  intro h
  rw [TrEnv.enter, List.cons_append, List.getElem?_cons_succ, ← List.map_reverse,
    List.getElem?_append_left (by simpa using h), List.getElem?_map]

mutual

/-- The translation of terms; see the module doc for `delay`. -/
def tr (e : TrEnv) : AsyncRaTT.Term → Term
  | .var x => .var (e.ρ x)
  | .unit => .unit
  | .zero => Term.zero
  | .suc t => Term.succ (tr e t)
  | .recNat A s t u =>
    .app (.app (.app (Term.recNatFn (trTyp A)) (tr e s)) (.lam (.lam (tr e.lift.lift t)))) (tr e u)
  | .lam t => .lam (tr e.lift t)
  | .app s t => .app (tr e s) (tr e t)
  | .pair s t => .pair (tr e s) (tr e t)
  | .pr1 t => .pr1 (tr e t)
  | .pr2 t => .pr2 (tr e t)
  | .in1 t => .in1 (tr e t)
  | .in2 t => .in2 (tr e t)
  | .case t t₁ t₂ => .case (tr e t) (tr e.lift t₁) (tr e.lift t₂)
  | .letin s t => Term.letIn (tr e s) (tr e.lift t)
  | .delay θ t =>
    let zs := advAVars t
    .appE (zs.foldl (fun f z => .appA f (.var (e.ρ z)))
      (.delay (Term.nlam zs.length (.lam (tr (e.enter zs) t))))) (trClock e θ)
  | .adv _ => .var e.τ
  | .select _ _ => .var e.τ
  | .advA (.var z) => .var (e.α z)
  | .advA _ => .unit
  | .never => .never
  | .wait κ => .wait (.chan κ)
  | .box t => .lam (tr e.weaken t)
  | .unbox t => .app (tr e t) .unit
  | .fix t => .fix (tr e.lift t)
  | .into A t => .app (.lam (.sig (trTyp A) (.pr1 (.var 0)) (.pr2 (.var 0)))) (tr e t)
  | .out t => .app (.lam (.pair (.head (.var 0)) (.tail (.var 0)))) (tr e t)
  -- runtime-only terms
  | .loc _ | .dfix _ => .unit

/-- A delayed computation providing a tick's value on `θ`:
`|cl(t)| = |t|`, `|θ₁ ⊔ θ₂| = select' |θ₁| |θ₂|`. -/
def trClock (e : TrEnv) : AsyncRaTT.ClockExp → Term
  | .cl t => tr e t
  | .union θ θ' => .app (.app selectFn (trClock e θ)) (trClock e θ')

end

/-- The translation of closed terms. -/
def translate (t : AsyncRaTT.Term) : Term := tr ⟨id, id, 0⟩ t

-----------------------------------------
-- Typing of the auxiliary Rizzo terms --
-----------------------------------------

lemma selectFn_type {A B : Typ} : A.Closed → B.Closed →
    HasType H Δ Γ selectFn (Ⓔ A ⟶ Ⓔ B ⟶ Ⓔ (((A ⨂ Ⓔ B) ⨁ (Ⓔ A ⨂ B)) ⨁ (A ⨂ B))) := by
  intro hA hB
  type_check [selectFn] using [HasType.fmapE]

-------------------------------------
-- Variables used by `adv∀`         --
-------------------------------------

lemma mem_unlift : z ∈ unlift zs ↔ z + 1 ∈ zs := by grind [unlift]

/-- `adv∀` variables have type `Ⓐ A` and are bound before the last tick. -/
lemma advAVars_typed : AsyncRaTT.HasType Δ Γ t A → z ∈ advAVars t →
    ∃ B, Γ.lookup z = some (.always B, .tick) := by
  intro T
  induction T using AsyncRaTT.HasType.rec
    (motive_2 := fun Γ θ _ _ => ∀ z, z ∈ advAVarsClock θ → ∃ B, Γ.lookup z = some (.always B, .tick))
    generalizing z <;>
    simp only [advAVars, advAVarsClock, List.mem_append, mem_unlift] at * <;> grind [AsyncRaTT.Ctx.lookup]

---------------------------------------
-- The invariant of the translation  --
---------------------------------------

def liftS (S : Nat → Prop) : Nat → Prop
  | 0 => True
  | n + 1 => S n

/-- Relates `Γ`, the environment `e` and the Rizzo context `Γr`; `S` holds
of the variables whose `adv∀` must be translated. -/
structure Inv (Δ : AsyncRaTT.ChanCtx) (Γ : AsyncRaTT.Ctx) (e : TrEnv) (Γr : Ctx) (S : Nat → Prop) : Prop where
  var : ∀ {x A a}, Γ.lookup x = some (A, a) → Γr[e.ρ x]? = some (trTyp A)
  tick : ∀ {Γ₀ θ k A}, Γ.LastTick Γ₀ θ k → AsyncRaTT.ClockTy Δ Γ₀ θ A → Γr[e.τ]? = some (trTyp A)
  advA : ∀ {z A}, S z → Γ.lookup z = some (.always A, .tick) → Γr[e.α z]? = some (trTyp A)

lemma Inv.nil : Inv Δ .nil e [] S := ⟨by simp, fun L => (by cases L), by simp⟩

lemma Inv.lift {Γ : AsyncRaTT.Ctx} : Inv Δ Γ e Γr S → Inv Δ (Γ.var A) e.lift (trTyp A :: Γr) (liftS S) := by
  intro I
  constructor
  · intro x B a L
    cases x with
    | zero => simp at L; simp [TrEnv.lift, AsyncRaTT.Ren.lift, L.1]
    | succ x => exact I.var L
  · intro Γ₀ θ k T L C
    cases L with | var L => exact I.tick L C
  · intro z B hS L
    cases z with
    | zero => simp at L
    | succ z => exact I.advA hS L

lemma Inv.weaken : Inv Δ Γ e Γr S → Inv Δ Γ e.weaken (B :: Γr) S := fun I =>
  ⟨fun L => by simpa [TrEnv.weaken] using I.var L, fun L C => by simpa [TrEnv.weaken] using I.tick L C,
    fun hS L => by simpa [TrEnv.weaken] using I.advA hS L⟩

lemma Inv.lock {Γ : AsyncRaTT.Ctx} : Inv Δ Γ e Γr S → Inv Δ Γ.lock e Γr fun _ => True := by
  intro I
  constructor
  · intro x B a L
    simp at L
    obtain ⟨⟨_, L⟩, rfl⟩ := L
    exact I.var L
  · intro Γ₀ θ k T L; cases L
  · intro z B _ L; simp at L

lemma Inv.enter {Γ : AsyncRaTT.Ctx} {zs : List Nat} : Inv Δ Γ e Γr S → AsyncRaTT.ClockTy Δ Γ θ T →
    (∀ z ∈ zs, ∃ a, Γ.lookup z = some (.always (B z), a)) →
    Inv Δ (Γ.tick θ) (e.enter zs) (trTyp T :: (zs.map (trTyp ∘ B)).reverse ++ Γr) (· ∈ zs) := by
  intro I C hB
  constructor
  · intro x A a L
    simp at L
    obtain ⟨⟨_, L⟩, rfl⟩ := L
    simp [TrEnv.enter, List.getElem?_append_right, I.var L]
  · intro Γ₀ θ' k T' L C'
    cases L
    simp [TrEnv.enter, C.unique C']
  · intro z A hz L
    obtain ⟨_, L'⟩ := hB z hz
    simp [L'] at L
    subst L
    have hz : z ∈ zs.reverse := by simpa
    rw [TrEnv.enter_α (by simpa using List.idxOf_lt_length_iff.mpr hz), List.getElem?_idxOf hz]
    rfl

-----------------------------------------
-- Type preservation of the translation --
-----------------------------------------

lemma liftS_of : (∀ z ∈ unlift zs, S z) → ∀ z ∈ zs, liftS S z := by
  intro h z hz
  cases z with
  | zero => trivial
  | succ z => exact h z (mem_unlift.mpr hz)

/-- The translation preserves typing. -/
theorem tr_typing : AsyncRaTT.HasType Δ Γ t A → Inv Δ Γ e Γr S → (∀ z ∈ advAVars t, S z) →
    Γr ⊢[trChanCtx Δ] tr e t ⦂ trTyp A := by
  intro T I hS
  induction T using AsyncRaTT.HasType.rec
    (motive_2 := fun Γ θ A _ => ∀ {e Γr S}, Inv Δ Γ e Γr S → (∀ z ∈ advAVarsClock θ, S z) →
      Γr ⊢[trChanCtx Δ] trClock e θ ⦂ Ⓔ (trTyp A))
    generalizing e Γr S with
  | var L _ => exact .var (I.var L)
  | unit => exact .unit
  | zero => exact .cons NatTy.closed (.in1 NatTy.closed .unit)
  | suc _ ih => exact .cons NatTy.closed (.in2 .unit (ih I hS))
  | recNat _ _ _ ihs iht ihu =>
    simp only [advAVars, List.forall_mem_append] at hS
    exact .app (.app (.app (HasType.recNatFn (trTyp_closed _)) (ihs I hS.1.1))
      (.lam NatTy.closed (.lam (trTyp_closed _) (iht I.lift.lift (liftS_of (liftS_of hS.1.2))))))
      (ihu I hS.2)
  | lam _ ih => exact .lam (trTyp_closed _) (ih I.lift (liftS_of hS))
  | app _ _ ih₁ ih₂ =>
    simp only [advAVars, List.forall_mem_append] at hS
    exact .app (ih₁ I hS.1) (ih₂ I hS.2)
  | pair _ _ ih₁ ih₂ =>
    simp only [advAVars, List.forall_mem_append] at hS
    exact .pair (ih₁ I hS.1) (ih₂ I hS.2)
  | pr1 _ ih => exact .pr1 (ih I hS)
  | pr2 _ ih => exact .pr2 (ih I hS)
  | in1 _ ih => exact .in1 (trTyp_closed _) (ih I hS)
  | in2 _ ih => exact .in2 (trTyp_closed _) (ih I hS)
  | case _ _ _ ih ih₁ ih₂ =>
    simp only [advAVars, List.forall_mem_append] at hS
    exact .case (trTyp_closed _) (trTyp_closed _) (ih I hS.1.1)
      (ih₁ I.lift (liftS_of hS.1.2)) (ih₂ I.lift (liftS_of hS.2))
  | letin _ _ ih₁ ih₂ =>
    simp only [advAVars, List.forall_mem_append] at hS
    exact HasType.letIn (trTyp_closed _) (ih₁ I hS.1) (ih₂ I.lift (liftS_of hS.2))
  | @delay Γ θ T K A C TK ihθ ihK =>
    have : ∀ z, ∃ B, z ∈ advAVars K → ∃ a, Γ.lookup z = some (.always B, a) := fun z =>
      if hz : z ∈ advAVars K then by simpa [hz] using advAVars_typed TK hz else ⟨.unit, (absurd · hz)⟩
    choose B hB using this
    exact .appE (HasType.foldl_appA (B := trTyp ∘ B) (fun z hz => let ⟨_, L⟩ := hB z hz; I.var L)
      (.delay (HasType.nlam (fun _ _ => trTyp_closed _)
        (.lam (trTyp_closed T) (ihK (I.enter C hB) fun _ h => h))))) (ihθ I hS)
  | never => exact .never (trTyp_closed _)
  | wait L => exact .wait (.chan (by simp [trChanCtx_lookup, L]))
  | adv L V Tv _ => exact .var (I.tick L (.cl V Tv))
  | select L V₁ V₂ T₁ T₂ => exact .var (I.tick L (.union (.cl V₁ T₁) (.cl V₂ T₂)))
  | advA L => exact .var (I.advA (hS _ (by simp [advAVars])) L)
  | fix _ ih => exact .fix (trTyp_closed _) (ih I.lock.lift (liftS_of fun _ _ => trivial))
  | box _ ih => exact .lam .unit (ih I.lock.weaken fun _ _ => trivial)
  | unbox _ ih => exact .app (ih I hS) .unit
  | into _ ih =>
    exact .app (.lam (.prod (trTyp_closed _) (.delayE (.sig (trTyp_closed _))))
      (.sig (.pr1 (.var rfl)) (.pr2 (.var rfl)))) (ih I hS)
  | out _ ih =>
    exact .app (.lam (.sig (trTyp_closed _)) (.pair (.head (.var rfl)) (.tail (.var rfl)))) (ih I hS)
  | cl V Tv ih => rename_i I hS; exact ih I hS
  | union _ _ ih₁ ih₂ =>
    rename_i I hS
    simp only [advAVarsClock, List.forall_mem_append] at hS
    exact .app (.app (selectFn_type (trTyp_closed _) (trTyp_closed _)) (ih₁ I hS.1)) (ih₂ I hS.2)

/-- A translated well-typed term is closed at the translated context's length. -/
lemma tr_closedAt {Δ Γ t A} {e : TrEnv} {Γr S} : AsyncRaTT.HasType Δ Γ t A → Inv Δ Γ e Γr S →
    (∀ z ∈ advAVars t, S z) → (tr e t).ClosedAt Γr.length :=
  fun T I hS => (tr_typing T I hS).closedAt

/-- Closed at `i` after substituting closed terms for variables `≥ i`. -/
lemma tr_subs_closedAt {Δ Γ t A} {e : TrEnv} {Γr S} {γR : List Term} {i} :
    AsyncRaTT.HasType Δ Γ t A → Inv Δ Γ e Γr S → (∀ z ∈ advAVars t, S z) → (∀ v ∈ γR, v.Closed) →
    Γr.length ≤ i + γR.length → ((tr e t).subs γR i).ClosedAt i :=
  fun T I hS hγR h => Term.ClosedAt.subs hγR ((tr_closedAt T I hS).mono h)

/-- Closed well-typed terms translate to closed well-typed Rizzo terms. -/
theorem translate_typing : AsyncRaTT.HasType Δ .nil t A →
    [] ⊢[trChanCtx Δ] translate t ⦂ trTyp A :=
  fun T => tr_typing T Inv.nil (S := fun _ => True) (fun _ _ => trivial)

end ToRizzo
