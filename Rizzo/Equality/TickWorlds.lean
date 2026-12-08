import Rizzo.Equality.Moments
import Rizzo.Equality.Properties

/-!
Tick worlds exist (`Tick.exists`), the step of the adequacy proof. The tick world
is built from what each island's justification provides at the world of its
holders' moments (`Moments.lean`), by recursion through the islands' bases. The
contributions of different islands are kept apart by the order of the moments on
each side (`Side.total`); the two sides' orders need not agree.
-/

open Typ

-----------------------------------------
-- The part of a world below signals   --
-----------------------------------------

/-- The store with only the signals older than `o`, if there is one. -/
def Store.cut (σ : Store) : Option Loc → Store
  | none => σ
  | some l => σ.now.below l ✓[by simp [AList.Disjoint]] ∅

lemma Store.cut_now_le {σ : Store} {o : Option Loc} : (σ.cut o).now.le σ.now := by
  cases o with
  | none => exact AList.refl _
  | some l => exact Heap.below_le

/-- A well-typed machine stays well typed when cut below one of its signals. -/
lemma IsEnv.cut {σ : Store} {Δ} {o : Option Loc} : ⊢ (σ ⧸ Δ) ⦂Env → (∀ r ∈ o, r ∈ σ.now) →
    ⊢ (σ.cut o ⧸ Δ) ⦂Env := by
  intro h ho
  cases o with
  | none => exact h
  | some r =>
      obtain ⟨s, hs⟩ := AList.exists_lookup_of_mem ((ho r rfl))
      exact ⟨(h.1.below_inv r s hs).1, IsEarlierHeap.nil⟩

namespace Equality

open Classical in
/-- **The part of a world below the signals `o₁` and `o₂`**: the older signals
and the islands held among them. A world of its own only for this construction. -/
noncomputable def World.cut (X : World) (o₁ o₂ : Option Loc) : World :=
  ⟨X.σ₁.cut o₁, X.σ₂.cut o₂, X.ch,
    X.isl.filter fun ι => decide (ι.h₁ ∈ (X.σ₁.cut o₁).now ∧ ι.h₂ ∈ (X.σ₂.cut o₂).now)⟩

lemma World.mem_cut_isl {X : World} {o₁ o₂ : Option Loc} {ι : Island} :
    ι ∈ (X.cut o₁ o₂).isl ↔
      ι ∈ X.isl ∧ ι.h₁ ∈ (X.σ₁.cut o₁).now ∧ ι.h₂ ∈ (X.σ₂.cut o₂).now := by
  simp [World.cut]

lemma World.cut_le {X : World} {o₁ o₂ : Option Loc} : (X.cut o₁ o₂).le X :=
  ⟨Store.cut_now_le, Store.cut_now_le, AList.refl _, AList.refl _, ChanRen.Le.refl _,
    fun _ hι => (World.mem_cut_isl.mp hι).1⟩

/-- A world below the signals `o₁`, `o₂` of `X`, holding its islands, is below
`X.cut o₁ o₂`. -/
lemma World.le_cut {X' X : World} {o₁ o₂ : Option Loc} : X'.le X →
    (∀ r ∈ o₁, X'.ε₁.now.le (X.ε₁.now.below r)) → (∀ r ∈ o₂, X'.ε₂.now.le (X.ε₂.now.below r)) →
    (∀ ι ∈ X'.isl, ι.h₁ ∈ X'.ε₁.now ∧ ι.h₂ ∈ X'.ε₂.now) → X'.le (X.cut o₁ o₂) := by
  intro h b₁ b₂ hm
  have n₁ : X'.ε₁.now.le (X.σ₁.cut o₁).now := by
    cases o₁ with
    | none => exact h.now₁
    | some r => exact b₁ r rfl
  have n₂ : X'.ε₂.now.le (X.σ₂.cut o₂).now := by
    cases o₂ with
    | none => exact h.now₂
    | some r => exact b₂ r rfl
  exact ⟨n₁, n₂, h.chans₁, h.chans₂, h.bij, fun ι hι => World.mem_cut_isl.mpr
    ⟨h.isl ι hι, AList.le.mem n₁ (hm ι hι).1, AList.le.mem n₂ (hm ι hι).2⟩⟩

lemma _root_.Store.cut_lookup {σ : Store} {o : Option Loc} {l} : l ∈ (σ.cut o).now →
    (σ.cut o).now.lookup l = σ.now.lookup l :=
  fun hl => (AList.lookup_eq_of_le_mem Store.cut_now_le hl).symm

lemma _root_.Store.cut_below {σ : Store} {o : Option Loc} {l} : l ∈ (σ.cut o).now →
    (σ.cut o).now.below l = σ.now.below l := by
  intro hl
  cases o with
  | none => rfl
  | some r => exact Heap.below_below hl

lemma World.WfAt.cut {once} {X : World} {o₁ o₂ : Option Loc} : World.WfAt once X →
    (∀ r ∈ o₁, r ∈ X.ε₁.now) → (∀ r ∈ o₂, r ∈ X.ε₂.now) → World.WfAt once (X.cut o₁ o₂) := by
  intro hX h₁ h₂
  refine ⟨IsEnv.cut hX.env₁ h₁, IsEnv.cut hX.env₂ h₂, hX.ch,
    fun ι hι κ hκ => hX.locs₁ ι (World.mem_cut_isl.mp hι).1 κ (World.mem_cut_isl.mp hκ).1,
    fun ι hι κ hκ => hX.locs₂ ι (World.mem_cut_isl.mp hι).1 κ (World.mem_cut_isl.mp hκ).1,
    fun ι hι => ?_, fun ι hι => hX.base ι (World.mem_cut_isl.mp hι).1⟩
  obtain ⟨hιX, m₁, m₂⟩ := World.mem_cut_isl.mp hι
  have j := hX.just ι hιX
  obtain ⟨s₁, s₂, l₁, l₂, t₁, t₂, ho⟩ := j.tails
  have e₁ : (X.cut o₁ o₂).ε₁.now.below ι.h₁ = X.ε₁.now.below ι.h₁ := Store.cut_below m₁
  have e₂ : (X.cut o₁ o₂).ε₂.now.below ι.h₂ = X.ε₂.now.below ι.h₂ := Store.cut_below m₂
  have b₁ : ι.base.ε₁.now.le ((X.cut o₁ o₂).ε₁.now.below ι.h₁) := by rw [e₁]; exact j.below₁
  have b₂ : ι.base.ε₂.now.le ((X.cut o₁ o₂).ε₂.now.below ι.h₂) := by rw [e₂]; exact j.below₂
  exact ⟨⟨b₁.trans Heap.below_le, b₂.trans Heap.below_le, j.le.chans₁, j.le.chans₂, j.le.bij,
      fun κ hκ => World.mem_cut_isl.mpr ⟨j.le.isl κ hκ,
        AList.le.mem (b₁.trans Heap.below_le) ((hX.base ι hιX).mem κ hκ).1,
        AList.le.mem (b₂.trans Heap.below_le) ((hX.base ι hιX).mem κ hκ).2⟩⟩,
    b₁, b₂, j.own₁, j.own₂, s₁, s₂, (Store.cut_lookup m₁).trans l₁, (Store.cut_lookup m₂).trans l₂,
    t₁, t₂, ho⟩

lemma Island.sizeOf_lt {κ κ' : Island} : κ' ∈ κ.base.isl → sizeOf κ' < sizeOf κ := by
  intro h
  have h₁ := List.sizeOf_lt_of_mem h
  cases κ with | mk k₁ k₂ B base o₁ o₂ =>
  cases base with | mk σ₁ σ₂ ch isl =>
  simp at h₁ ⊢
  omega

lemma Past.const {ε} {o : Option Event} {m a : Loc → Env} {l P} : Past ε o m a l P →
    Past ε o (fun _ => m l) (fun _ => a l) l P :=
  fun h => ⟨h.mem, h.now, h.chans, h.flag, h.kept, h.upd⟩

namespace TickWorld

/-- The moment of the signal an island owns on one side, else of its holder `h`. -/
def momOf (m : Loc → Env) (h : Loc) : Option Loc → Env
  | none => m h
  | some r => m r

/-- Where the owned signal's stored tail has advanced, else the holder's moment. -/
def advOf (m a : Loc → Env) (h : Loc) : Option Loc → Env
  | none => m h
  | some r => a r

/-- **The moment of an owned signal is a state of the tick** past the part
below that signal. -/
lemma _root_.Equality.Side.cut {ε : Env} {o : Option Event} {m a : Loc → Env} (S : Side ε o m a)
    {σ : Store} {Δ : ChanCtx} {h} {ow : Option Loc} : h ∈ ε.now → σ.now.le (ε.now.below h) →
    Δ.le ε.chans → (∀ r ∈ ow, r ∈ σ.now) →
    MTick (σ.cut ow ⧸ Δ) o (momOf m h ow) ∧ (⊢ momOf m h ow ⦂Env) ∧
      ε.chans.le (momOf m h ow).chans ∧ ∀ l ∈ (σ.cut ow).now, Past ε o m a l (momOf m h ow) := by
  intro mh hb hc hown
  cases ow with
  | none =>
      exact ⟨S.tick h mh (σ ⧸ Δ) hb hc, S.typed h mh, S.chans h mh,
        fun l hl => S.older h mh l (AList.le.mem hb hl)⟩
  | some r =>
      have mr : r ∈ ε.now := AList.le.mem (hb.trans Heap.below_le) (hown r rfl)
      have hb' : (σ.now.below r).le (ε.now.below r) := Heap.below_mono (hb.trans Heap.below_le)
      exact ⟨S.tick r mr _ hb' hc, S.typed r mr, S.chans r mr,
        fun l hl => S.older r mr l (AList.le.mem hb' hl)⟩

/-- **What the moment of an island's holder shows of its owned signal.** -/
lemma _root_.Equality.Side.ownSide {ε ε₀ : Env} {o : Option Event} {m a : Loc → Env}
    (S : Side ε o m a) {h} {ow : Option Loc} : h ∈ ε.now → ε₀.now.le ε.now →
    (∀ r ∈ ow, r ∈ ε.now.below h) → OwnSide ε₀ o ow (momOf m h ow) (advOf m a h ow) (m h) := by
  intro mh hle hown
  cases ow with
  | none => exact ⟨rfl, .done⟩
  | some r =>
      have hr := hown r rfl
      exact ⟨((S.older h mh r hr).const).of_le hle, S.grow r (AList.le.mem Heap.below_le hr)⟩

-----------------------------------------
-- What the updates of signals         --
-- allocated                           --
-----------------------------------------

/-- The update of one of the signals `L` allocated the signal `y`. -/
def NewLoc (m a : Loc → Env) (L : List Loc) (y : Loc) : Prop :=
  ∃ x ∈ L, y ∉ (m x).now ∧ y ∈ (a x).now

/-- The update of one of the signals `L` allocated the channel `c`. -/
def NewChan (m a : Loc → Env) (L : List Loc) (c : Chan) : Prop :=
  ∃ x ∈ L, c ∉ (m x).chans ∧ c ∈ (a x).chans

/-- `y` is one of the signals `L` or allocated by the update of one of them. -/
def Accounts (m a : Loc → Env) (L : List Loc) (y : Loc) : Prop := y ∈ L ∨ NewLoc m a L y

section Alloc

variable {m a : Loc → Env} {L L' : List Loc}

lemma NewChan.mono (h : ∀ x ∈ L, x ∈ L') {c} : NewChan m a L c → NewChan m a L' c :=
  fun ⟨x, hx, n, k⟩ => ⟨x, h x hx, n, k⟩

lemma Accounts.mono (h : ∀ x ∈ L, x ∈ L') {y : Loc} : Accounts m a L y → Accounts m a L' y
  | .inl q => .inl (h y q)
  | .inr ⟨x, hx, n, k⟩ => .inr ⟨x, h x hx, n, k⟩

lemma Accounts.mem {P : Env} (h : ∀ x ∈ L, x ∈ P.now ∧ (a x).now.le P.now) {y : Loc} :
    Accounts m a L y → y ∈ P.now
  | .inl q => (h y q).1
  | .inr ⟨x, hx, _, k⟩ => AList.le.mem (h x hx).2 k

/-- What a stored tail owns after the moment of its owned signal `o` is accounted
for by `o`. -/
lemma accounts_of_ownL {h} {o : Option Loc} {y} :
    OwnLoc o (momOf m h o) (advOf m a h o) y → Accounts m a o.toList y := by
  cases o with
  | none => rintro (hy | ⟨hA, hn⟩); exacts [absurd hy (by simp), absurd hA hn]
  | some r => rintro (hy | ⟨hA, hn⟩); exacts [.inl (by simp_all), .inr ⟨r, by simp, hn, hA⟩]

/-- The channels it owns were allocated by the update of `o`. -/
lemma newChan_of_ownC {h} {o : Option Loc} {c} :
    OwnChan (momOf m h o) (advOf m a h o) c → NewChan m a o.toList c := by
  cases o with
  | none => rintro ⟨hA, hn⟩; exact absurd hA hn
  | some r => rintro ⟨hA, hn⟩; exact ⟨r, by simp, hn, hA⟩

variable {ε : Env} {o : Option Event}

lemma _root_.Equality.Side.newChan_not_mem (S : Side ε o m a) (hL : ∀ x ∈ L, x ∈ ε.now) {c} :
    NewChan m a L c → c ∉ ε.chans :=
  fun ⟨x, hx, n, _⟩ hc => n (AList.le.mem (S.chans x (hL x hx)) hc)

/-- **What the updates of different signals allocated is apart**, since one has
advanced when the other is processed (`Side.total`). -/
lemma _root_.Equality.Side.newChan_apart (S : Side ε o m a) (hL : ∀ x ∈ L, x ∈ ε.now)
    (hL' : ∀ x ∈ L', x ∈ ε.now) (hd : ∀ x ∈ L, x ∉ L') {c} :
    NewChan m a L c → NewChan m a L' c → False := by
  rintro ⟨x, hx, n, k⟩ ⟨x', hx', n', k'⟩
  rcases S.total x (hL x hx) x' (hL' x' hx') (fun e => hd x hx (e ▸ hx')) with ⟨-, hc⟩ | ⟨-, hc⟩
  exacts [n' (AList.le.mem hc k), n (AList.le.mem hc k')]

/-- **Different signals account for different signals.** -/
lemma _root_.Equality.Side.accounts_apart (S : Side ε o m a) (hL : ∀ x ∈ L, x ∈ ε.now)
    (hL' : ∀ x ∈ L', x ∈ ε.now) (hd : ∀ x ∈ L, x ∉ L') {y} :
    Accounts m a L y → Accounts m a L' y → False := by
  rintro (q | ⟨x, hx, n, k⟩) (q' | ⟨x', hx', n', k'⟩)
  · exact hd y q q'
  · exact n' (S.old x' (hL' x' hx') y (hL y q) k')
  · exact n (S.old x (hL x hx) y (hL' y q') k)
  · rcases S.total x (hL x hx) x' (hL' x' hx') (fun e => hd x hx (e ▸ hx')) with ⟨hc, -⟩ | ⟨hc, -⟩
    exacts [n' (AList.le.mem hc k), n (AList.le.mem hc k')]

end Alloc

---------------------------
-- The construction      --
---------------------------

/-- **The input of the construction**: a world, a tick on related events, and on
each side the moments `m` of its signals and where their stored tails advanced, `a`. -/
structure Input where
  i : Nat
  W : World
  τ : TickEv
  m₁ : Loc → Env
  a₁ : Loc → Env
  m₂ : Loc → Env
  a₂ : Loc → Env
  wf : W.Wf (i + 1)
  rel : τ.Rel W.ch
  side₁ : Side W.ε₁ τ.ev₁ m₁ a₁
  side₂ : Side W.ε₂ τ.ev₂ m₂ a₂

/-- What an island contributes to a tick world: channel pairs and islands. -/
structure Res where
  ρ : ChanRen
  isl : List Island

open Classical in
/-- The islands of `Y` that `M` lacks. -/
noncomputable def newIsl (M Y : World) : List Island := Y.isl.filter fun ι' => decide (ι' ∉ M.isl)

lemma mem_newIsl {M Y : World} {ι} : ι ∈ newIsl M Y ↔ ι ∈ Y.isl ∧ ι ∉ M.isl := by
  simp [newIsl]

/-- The stored tail of the signal `l` of `η` (`never` if absent). -/
def storedTail (η : Heap) (l : Loc) : MVal :=
  match η.lookup l with
  | some s => s.tail
  | none => MVal.never

lemma storedTail_of_lookup {η : Heap} {l} {s : Sig} : η.lookup l = some s →
    storedTail η l = s.tail := by
  intro h
  simp [storedTail, h]

/-- The world at two states of the tick with the contributions `rs` added to `W`'s
pairs. -/
def mkW (W : World) (rs : List Res) (P₁ P₂ : Env) : World :=
  ⟨P₁.store, P₂.store, ⟨P₁.chans, P₂.chans, fun c₁ c₂ => W.ρ c₁ c₂ ∨ ∃ r ∈ rs, r.ρ c₁ c₂⟩,
    rs.flatMap (·.isl)⟩

lemma mkW_ρ {W : World} {rs : List Res} {P₁ P₂ c₁ c₂} :
    (mkW W rs P₁ P₂).ρ c₁ c₂ ↔ W.ρ c₁ c₂ ∨ ∃ r ∈ rs, r.ρ c₁ c₂ := Iff.rfl

lemma mem_mkW_isl {W} {rs : List Res} {P₁ P₂ ι} : ι ∈ (mkW W rs P₁ P₂).isl ↔
    ∃ r ∈ rs, ι ∈ r.isl := List.mem_flatMap

section Construction

variable (D : Input)

/-- The stored tails of `κ`'s holders advance from `M` into `Y`, to related
signals. `Mc`, `A₁`, `A₂`: the moment world and advances of `κ`'s owned signals. -/
def Good (κ : Island) (M Mc : World) (A₁ A₂ : Env) (Y : World) : Prop :=
  ∃ e₁ e₂ w₁ w₂, D.τ = .both e₁ e₂ ∧
    (storedTail D.W.ε₁.now κ.h₁).ticked M.ε₁.now e₁.chan = true ∧
    World.ExtK (World.Wf D.i) Mc A₁ A₂ κ.o₁ κ.o₂ M Y ∧
    (storedTail D.W.ε₁.now κ.h₁, M.ε₁) [e₁]⇘ (w₁, Y.ε₁) ∧
    (storedTail D.W.ε₂.now κ.h₂, M.ε₂) [e₂]⇘ (w₂, Y.ε₂) ∧ VRel D.i (.sig κ.B) Y w₁ w₂

/-- The stored tails of `κ`'s holders, not ticking, stay related in `M`, owning `o`. -/
def Keeps (κ : Island) (M Mc : World) (A₁ A₂ : Env) (o : Option Loc × Option Loc) : Prop :=
  Pass Mc A₁ A₂ κ.o₁ κ.o₂ o.1 o.2 ∧
    OwnRel D.i (.sig κ.B) M o.1 o.2 (storedTail D.W.ε₁.now κ.h₁) (storedTail D.W.ε₂.now κ.h₂)

open Classical in
/-- **What an island contributes** at the moment world `M`: what a chosen `Good`
world adds to `M`, else the island itself with base `M` (`Keeps`). -/
noncomputable def step (κ : Island) (M Mc : World) (A₁ A₂ : Env) : Res :=
  if h : ∃ Y, Good D κ M Mc A₁ A₂ Y then
    ⟨fun c₁ c₂ => (Classical.choose h).ρ c₁ c₂ ∧ ¬ M.ρ c₁ c₂, newIsl M (Classical.choose h)⟩
  else if h' : ∃ o, Keeps D κ M Mc A₁ A₂ o then
    ⟨fun _ _ => False, [⟨κ.h₁, κ.h₂, κ.B, M, (Classical.choose h').1, (Classical.choose h').2⟩]⟩
  else ⟨fun _ _ => False, [⟨κ.h₁, κ.h₂, κ.B, M, κ.o₁, κ.o₂⟩]⟩

/-- **What an island contributes to a tick world**: `step` at the worlds built
from its base's contributions, by recursion through bases. -/
noncomputable def resI (κ : Island) : Res :=
  step D κ
    (mkW D.W (κ.base.isl.attach.map fun κ' => resI κ'.1) (D.m₁ κ.h₁) (D.m₂ κ.h₂))
    (mkW D.W ((κ.base.cut κ.o₁ κ.o₂).isl.attach.map fun κ' => resI κ'.1)
      (momOf D.m₁ κ.h₁ κ.o₁) (momOf D.m₂ κ.h₂ κ.o₂))
    (advOf D.m₁ D.a₁ κ.h₁ κ.o₁) (advOf D.m₂ D.a₂ κ.h₂ κ.o₂)
  termination_by sizeOf κ
  decreasing_by
    · exact Island.sizeOf_lt κ'.2
    · exact Island.sizeOf_lt (World.mem_cut_isl.mp κ'.2).1

noncomputable def resW (X : World) : List Res := X.isl.map (resI D)

/-- The world at the moments of an island's holders. -/
noncomputable def momW (κ : Island) : World := mkW D.W (resW D κ.base) (D.m₁ κ.h₁) (D.m₂ κ.h₂)

/-- The world at the moments of the signals an island owns. -/
noncomputable def cutW (κ : Island) : World :=
  mkW D.W (resW D (κ.base.cut κ.o₁ κ.o₂)) (momOf D.m₁ κ.h₁ κ.o₁) (momOf D.m₂ κ.h₂ κ.o₂)

lemma resI_eq (κ : Island) : resI D κ =
    step D κ (momW D κ) (cutW D κ) (advOf D.m₁ D.a₁ κ.h₁ κ.o₁) (advOf D.m₂ D.a₂ κ.h₂ κ.o₂) := by
  rw [resI]
  simp only [momW, cutW, resW, List.attach_map_val]

/-- The island was kept: its stored tails did not tick, and it contributes
itself with the moment world as base, owning `o`. -/
def Kept (κ : Island) (o : Option Loc × Option Loc) : Prop :=
  (storedTail D.W.ε₁.now κ.h₁).tickedOn (D.m₁ κ.h₁).now D.τ.ev₁ = false ∧
  resI D κ = ⟨fun _ _ => False, [⟨κ.h₁, κ.h₂, κ.B, momW D κ, o.1, o.2⟩]⟩ ∧
  Keeps D κ (momW D κ) (cutW D κ) (advOf D.m₁ D.a₁ κ.h₁ κ.o₁) (advOf D.m₂ D.a₂ κ.h₂ κ.o₂) o

/-- The island was updated: its stored tails advanced into `Y`. -/
def Updated (κ : Island) (Y : World) : Prop :=
  Good D κ (momW D κ) (cutW D κ) (advOf D.m₁ D.a₁ κ.h₁ κ.o₁) (advOf D.m₂ D.a₂ κ.h₂ κ.o₂) Y ∧
  resI D κ = ⟨fun c₁ c₂ => Y.ρ c₁ c₂ ∧ ¬ (momW D κ).ρ c₁ c₂, newIsl (momW D κ) Y⟩

/-- **An island's contribution is in order** in `M`: its pairs are one to one,
between channels its signals' updates allocated; its islands are justified, account
for its signals, and are disjoint; and it is re-established in `M`. -/
structure IslOK (M : World) (κ : Island) : Prop where
  pair : ∀ {c₁ c₂}, (resI D κ).ρ c₁ c₂ →
    NewChan D.m₁ D.a₁ κ.locs₁ c₁ ∧ NewChan D.m₂ D.a₂ κ.locs₂ c₂ ∧
      ∃ B, (D.a₁ κ.h₁).chans.lookup c₁ = some B ∧ (D.a₂ κ.h₂).chans.lookup c₂ = some B
  func : ∀ {c₁ c₂ c₂'}, (resI D κ).ρ c₁ c₂ → (resI D κ).ρ c₁ c₂' → c₂ = c₂'
  inj : ∀ {c₁ c₁' c₂}, (resI D κ).ρ c₁ c₂ → (resI D κ).ρ c₁' c₂ → c₁ = c₁'
  just : ∀ ι' ∈ (resI D κ).isl, ι'.Justified (OwnRel D.i) M
  base : ∀ ι' ∈ (resI D κ).isl, ι'.base.Wf D.i
  accounts₁ : ∀ ι' ∈ (resI D κ).isl, ∀ y ∈ ι'.locs₁, Accounts D.m₁ D.a₁ κ.locs₁ y
  accounts₂ : ∀ ι' ∈ (resI D κ).isl, ∀ y ∈ ι'.locs₂, Accounts D.m₂ D.a₂ κ.locs₂ y
  locs₁ : ∀ ι' ∈ (resI D κ).isl, ∀ ι'' ∈ (resI D κ).isl, ∀ y ∈ ι'.locs₁, y ∈ ι''.locs₁ → ι' = ι''
  locs₂ : ∀ ι' ∈ (resI D κ).isl, ∀ ι'' ∈ (resI D κ).isl, ∀ y ∈ ι'.locs₂, y ∈ ι''.locs₂ → ι' = ι''
  reest : Reest (VRel D.i) D.τ M κ

/-- **What the construction establishes of an island**: its moment world is a
tick world of its base, its stored tails agree on ticking, and it was kept or
updated. -/
structure IslDone (κ : Island) : Prop where
  tick : Tick D.i κ.base D.τ (momW D κ)
  agree : (storedTail D.W.ε₁.now κ.h₁).tickedOn (D.m₁ κ.h₁).now D.τ.ev₁ =
    (storedTail D.W.ε₂.now κ.h₂).tickedOn (D.m₂ κ.h₂).now D.τ.ev₂
  keptOrUpdated : (∃ o, Kept D κ o) ∨ ∃ Y, Updated D κ Y

variable {D}

lemma mem_resW {X : World} {r : Res} : r ∈ resW D X ↔ ∃ κ ∈ X.isl, r = resI D κ := by
  simp only [resW, List.mem_map]
  constructor
  · rintro ⟨κ, hκ, rfl⟩; exact ⟨κ, hκ, rfl⟩
  · rintro ⟨κ, hκ, rfl⟩; exact ⟨κ, hκ, rfl⟩

lemma mkW_resW_ρ {X : World} {P₁ P₂ c₁ c₂} :
    (mkW D.W (resW D X) P₁ P₂).ρ c₁ c₂ ↔ D.W.ρ c₁ c₂ ∨ ∃ κ ∈ X.isl, (resI D κ).ρ c₁ c₂ := by
  rw [mkW_ρ]
  constructor
  · rintro (h | ⟨r, hr, h⟩)
    · exact .inl h
    · obtain ⟨κ, hκ, rfl⟩ := mem_resW.mp hr
      exact .inr ⟨κ, hκ, h⟩
  · rintro (h | ⟨κ, hκ, h⟩)
    · exact .inl h
    · exact .inr ⟨_, mem_resW.mpr ⟨κ, hκ, rfl⟩, h⟩

lemma mem_mkW_resW_isl {X : World} {P₁ P₂ ι} :
    ι ∈ (mkW D.W (resW D X) P₁ P₂).isl ↔ ∃ κ ∈ X.isl, ι ∈ (resI D κ).isl := by
  rw [mem_mkW_isl]
  constructor
  · rintro ⟨r, hr, h⟩
    obtain ⟨κ, hκ, rfl⟩ := mem_resW.mp hr
    exact ⟨κ, hκ, h⟩
  · rintro ⟨κ, hκ, h⟩
    exact ⟨_, mem_resW.mpr ⟨κ, hκ, rfl⟩, h⟩

/-- The world built for a part of `X` is below that built for `X` at later states. -/
lemma mkW_resW_le {X' X : World} {P₁ P₂ Q₁ Q₂ : Env} : (∀ κ ∈ X'.isl, κ ∈ X.isl) →
    P₁.now.le Q₁.now → P₂.now.le Q₂.now → P₁.chans.le Q₁.chans → P₂.chans.le Q₂.chans →
    (mkW D.W (resW D X') P₁ P₂).le (mkW D.W (resW D X) Q₁ Q₂) := by
  intro hi n₁ n₂ c₁ c₂
  refine ⟨n₁, n₂, c₁, c₂, fun k₁ k₂ h => ?_, fun ι' hι' => ?_⟩
  · rcases mkW_resW_ρ.mp h with h | ⟨κ', hκ', h⟩
    · exact mkW_resW_ρ.mpr (.inl h)
    · exact mkW_resW_ρ.mpr (.inr ⟨κ', hi κ' hκ', h⟩)
  · obtain ⟨κ', hκ', h⟩ := mem_mkW_resW_isl.mp hι'
    exact mem_mkW_resW_isl.mpr ⟨κ', hi κ' hκ', h⟩

/-- **An island's justification, consulted at its moment world**: the stored tails
agree on ticking, and the island was kept or updated. -/
lemma kept_or_updated {κ : Island} : Tick D.i κ.base D.τ (momW D κ) →
    Seen (Tick D.i) κ.base κ.o₁ κ.o₂ D.τ (momW D κ) (cutW D κ)
      (advOf D.m₁ D.a₁ κ.h₁ κ.o₁) (advOf D.m₂ D.a₂ κ.h₂ κ.o₂) →
    OwnRel (D.i + 1) (.sig κ.B) κ.base κ.o₁ κ.o₂ (storedTail D.W.ε₁.now κ.h₁)
      (storedTail D.W.ε₂.now κ.h₂) →
    (storedTail D.W.ε₁.now κ.h₁).tickedOn (D.m₁ κ.h₁).now D.τ.ev₁ =
      (storedTail D.W.ε₂.now κ.h₂).tickedOn (D.m₂ κ.h₂).now D.τ.ev₂ ∧
      ((∃ o, Kept D κ o) ∨ ∃ Y, Updated D κ Y) := by
  intro TM S O
  obtain ⟨-, -, obl⟩ := OwnRel_def.mp O
  obtain ⟨ag, adv, pers⟩ := obl D.i (Nat.lt_succ_self D.i) D.τ _ _ _ _ TM S
  refine ⟨ag, ?_⟩
  cases htk : (storedTail D.W.ε₁.now κ.h₁).tickedOn (D.m₁ κ.h₁).now D.τ.ev₁
  · left
    have hn : ¬ ∃ Y, Good D κ (momW D κ) (cutW D κ)
        (advOf D.m₁ D.a₁ κ.h₁ κ.o₁) (advOf D.m₂ D.a₂ κ.h₂ κ.o₂) Y := by
      rintro ⟨Y, e₁, e₂, w₁, w₂, hτ, h, -⟩
      have h' : (storedTail D.W.ε₁.now κ.h₁).ticked (D.m₁ κ.h₁).now e₁.chan = true := h
      rw [hτ] at htk
      simp only [TickEv.ev₁, MVal.tickedOn_some] at htk
      rw [h'] at htk
      cases htk
    obtain ⟨o₁', o₂', hp, O'⟩ := pers htk
    have hk : ∃ o, Keeps D κ (momW D κ) (cutW D κ)
        (advOf D.m₁ D.a₁ κ.h₁ κ.o₁) (advOf D.m₂ D.a₂ κ.h₂ κ.o₂) o := ⟨(o₁', o₂'), hp, O'⟩
    refine ⟨Classical.choose hk, htk, ?_, Classical.choose_spec hk⟩
    rw [resI_eq]
    simp only [step, dite_eq_right hn, dite_eq_left hk]
  · right
    have ht₁ : (storedTail D.W.ε₁.now κ.h₁).tickedOn (momW D κ).ε₁.now D.τ.ev₁ = true := htk
    have ht₂ : (storedTail D.W.ε₂.now κ.h₂).tickedOn (momW D κ).ε₂.now D.τ.ev₂ = true := ag ▸ ht₁
    obtain ⟨e₁, he₁⟩ : ∃ e, D.τ.ev₁ = some e := by
      cases h : D.τ.ev₁ with
      | none => rw [h] at ht₁; cases ht₁
      | some e => exact ⟨e, rfl⟩
    obtain ⟨e₂, he₂⟩ : ∃ e, D.τ.ev₂ = some e := by
      cases h : D.τ.ev₂ with
      | none => rw [h] at ht₂; cases ht₂
      | some e => exact ⟨e, rfl⟩
    have hτ := TickEv.eq_both he₁ he₂
    rw [he₁] at ht₁
    obtain ⟨w₁, w₂, Y, X, A₁, A₂, V⟩ := adv e₁ e₂ hτ ht₁
    have h : ∃ Y, Good D κ (momW D κ) (cutW D κ) (advOf D.m₁ D.a₁ κ.h₁ κ.o₁)
        (advOf D.m₂ D.a₂ κ.h₂ κ.o₂) Y :=
      ⟨Y, e₁, e₂, w₁, w₂, hτ, ht₁, X, A₁, A₂, V⟩
    refine ⟨Classical.choose h, Classical.choose_spec h, ?_⟩
    rw [resI_eq]
    simp only [step, dite_eq_left h]

-----------------------------------------
-- What an island contributes, in the  --
-- world at later states               --
-----------------------------------------

lemma IslOK.of_kept {M : World} {κ : Island} {s₁ s₂ : Sig} (h₁ : D.W.ε₁.now.lookup κ.h₁ = some s₁)
    (h₂ : D.W.ε₂.now.lookup κ.h₂ = some s₂) (t₁ : s₁.type = κ.B) (t₂ : s₂.type = κ.B)
    (TM : Tick D.i κ.base D.τ (momW D κ))
    (ag : (storedTail D.W.ε₁.now κ.h₁).tickedOn (D.m₁ κ.h₁).now D.τ.ev₁ =
      (storedTail D.W.ε₂.now κ.h₂).tickedOn (D.m₂ κ.h₂).now D.τ.ev₂)
    (p₁ : Past D.W.ε₁ D.τ.ev₁ D.m₁ D.a₁ κ.h₁ M.ε₁) (p₂ : Past D.W.ε₂ D.τ.ev₂ D.m₂ D.a₂ κ.h₂ M.ε₂)
    (g₁ : (D.m₁ κ.h₁).now.le (D.a₁ κ.h₁).now) (g₂ : (D.m₂ κ.h₂).now.le (D.a₂ κ.h₂).now)
    (ho₁ : ∀ r ∈ κ.o₁.toList, r ∈ (D.m₁ κ.h₁).now ∧ (D.a₁ r).now.le (D.m₁ κ.h₁).now)
    (ho₂ : ∀ r ∈ κ.o₂.toList, r ∈ (D.m₂ κ.h₂).now ∧ (D.a₂ r).now.le (D.m₂ κ.h₂).now)
    (hle : (momW D κ).le M) (hin : ∀ ι' ∈ (resI D κ).isl, ι' ∈ M.isl)
    {o : Option Loc × Option Loc} : Kept D κ o → IslOK D M κ := by
  intro K
  obtain ⟨nt, hres, hp, O⟩ := K
  have own₁ : ∀ y ∈ o.1, Accounts D.m₁ D.a₁ κ.o₁.toList y := fun y hy => accounts_of_ownL (hp.1 y hy)
  have own₂ : ∀ y ∈ o.2, Accounts D.m₂ D.a₂ κ.o₂.toList y := fun y hy => accounts_of_ownL (hp.2 y hy)
  rw [storedTail_of_lookup h₁, storedTail_of_lookup h₂] at ag O
  rw [storedTail_of_lookup h₁] at nt
  have nt₂ : s₂.tail.tickedOn (D.m₂ κ.h₂).now D.τ.ev₂ = false := ag ▸ nt
  obtain ⟨b₁, lk₁⟩ := p₁.kept h₁ nt
  obtain ⟨b₂, lk₂⟩ := p₂.kept h₂ nt₂
  have f₁ : (MVal.tail κ.h₁).tickedOn M.ε₁.now D.τ.ev₁ = false := (p₁.flag h₁).trans nt
  have f₂ : (MVal.tail κ.h₂).tickedOn M.ε₂.now D.τ.ev₂ = false := (p₂.flag h₂).trans nt₂
  have hisl : ∀ ι' ∈ (resI D κ).isl, ι' = ⟨κ.h₁, κ.h₂, κ.B, momW D κ, o.1, o.2⟩ := by
    intro ι' hι'
    rw [hres] at hι'
    simpa using hι'
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun ι' hι' => ?_, fun ι' hι' => ?_,
    fun ι' hι' y hy => ?_, fun ι' hι' y hy => ?_, fun ι' hι' ι'' hι'' _ _ _ => ?_,
    fun ι' hι' ι'' hι'' _ _ _ => ?_, ?_⟩
  · rw [hres] at h; exact h.elim
  · rw [hres] at h; exact h.elim
  · rw [hres] at h; exact h.elim
  · rw [hisl ι' hι']
    exact ⟨hle, g₁.trans p₁.now, g₂.trans p₂.now, fun r hr => (own₁ r hr).mem ho₁,
      fun r hr => (own₂ r hr).mem ho₂, _, _, lk₁, lk₂, t₁, t₂, O⟩
  · rw [hisl ι' hι']
    exact TM.wf
  · rw [hisl ι' hι'] at hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact .inl κ.h₁_mem
    · exact (own₁ y (by simpa using hy)).mono fun _ => List.mem_cons_of_mem _
  · rw [hisl ι' hι'] at hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact .inl κ.h₂_mem
    · exact (own₂ y (by simpa using hy)).mono fun _ => List.mem_cons_of_mem _
  · rw [hisl ι' hι', hisl ι'' hι'']
  · rw [hisl ι' hι', hisl ι'' hι'']
  · refine ⟨p₁.mem, p₂.mem, f₁.trans f₂.symm, fun _ => ?_, fun ht => ?_⟩
    · exact ⟨⟨κ.h₁, κ.h₂, κ.B, momW D κ, o.1, o.2⟩, hin _ (by rw [hres]; simp), rfl, rfl, rfl⟩
    · exact absurd (f₁.symm.trans ht) (by decide)

/-- An updated island: by determinism the relation's advances are the machines'
own, so `Y` is the world right after them. -/
lemma IslOK.of_updated {M : World} {κ : Island} {s₁ s₂ Y} (h₁ : D.W.ε₁.now.lookup κ.h₁ = some s₁)
    (h₂ : D.W.ε₂.now.lookup κ.h₂ = some s₂)
    (ag : (storedTail D.W.ε₁.now κ.h₁).tickedOn (D.m₁ κ.h₁).now D.τ.ev₁ =
      (storedTail D.W.ε₂.now κ.h₂).tickedOn (D.m₂ κ.h₂).now D.τ.ev₂)
    (p₁ : Past D.W.ε₁ D.τ.ev₁ D.m₁ D.a₁ κ.h₁ M.ε₁) (p₂ : Past D.W.ε₂ D.τ.ev₂ D.m₂ D.a₂ κ.h₂ M.ε₂)
    (hle : (momW D κ).le M) (hρ : ∀ c₁ c₂, (resI D κ).ρ c₁ c₂ → M.ρ c₁ c₂)
    (hin : ∀ ι' ∈ (resI D κ).isl, ι' ∈ M.isl) (U : Updated D κ Y) : IslOK D M κ := by
  obtain ⟨⟨e₁, e₂, w₁, w₂, hτ, htk, X, A₁, A₂, V⟩, hres⟩ := U
  rw [storedTail_of_lookup h₁, storedTail_of_lookup h₂, hτ] at ag
  rw [storedTail_of_lookup h₁] at htk A₁
  rw [storedTail_of_lookup h₂] at A₂
  rw [hτ] at p₁ p₂
  have htk₂ : s₂.tail.ticked (D.m₂ κ.h₂).now e₂.chan = true := by
    have h : s₁.tail.ticked (D.m₁ κ.h₁).now e₁.chan = s₂.tail.ticked (D.m₂ κ.h₂).now e₂.chan := ag
    rw [← h]; exact htk
  obtain ⟨l₁', u₁, B₁, L₁, lk₁⟩ := p₁.upd h₁ rfl htk
  obtain ⟨l₂', u₂, B₂, L₂, lk₂⟩ := p₂.upd h₂ rfl htk₂
  obtain ⟨rfl, hY₁⟩ := Prod.mk.inj (Adv.determ A₁ B₁)
  obtain ⟨rfl, hY₂⟩ := Prod.mk.inj (Adv.determ A₂ B₂)
  rw [← hY₁] at L₁ lk₁
  rw [← hY₂] at L₂ lk₂
  have hn₁ : Y.ε₁.now.le (M.ε₁.now.below κ.h₁) := by rw [hY₁]; exact p₁.now
  have hn₂ : Y.ε₂.now.le (M.ε₂.now.below κ.h₂) := by rw [hY₂]; exact p₂.now
  have f₁ : (MVal.tail κ.h₁).tickedOn M.ε₁.now (TickEv.both e₁ e₂).ev₁ = true :=
    (p₁.flag h₁).trans htk
  have f₂ : (MVal.tail κ.h₂).tickedOn M.ε₂.now (TickEv.both e₁ e₂).ev₂ = true :=
    (p₂.flag h₂).trans htk₂
  have hpair : ∀ {c₁ c₂}, (resI D κ).ρ c₁ c₂ ↔ Y.ρ c₁ c₂ ∧ ¬ (momW D κ).ρ c₁ c₂ := by
    intro c₁ c₂; rw [hres]
  have hisl : ∀ {ι' : Island}, ι' ∈ (resI D κ).isl ↔ ι' ∈ Y.isl ∧ ι' ∉ (momW D κ).isl := by
    intro ι'; rw [hres]; exact mem_newIsl
  have hYle : Y.le M := by
    refine ⟨hn₁.trans Heap.below_le, hn₂.trans Heap.below_le, ?_, ?_, fun c₁ c₂ hb => ?_,
      fun ι' hι' => ?_⟩
    · have h : Y.ε₁.chans.le M.ε₁.chans := by rw [hY₁]; exact p₁.chans
      exact h
    · have h : Y.ε₂.chans.le M.ε₂.chans := by rw [hY₂]; exact p₂.chans
      exact h
    · by_cases hm : (momW D κ).ρ c₁ c₂
      · exact hle.bij hm
      · exact hρ c₁ c₂ (hpair.mpr ⟨hb, hm⟩)
    · by_cases hm : ι' ∈ (momW D κ).isl
      · exact hle.isl ι' hm
      · exact hin ι' (hisl.mpr ⟨hι', hm⟩)
  have so₁ : ∀ x ∈ κ.o₁.toList, x ∈ κ.locs₁ := fun _ => List.mem_cons_of_mem _
  have so₂ : ∀ x ∈ κ.o₂.toList, x ∈ κ.locs₂ := fun _ => List.mem_cons_of_mem _
  have newC₁ : ∀ {c₁ c₂}, Y.ρ c₁ c₂ → ¬ (momW D κ).ρ c₁ c₂ → NewChan D.m₁ D.a₁ κ.locs₁ c₁ := by
    intro c₁ c₂ hb hm
    rcases X.fresh.chan hb with hb' | ⟨n₁ | k, -⟩
    · exact absurd hb' hm
    · obtain ⟨B, hB, -⟩ := X.wf.ch.typed hb
      refine ⟨κ.h₁, κ.h₁_mem, n₁, ?_⟩
      have h : c₁ ∈ Y.ε₁.chans := AList.lookup_isSome.mp (by rw [World.ε₁_chans, hB]; rfl)
      rwa [hY₁] at h
    · exact (newChan_of_ownC k).mono so₁
  have newC₂ : ∀ {c₁ c₂}, Y.ρ c₁ c₂ → ¬ (momW D κ).ρ c₁ c₂ → NewChan D.m₂ D.a₂ κ.locs₂ c₂ := by
    intro c₁ c₂ hb hm
    rcases X.fresh.chan hb with hb' | ⟨-, n₂ | k⟩
    · exact absurd hb' hm
    · obtain ⟨B, -, hB⟩ := X.wf.ch.typed hb
      refine ⟨κ.h₂, κ.h₂_mem, n₂, ?_⟩
      have h : c₂ ∈ Y.ε₂.chans := AList.lookup_isSome.mp (by rw [World.ε₂_chans, hB]; rfl)
      rwa [hY₂] at h
    · exact (newChan_of_ownC k).mono so₂
  refine ⟨fun {c₁ c₂} h => ?_, fun h h' => ?_, fun h h' => ?_, fun ι' hι' => ?_, fun ι' hι' => ?_,
    fun ι' hι' y hy => ?_, fun ι' hι' y hy => ?_, fun ι' hι' ι'' hι'' y hy hy' => ?_,
    fun ι' hι' ι'' hι'' y hy hy' => ?_, ?_⟩
  · obtain ⟨hb, hm⟩ := hpair.mp h
    obtain ⟨B, hB₁, hB₂⟩ := X.wf.ch.typed hb
    refine ⟨newC₁ hb hm, newC₂ hb hm, B, ?_, ?_⟩
    · have h : Y.ε₁.chans.lookup _ = some B := hB₁
      rwa [hY₁] at h
    · have h : Y.ε₂.chans.lookup _ = some B := hB₂
      rwa [hY₂] at h
  · exact X.wf.ch.func (hpair.mp h).1 (hpair.mp h').1
  · exact X.wf.ch.inj (hpair.mp h).1 (hpair.mp h').1
  · exact (X.wf.just ι' (hisl.mp hι').1).mono hYle
  · exact X.wf.base ι' (hisl.mp hι').1
  · obtain ⟨hY, hm⟩ := hisl.mp hι'
    rcases X.fresh.isl ι' hY with hι'' | ⟨n₁, -⟩
    · exact absurd hι'' hm
    · rcases n₁ y hy with n | k
      · refine .inr ⟨κ.h₁, κ.h₁_mem, n, ?_⟩
        have h := X.wf.mem_locs₁ ι' hY y hy
        rwa [hY₁] at h
      · exact (accounts_of_ownL k).mono so₁
  · obtain ⟨hY, hm⟩ := hisl.mp hι'
    rcases X.fresh.isl ι' hY with hι'' | ⟨-, n₂⟩
    · exact absurd hι'' hm
    · rcases n₂ y hy with n | k
      · refine .inr ⟨κ.h₂, κ.h₂_mem, n, ?_⟩
        have h := X.wf.mem_locs₂ ι' hY y hy
        rwa [hY₂] at h
      · exact (accounts_of_ownL k).mono so₂
  · exact X.wf.locs₁ ι' (hisl.mp hι').1 ι'' (hisl.mp hι'').1 y hy hy'
  · exact X.wf.locs₂ ι' (hisl.mp hι').1 ι'' (hisl.mp hι'').1 y hy hy'
  · rw [hτ]
    refine ⟨p₁.mem, p₂.mem, f₁.trans f₂.symm, fun hf => absurd (f₁.symm.trans hf) (by decide),
      fun _ => ?_⟩
    obtain ⟨k₁, k₂, r₁, r₂, q₁, q₂, hr₁, hr₂, ty₁, ty₂, hhd, hlk⟩ := VRel.sig_def.mp V
    cases q₁; cases q₂
    rw [L₁, Option.some.injEq] at hr₁
    rw [L₂, Option.some.injEq] at hr₂
    subst hr₁; subst hr₂
    exact ⟨Y, _, _, hYle, hn₁, hn₂, lk₁, lk₂, ty₁, ty₂, hhd,
      World.Linked.tailOf X.wf.nowL X.wf.nowR (mem_now_of_lookup L₁) (mem_now_of_lookup L₂) hlk⟩

/-- An island of a well-formed part `X` of `W`: its signals and its base are in `W`. -/
lemma _root_.Equality.IslandOf.inW {X W : World} {i} (hX : X.Wf i) (hXW : X.le W) {κ : Island}
    (hκ : κ ∈ X.isl) : κ.h₁ ∈ W.ε₁.now ∧ κ.h₂ ∈ W.ε₂.now ∧ κ.base.le W ∧
      κ.base.ε₁.now.le (W.ε₁.now.below κ.h₁) ∧ κ.base.ε₂.now.le (W.ε₂.now.below κ.h₂) :=
  have j := hX.just κ hκ
  ⟨AList.le.mem hXW.now₁ (hX.mem κ hκ).1, AList.le.mem hXW.now₂ (hX.mem κ hκ).2, j.le.trans hXW,
    j.below₁.trans (Heap.below_mono hXW.now₁), j.below₂.trans (Heap.below_mono hXW.now₂)⟩

/-- **A done island's contribution is in order** in the world built for a part
`X` holding it. -/
lemma IslOK.of_done {X : World} (hX : X.Wf (D.i + 1)) (hXW : X.le D.W) {κ} (hκ : κ ∈ X.isl)
    (Dκ : IslDone D κ) {P₁ P₂} : (∀ l ∈ X.ε₁.now, Past D.W.ε₁ D.τ.ev₁ D.m₁ D.a₁ l P₁) →
    (∀ l ∈ X.ε₂.now, Past D.W.ε₂ D.τ.ev₂ D.m₂ D.a₂ l P₂) →
    IslOK D (mkW D.W (resW D X) P₁ P₂) κ := by
  intro past₁ past₂
  have j := hX.just κ hκ
  obtain ⟨s₁, s₂, l₁, l₂, t₁, t₂, -⟩ := j.tails
  obtain ⟨mW₁, mW₂, -, b₁, b₂⟩ := IslandOf.inW hX hXW hκ
  have p₁ := past₁ κ.h₁ (hX.mem κ hκ).1
  have p₂ := past₂ κ.h₂ (hX.mem κ hκ).2
  have g₁ := D.side₁.grow κ.h₁ mW₁
  have g₂ := D.side₂.grow κ.h₂ mW₂
  have hmle : (momW D κ).le (mkW D.W (resW D X) P₁ P₂) :=
    mkW_resW_le j.le.isl (g₁.1.trans (p₁.now.trans Heap.below_le))
      (g₂.1.trans (p₂.now.trans Heap.below_le)) (g₁.2.trans p₁.chans) (g₂.2.trans p₂.chans)
  have hin : ∀ ι' ∈ (resI D κ).isl, ι' ∈ (mkW D.W (resW D X) P₁ P₂).isl :=
    fun ι' h => mem_mkW_resW_isl.mpr ⟨κ, hκ, h⟩
  rcases Dκ.keptOrUpdated with ⟨o, K⟩ | ⟨Y, U⟩
  · refine IslOK.of_kept (AList.le.lookup hXW.now₁ l₁) (AList.le.lookup hXW.now₂ l₂) t₁ t₂
      Dκ.tick Dκ.agree p₁ p₂ g₁.1 g₂.1 (fun r hr => ?_) (fun r hr => ?_) hmle hin K
    · have p := D.side₁.older κ.h₁ mW₁ r (AList.le.mem b₁ (j.own₁ r (by simpa using hr)))
      exact ⟨p.mem, p.now.trans Heap.below_le⟩
    · have p := D.side₂.older κ.h₂ mW₂ r (AList.le.mem b₂ (j.own₂ r (by simpa using hr)))
      exact ⟨p.mem, p.now.trans Heap.below_le⟩
  · exact IslOK.of_updated (AList.le.lookup hXW.now₁ l₁) (AList.le.lookup hXW.now₂ l₂) Dκ.agree
      p₁ p₂ hmle (fun c₁ c₂ h => mkW_resW_ρ.mpr (.inr ⟨κ, hκ, h⟩)) hin U

/-- **The world built for a part of the world is well formed** when its islands'
contributions are in order. -/
lemma mkW_resW_wf {X : World} (hX : X.Wf (D.i + 1)) (hXW : X.le D.W) {P₁ P₂ : Env}
    (ok : ∀ κ ∈ X.isl, IslOK D (mkW D.W (resW D X) P₁ P₂) κ) (hP₁ : ⊢ P₁ ⦂Env) (hP₂ : ⊢ P₂ ⦂Env)
    (hc₁ : D.W.Δ₁.le P₁.chans) (hc₂ : D.W.Δ₂.le P₂.chans)
    (past₁ : ∀ l ∈ X.ε₁.now, Past D.W.ε₁ D.τ.ev₁ D.m₁ D.a₁ l P₁)
    (past₂ : ∀ l ∈ X.ε₂.now, Past D.W.ε₂ D.τ.ev₂ D.m₂ D.a₂ l P₂) :
    (mkW D.W (resW D X) P₁ P₂).Wf D.i := by
  have mL₁ : ∀ κ ∈ X.isl, ∀ x ∈ κ.locs₁, x ∈ D.W.ε₁.now := fun κ hκ x hx =>
    AList.le.mem hXW.now₁ (hX.mem_locs₁ κ hκ x hx)
  have mL₂ : ∀ κ ∈ X.isl, ∀ x ∈ κ.locs₂, x ∈ D.W.ε₂.now := fun κ hκ x hx =>
    AList.le.mem hXW.now₂ (hX.mem_locs₂ κ hκ x hx)
  have pairW : ∀ {c₁ c₂}, D.W.ρ c₁ c₂ → c₁ ∈ D.W.Δ₁ ∧ c₂ ∈ D.W.Δ₂ := fun h => D.wf.ch.mem h
  have apart₁ : ∀ {κ κ'}, κ ∈ X.isl → κ' ∈ X.isl → κ ≠ κ' → ∀ x ∈ κ.locs₁, x ∉ κ'.locs₁ :=
    fun hκ hκ' hne x hx hx' => hne (hX.locs₁ _ hκ _ hκ' x hx hx')
  have apart₂ : ∀ {κ κ'}, κ ∈ X.isl → κ' ∈ X.isl → κ ≠ κ' → ∀ x ∈ κ.locs₂, x ∉ κ'.locs₂ :=
    fun hκ hκ' hne x hx hx' => hne (hX.locs₂ _ hκ _ hκ' x hx hx')
  refine World.WfAt.mk hP₁ hP₂ ⟨fun c₁ c₂ h => ?_, fun c₁ c₂ c₂' h h' => ?_,
    fun c₁ c₁' c₂ h h' => ?_⟩ (fun ι' hι' ι'' hι'' y hy hy' => ?_)
    (fun ι' hι' ι'' hι'' y hy hy' => ?_) (fun ι' hι' => ?_) (fun ι' hι' => ?_)
  · rcases mkW_resW_ρ.mp h with h | ⟨κ, hκ, h⟩
    · obtain ⟨B, h₁, h₂⟩ := D.wf.ch.typed h
      exact ⟨B, AList.le.lookup hc₁ h₁, AList.le.lookup hc₂ h₂⟩
    · obtain ⟨-, -, B, h₁, h₂⟩ := (ok κ hκ).pair h
      exact ⟨B, AList.le.lookup (past₁ κ.h₁ (hX.mem κ hκ).1).chans h₁,
        AList.le.lookup (past₂ κ.h₂ (hX.mem κ hκ).2).chans h₂⟩
  · rcases mkW_resW_ρ.mp h with h | ⟨κ, hκ, h⟩ <;> rcases mkW_resW_ρ.mp h' with h' | ⟨κ', hκ', h'⟩
    · exact D.wf.ch.func h h'
    · exact absurd (pairW h).1 (D.side₁.newChan_not_mem (mL₁ κ' hκ') ((ok κ' hκ').pair h').1)
    · exact absurd (pairW h').1 (D.side₁.newChan_not_mem (mL₁ κ hκ) ((ok κ hκ).pair h).1)
    · by_cases hne : κ = κ'
      · subst hne; exact (ok κ hκ).func h h'
      · exact (D.side₁.newChan_apart (mL₁ κ hκ) (mL₁ κ' hκ') (apart₁ hκ hκ' hne)
          ((ok κ hκ).pair h).1 ((ok κ' hκ').pair h').1).elim
  · rcases mkW_resW_ρ.mp h with h | ⟨κ, hκ, h⟩ <;> rcases mkW_resW_ρ.mp h' with h' | ⟨κ', hκ', h'⟩
    · exact D.wf.ch.inj h h'
    · exact absurd (pairW h).2 (D.side₂.newChan_not_mem (mL₂ κ' hκ') ((ok κ' hκ').pair h').2.1)
    · exact absurd (pairW h').2 (D.side₂.newChan_not_mem (mL₂ κ hκ) ((ok κ hκ).pair h).2.1)
    · by_cases hne : κ = κ'
      · subst hne; exact (ok κ hκ).inj h h'
      · exact (D.side₂.newChan_apart (mL₂ κ hκ) (mL₂ κ' hκ') (apart₂ hκ hκ' hne)
          ((ok κ hκ).pair h).2.1 ((ok κ' hκ').pair h').2.1).elim
  · obtain ⟨κ, hκ, hι'⟩ := mem_mkW_resW_isl.mp hι'
    obtain ⟨κ', hκ', hι''⟩ := mem_mkW_resW_isl.mp hι''
    by_cases hne : κ = κ'
    · subst hne; exact (ok κ hκ).locs₁ ι' hι' ι'' hι'' y hy hy'
    · exact (D.side₁.accounts_apart (mL₁ κ hκ) (mL₁ κ' hκ') (apart₁ hκ hκ' hne)
        ((ok κ hκ).accounts₁ ι' hι' y hy) ((ok κ' hκ').accounts₁ ι'' hι'' y hy')).elim
  · obtain ⟨κ, hκ, hι'⟩ := mem_mkW_resW_isl.mp hι'
    obtain ⟨κ', hκ', hι''⟩ := mem_mkW_resW_isl.mp hι''
    by_cases hne : κ = κ'
    · subst hne; exact (ok κ hκ).locs₂ ι' hι' ι'' hι'' y hy hy'
    · exact (D.side₂.accounts_apart (mL₂ κ hκ) (mL₂ κ' hκ') (apart₂ hκ hκ' hne)
        ((ok κ hκ).accounts₂ ι' hι' y hy) ((ok κ' hκ').accounts₂ ι'' hι'' y hy')).elim
  · obtain ⟨κ, hκ, h⟩ := mem_mkW_resW_isl.mp hι'
    exact (ok κ hκ).just ι' h
  · obtain ⟨κ, hκ, h⟩ := mem_mkW_resW_isl.mp hι'
    exact (ok κ hκ).base ι' h

end Construction

-------------------------------
-- The world is a tick world --
-------------------------------

/-- **The world built for a part of the world is a tick world of it**, once the
construction is done for its islands. -/
theorem tick_of_done (D : Input) (X : World) (hX : X.Wf (D.i + 1)) (hXW : X.le D.W)
    (done : ∀ κ ∈ X.isl, IslDone D κ) (P₁ P₂ : Env)
    (T₁ : MTick X.ε₁ D.τ.ev₁ P₁) (T₂ : MTick X.ε₂ D.τ.ev₂ P₂) (hP₁ : ⊢ P₁ ⦂Env) (hP₂ : ⊢ P₂ ⦂Env)
    (hc₁ : D.W.Δ₁.le P₁.chans) (hc₂ : D.W.Δ₂.le P₂.chans)
    (past₁ : ∀ l ∈ X.ε₁.now, Past D.W.ε₁ D.τ.ev₁ D.m₁ D.a₁ l P₁)
    (past₂ : ∀ l ∈ X.ε₂.now, Past D.W.ε₂ D.τ.ev₂ D.m₂ D.a₂ l P₂) :
    (∀ κ ∈ X.isl, IslOK D (mkW D.W (resW D X) P₁ P₂) κ) ∧
      Tick D.i X D.τ (mkW D.W (resW D X) P₁ P₂) := by
  have ok : ∀ κ ∈ X.isl, IslOK D (mkW D.W (resW D X) P₁ P₂) κ := fun κ hκ =>
    IslOK.of_done hX hXW hκ (done κ hκ) past₁ past₂
  refine ⟨ok, ?_, T₁, T₂, fun c₁ c₂ h => mkW_resW_ρ.mpr (.inl (hXW.bij h)),
    ⟨fun l hl => (past₁ l hl).mem, fun l hl => (past₂ l hl).mem⟩,
    fun κ hκ => (ok κ hκ).reest, mkW_resW_wf hX hXW ok hP₁ hP₂ hc₁ hc₂ past₁ past₂⟩
  have hτ := D.rel
  cases e : D.τ with
  | both e₁ e₂ =>
      rw [e] at hτ
      exact Chans.EventRel.mono hτ hc₁ hc₂ fun c₁ c₂ b => mkW_resW_ρ.mpr (.inl b)
  | left ev =>
      rw [e] at hτ
      refine ⟨hτ.1.le hc₁, fun c hb => ?_⟩
      rcases mkW_resW_ρ.mp hb with hb | ⟨κ, hκ, hb⟩
      · exact hτ.2 c hb
      · exact D.side₁.newChan_not_mem (fun x hx => AList.le.mem hXW.now₁ (hX.mem_locs₁ κ hκ x hx))
          ((ok κ hκ).pair hb).1 hτ.1.chan_mem
  | right ev =>
      rw [e] at hτ
      refine ⟨hτ.1.le hc₂, fun c hb => ?_⟩
      rcases mkW_resW_ρ.mp hb with hb | ⟨κ, hκ, hb⟩
      · exact hτ.2 c hb
      · exact D.side₂.newChan_not_mem (fun x hx => AList.le.mem hXW.now₂ (hX.mem_locs₂ κ hκ x hx))
          ((ok κ hκ).pair hb).2.1 hτ.1.chan_mem

/-- **The moment world leaves alone what the owned signals' updates allocated**
(`Seen`), once the construction is done for the base's islands. -/
lemma seen_of_done {D : Input} {X : World} (hX : X.Wf (D.i + 1)) (hXW : X.le D.W) {κ : Island} :
    κ ∈ X.isl → (∀ κ' ∈ κ.base.isl, IslOK D (momW D κ) κ') →
    Tick D.i (κ.base.cut κ.o₁ κ.o₂) D.τ (cutW D κ) →
    Seen (Tick D.i) κ.base κ.o₁ κ.o₂ D.τ (momW D κ) (cutW D κ)
      (advOf D.m₁ D.a₁ κ.h₁ κ.o₁) (advOf D.m₂ D.a₂ κ.h₂ κ.o₂) := by
  intro hκ okB TC
  have j := hX.just κ hκ
  have hbase : κ.base.Wf (D.i + 1) := hX.base κ hκ
  obtain ⟨mW₁, mW₂, hbW, b₁, b₂⟩ := IslandOf.inW hX hXW hκ
  have hne : ∀ κ' ∈ κ.base.isl, κ ≠ κ' := by
    rintro κ' h' rfl
    exact Heap.not_mem_below_self (AList.le.mem j.below₁ (hbase.mem κ h').1)
  have dis₁ : ∀ κ' ∈ κ.base.isl, ∀ r ∈ κ.o₁.toList, r ∉ κ'.locs₁ := fun κ' h' r hr hx =>
    hne κ' h' (hX.locs₁ κ hκ κ' (j.le.isl κ' h') r (List.mem_cons_of_mem _ hr) hx)
  have dis₂ : ∀ κ' ∈ κ.base.isl, ∀ r ∈ κ.o₂.toList, r ∉ κ'.locs₂ := fun κ' h' r hr hx =>
    hne κ' h' (hX.locs₂ κ hκ κ' (j.le.isl κ' h') r (List.mem_cons_of_mem _ hr) hx)
  have mB₁ : ∀ κ' ∈ κ.base.isl, ∀ x ∈ κ'.locs₁, x ∈ D.W.ε₁.now := fun κ' h' x hx =>
    AList.le.mem hbW.now₁ (hbase.mem_locs₁ κ' h' x hx)
  have mB₂ : ∀ κ' ∈ κ.base.isl, ∀ x ∈ κ'.locs₂, x ∈ D.W.ε₂.now := fun κ' h' x hx =>
    AList.le.mem hbW.now₂ (hbase.mem_locs₂ κ' h' x hx)
  have mo₁ : ∀ r ∈ κ.o₁.toList, r ∈ D.W.ε₁.now := fun r hr =>
    AList.le.mem hbW.now₁ (j.own₁ r (by simpa using hr))
  have mo₂ : ∀ r ∈ κ.o₂.toList, r ∈ D.W.ε₂.now := fun r hr =>
    AList.le.mem hbW.now₂ (j.own₂ r (by simpa using hr))
  have pairW : ∀ {c₁ c₂}, D.W.ρ c₁ c₂ → c₁ ∈ D.W.Δ₁ ∧ c₂ ∈ D.W.Δ₂ := fun h => D.wf.ch.mem h
  have OS₁ := D.side₁.ownSide (ε₀ := κ.base.ε₁) (ow := κ.o₁) mW₁ hbW.now₁
    (fun r hr => AList.le.mem b₁ (j.own₁ r hr))
  have OS₂ := D.side₂.ownSide (ε₀ := κ.base.ε₂) (ow := κ.o₂) mW₂ hbW.now₂
    (fun r hr => AList.le.mem b₂ (j.own₂ r hr))
  have hcle : (cutW D κ).le (momW D κ) :=
    mkW_resW_le (fun κ' h' => (World.mem_cut_isl.mp h').1)
      (OS₁.grow_now.trans OS₁.now_le) (OS₂.grow_now.trans OS₂.now_le)
      (OS₁.grow_chans.trans OS₁.chans_le) (OS₂.grow_chans.trans OS₂.chans_le)
  refine ⟨fun X' hX' b₁' b₂' hm => TC.of_le (World.le_cut hX' b₁' b₂' hm), hcle.bij, hcle.isl,
    OS₁, OS₂, fun c₁ c₂ hb hA => ?_, fun c₁ c₂ hb hA => ?_, fun ι hι x hx => ?_,
    fun ι hι x hx => ?_⟩
  · by_contra hn
    have hN : NewChan D.m₁ D.a₁ κ.o₁.toList c₁ := newChan_of_ownC ⟨hA, hn⟩
    rcases mkW_resW_ρ.mp hb with hb | ⟨κ', h', hb⟩
    · exact D.side₁.newChan_not_mem mo₁ hN (pairW hb).1
    · exact D.side₁.newChan_apart mo₁ (mB₁ κ' h') (dis₁ κ' h') hN ((okB κ' h').pair hb).1
  · by_contra hn
    have hN : NewChan D.m₂ D.a₂ κ.o₂.toList c₂ := newChan_of_ownC ⟨hA, hn⟩
    rcases mkW_resW_ρ.mp hb with hb | ⟨κ', h', hb⟩
    · exact D.side₂.newChan_not_mem mo₂ hN (pairW hb).2
    · exact D.side₂.newChan_apart mo₂ (mB₂ κ' h') (dis₂ κ' h') hN ((okB κ' h').pair hb).2.1
  · obtain ⟨κ', h', hι'⟩ := mem_mkW_resW_isl.mp hι
    have hB := (okB κ' h').accounts₁ ι hι' x hx
    refine ⟨fun hr => D.side₁.accounts_apart mo₁ (mB₁ κ' h') (dis₁ κ' h')
      (.inl (by simpa using hr)) hB, fun hA => ?_⟩
    by_contra hn
    exact D.side₁.accounts_apart mo₁ (mB₁ κ' h') (dis₁ κ' h') (accounts_of_ownL (.inr ⟨hA, hn⟩)) hB
  · obtain ⟨κ', h', hι'⟩ := mem_mkW_resW_isl.mp hι
    have hB := (okB κ' h').accounts₂ ι hι' x hx
    refine ⟨fun hr => D.side₂.accounts_apart mo₂ (mB₂ κ' h') (dis₂ κ' h')
      (.inl (by simpa using hr)) hB, fun hA => ?_⟩
    by_contra hn
    exact D.side₂.accounts_apart mo₂ (mB₂ κ' h') (dis₂ κ' h') (accounts_of_ownL (.inr ⟨hA, hn⟩)) hB

/-- **The construction is done for every island** of a well-formed part of the
world, by induction through the bases of islands. -/
theorem islDone (D : Input) :
    ∀ κ : Island, (∃ X : World, X.Wf (D.i + 1) ∧ X.le D.W ∧ κ ∈ X.isl) → IslDone D κ := by
  intro κ
  induction hn : sizeOf κ using Nat.strong_induction_on generalizing κ with
  | _ n ih =>
  subst hn
  rintro ⟨X, hX, hXW, hκ⟩
  have j := hX.just κ hκ
  obtain ⟨s₁, s₂, l₁, l₂, -, -, O⟩ := j.tails
  have hbase : κ.base.Wf (D.i + 1) := hX.base κ hκ
  obtain ⟨mW₁, mW₂, hbW, b₁, b₂⟩ := IslandOf.inW hX hXW hκ
  have doneB : ∀ κ' ∈ κ.base.isl, IslDone D κ' := fun κ' h' =>
    ih _ (Island.sizeOf_lt h') κ' rfl ⟨κ.base, hbase, hbW, h'⟩
  obtain ⟨okB, TM⟩ := tick_of_done D κ.base hbase hbW doneB (D.m₁ κ.h₁) (D.m₂ κ.h₂)
    (D.side₁.tick κ.h₁ mW₁ κ.base.ε₁ b₁ hbW.chans₁) (D.side₂.tick κ.h₂ mW₂ κ.base.ε₂ b₂ hbW.chans₂)
    (D.side₁.typed κ.h₁ mW₁) (D.side₂.typed κ.h₂ mW₂) (D.side₁.chans κ.h₁ mW₁)
    (D.side₂.chans κ.h₂ mW₂) (fun l hl => D.side₁.older κ.h₁ mW₁ l (AList.le.mem b₁ hl))
    (fun l hl => D.side₂.older κ.h₂ mW₂ l (AList.le.mem b₂ hl))
  obtain ⟨TC₁, EC₁, CC₁, PC₁⟩ := D.side₁.cut (σ := κ.base.σ₁) (Δ := κ.base.Δ₁) (ow := κ.o₁) mW₁ b₁
    hbW.chans₁ j.own₁
  obtain ⟨TC₂, EC₂, CC₂, PC₂⟩ := D.side₂.cut (σ := κ.base.σ₂) (Δ := κ.base.Δ₂) (ow := κ.o₂) mW₂ b₂
    hbW.chans₂ j.own₂
  obtain ⟨-, TC⟩ := tick_of_done D (κ.base.cut κ.o₁ κ.o₂)
    (World.WfAt.cut hbase j.own₁ j.own₂) (World.cut_le.trans hbW)
    (fun κ' h' => doneB κ' (World.mem_cut_isl.mp h').1)
    (momOf D.m₁ κ.h₁ κ.o₁) (momOf D.m₂ κ.h₂ κ.o₂) TC₁ TC₂ EC₁ EC₂ CC₁ CC₂ PC₁ PC₂
  rw [← storedTail_of_lookup (AList.le.lookup hXW.now₁ l₁),
    ← storedTail_of_lookup (AList.le.lookup hXW.now₂ l₂)] at O
  obtain ⟨ag, ku⟩ := kept_or_updated TM (seen_of_done hX hXW hκ okB TC) O
  exact ⟨TM, ag, ku⟩

end TickWorld

/-- **Tick worlds exist.** A tick of a well-formed world's machines on related
events, past all its signals into well-typed environments, has a tick world one
index down. -/
theorem Tick.exists {i} {W : World} {τ : TickEv} {ε₁ ε₂ : Env} (hW : W.Wf (i + 1)) (hτ : τ.Rel W.ch)
    (T₁ : MTick W.ε₁ τ.ev₁ ε₁) (T₂ : MTick W.ε₂ τ.ev₂ ε₂) (hp₁ : ∀ l ∈ W.ε₁.now, l ∈ ε₁.now)
    (hp₂ : ∀ l ∈ W.ε₂.now, l ∈ ε₂.now) (hε₁ : ⊢ ε₁ ⦂Env) (hε₂ : ⊢ ε₂ ⦂Env) :
    ∃ W', Tick i W τ W' ∧ W'.ε₁ = ε₁ ∧ W'.ε₂ = ε₂ := by
  obtain ⟨m₁, a₁, S₁, F₁⟩ := MTick.side T₁ hp₁ hε₁
  obtain ⟨m₂, a₂, S₂, F₂⟩ := MTick.side T₂ hp₂ hε₂
  let D : TickWorld.Input := ⟨i, W, τ, m₁, a₁, m₂, a₂, hW, hτ, S₁, S₂⟩
  exact ⟨_, (TickWorld.tick_of_done D W hW (World.le.refl W)
    (fun κ hκ => TickWorld.islDone D κ ⟨W, hW, World.le.refl W, hκ⟩) ε₁ ε₂ T₁ T₂ hε₁ hε₂
    T₁.chans_le T₂.chans_le F₁ F₂).2, rfl, rfl⟩

end Equality
