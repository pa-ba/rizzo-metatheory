import Rizzo.Updates
import Rizzo.MainResults
import Rizzo.Frame

/-!
Garbage collection between signal updates: a reactive step may replace the store by a
safe collection (`SafeGc`), one that never frees a signal the machine value or a kept
signal refers to (kept, not merely reachable). Plain and collected runs are related by
a simulation up to renaming of locations and channels (`GcSim`).
-/

open Term

/-- The locations a stored signal refers to (head and tail). -/
def Sig.locs (s : Sig) : Finset Loc := s.head.val.locs ∪ s.tail.val.locs

-----------------------------------
-- Safe collections              --
-----------------------------------

/-- **A safe collection** `σ'` of `σ` for the machine value `v`: sublists of
the heaps (same contents, same order) that keep every signal `v` or a kept
signal refers to. -/
structure SafeGc (v : MVal) (σ σ' : Store) : Prop where
  now : σ'.now.le σ.now
  earlier : σ'.earlier.le σ.earlier
  root : ∀ l ∈ v.val.locs, l ∈ σ → l ∈ σ'
  sig : ∀ l (s : Sig), s ∈ σ'.now.lookup l ∨ s ∈ σ'.earlier.lookup l →
    ∀ l' ∈ s.locs, l' ∈ σ → l' ∈ σ'

-----------------------------------
-- The collected semantics       --
-----------------------------------

/-- The update sequence of a machine whose value is `v`, in which the
store may be replaced by a safe collection of it between two updates. -/
inductive UpdatesGc (v : MVal) : Env → Event → Env → Prop where
  | nil : UpdatesGc v ε e ε
  | upd : ε₁ [e]⇒ ε₂ → UpdatesGc v ε₂ e ε₃ → UpdatesGc v ε₁ e ε₃
  | gc : SafeGc v σ σ' → UpdatesGc v (σ' ⧸ Δ) e ε' → UpdatesGc v (σ ⧸ Δ) e ε'

notation : 80 ε : 90 " [" e : 90 "]⇒*[" v : 90 "] " ε' : 90 => UpdatesGc v ε e ε'

/-- A reactive step whose update sequence may collect. -/
inductive ReactStepGc : MVal × Heap × ChanCtx → Event → MVal × Heap × ChanCtx → Prop where
  | react : (∅ ✓[D] η ⧸ Δ) [e]⇒*[v] (η' ✓[D'] ∅ ⧸ Δ') →
      ReactStepGc (v, η, Δ) e (v, η', Δ')

notation : 80 x : 90 " [" e : 90 "]⟹ᵍᶜ " y : 90 => ReactStepGc x e y

/-- A run whose reactive steps may collect, with a well-typed event at
each step. -/
inductive StepsGc : Term × ChanCtx → Events → MVal × Heap × ChanCtx → Prop where
  | init : (t, Δ) init⟹ (v, η, Δ') → StepsGc (t, Δ) [] (v, η, Δ')
  | react : StepsGc (t, Δ₀) τ (v, η, Δ) → ⊢[Δ] e ⦂Event →
      (v, η, Δ) [e]⟹ᵍᶜ (v', η', Δ') → StepsGc (t, Δ₀) (e :: τ) (v', η', Δ')

notation : 80 x : 90 " [ " τ : 90 " ]⟹+ᵍᶜ " y : 90 => StepsGc x τ y

/-- What a run that may collect shows: its value with its heap
substituted in. -/
inductive ReactsGc : Term × ChanCtx → Events → Term × ChanCtx → Prop where
  | reacts : (t, Δ) [τ]⟹+ᵍᶜ (v, η, Δ') → ReactsGc (t, Δ) τ (v.val.heapSub η, Δ')

notation : 80 x : 90 " [ " τ : 90 " ]⤳ᵍᶜ " y : 90 => ReactsGc x τ y

-----------------------------------
-- The plain semantics           --
-----------------------------------

/-- A plain update sequence is one that collects nothing. -/
lemma Updates.toGc {v : MVal} : ε [e]⇒* ε' → ε [e]⇒*[v] ε' := by
  intro U
  induction U with
  | nil => exact .nil
  | cons R _ ih => exact .upd R ih

lemma ReactStep.toGc : p [e]⟹ q → p [e]⟹ᵍᶜ q := by
  intro R
  cases R with | react U => exact .react U.toGc

/-- A plain run is a run that collects nothing. -/
lemma Steps.toGc : c [τ]⟹+ d → c [τ]⟹+ᵍᶜ d := by
  intro R
  induction R with
  | init I => exact .init I
  | react _ he R ih => exact .react ih he R.toGc

lemma Reacts.toGc : c [τ]⤳ r → c [τ]⤳ᵍᶜ r := by
  intro R
  cases R with | reacts S => exact .reacts S.toGc

-----------------------------------
-- Stored tails up to a renaming --
-----------------------------------

/-- The entries of a heap after an entry that a sublist holds include
what the sublist holds after it. -/
lemma afterLoc_of_cons_sublist {x : Σ _ : Loc, Sig} {B : List (Σ _ : Loc, Sig)} :
    ∀ {es : List (Σ _ : Loc, Sig)}, (x :: B).Sublist es → B.Sublist (afterLoc x.1 es)
  | [], h => absurd h (by simp)
  | e :: es, h => by
      rw [afterLoc]
      split
      · cases h with
        | cons _ h => exact (List.sublist_cons_self _ _).trans h
        | cons_cons _ h => exact h
      · rename_i hne
        cases h with
        | cons _ h => exact afterLoc_of_cons_sublist h
        | cons_cons _ h => exact absurd rfl hne

/-- What a sublist holds before an entry is not after it in the list. -/
lemma afterLoc_not_mem_of_sublist {x y : Σ _ : Loc, Sig} :
    ∀ {A B es : List (Σ _ : Loc, Sig)}, es.NodupKeys → (A ++ x :: B).Sublist es → y ∈ A →
      y.1 ∉ (afterLoc x.1 es).keys
  | [], _, _, _, _, hy => absurd hy (List.not_mem_nil)
  | _ :: _, _, [], _, h, _ => absurd h (by simp)
  | a :: A, B, e :: es, hnd, h, hy => by
      have hnd' : es.NodupKeys := List.nodupKeys_of_nodupKeys_cons hnd
      have he : e.1 ∉ es.keys := by
        unfold List.NodupKeys at hnd; simp only [List.keys_cons, List.nodup_cons] at hnd
        exact hnd.1
      have hx : ∀ {L}, (L ++ x :: B).Sublist es → afterLoc x.1 (e :: es) = afterLoc x.1 es := by
        intro L hL
        have hxe : x ∈ es := hL.subset (by simp)
        rw [afterLoc, ite_eq_right]
        exact fun h' => he (h' ▸ List.mem_keys_of_mem hxe)
      cases h with
      | cons _ h =>
          rw [hx (L := a :: A) h]
          exact afterLoc_not_mem_of_sublist hnd' h hy
      | cons_cons _ h =>
          rw [hx h]
          rcases List.mem_cons.mp hy with rfl | hy
          · exact fun h' => he (keys_afterLoc_sub h')
          · exact afterLoc_not_mem_of_sublist hnd' h hy

/-- An entry of a sublist of a heap's entries is what the heap holds at
its location. -/
lemma Heap.lookup_of_sublist {η : Heap} {L : List (Σ _ : Loc, Sig)} {x : Σ _ : Loc, Sig} :
    L.Sublist η.entries → x ∈ L → η.lookup x.1 = some x.2 :=
  fun h hx => Option.mem_def.mp (AList.mem_lookup_iff.mpr (h.subset hx))

lemma Heap.mem_of_sublist {η : Heap} {L : List (Σ _ : Loc, Sig)} {x : Σ _ : Loc, Sig} :
    L.Sublist η.entries → x ∈ L → x.1 ∈ η :=
  fun h hx => AList.mem_keys.mp (List.mem_keys_of_mem (h.subset hx))

lemma Heap.lookup_of_map_snd {α} {η : Heap} {ps : List (α × Σ _ : Loc, Sig)} {p} :
    ps.map Prod.snd = η.entries → p ∈ ps → η.lookup p.2.1 = some p.2.2 :=
  fun h hp => Heap.lookup_of_sublist (h ▸ List.Sublist.refl _) (List.mem_map_of_mem hp)

lemma Heap.mem_of_map_snd {α} {η : Heap} {ps : List (α × Σ _ : Loc, Sig)} {p} :
    ps.map Prod.snd = η.entries → p ∈ ps → p.2.1 ∈ η :=
  fun h hp => Heap.mem_of_sublist (h ▸ List.Sublist.refl _) (List.mem_map_of_mem hp)

/-- **Related signals reach related tails**, when the second heap's signals
are, in order, related to some of the first's (`ps`), and every location `φ`
relates is in a pair or in neither heap. -/
lemma Heap.tailOf.ren {φ : LocRel} {ρ : ChanRen} {η₁ : Heap} {l₁ : Loc} :
    ∀ {η₂ : Heap} {l₂ : Loc} {ps : List ((Σ _ : Loc, Sig) × (Σ _ : Loc, Sig))},
    (ps.map Prod.fst).Sublist η₁.entries → (ps.map Prod.snd).Sublist η₂.entries →
    (∀ p ∈ ps, Sig.Ren φ ρ p.1.2 p.2.2) →
    (∀ a b, φ a b → (∃ p ∈ ps, p.1.1 = a ∧ p.2.1 = b) ∨ (a ∉ η₁ ∧ b ∉ η₂)) →
    φ l₁ l₂ → Term.Ren φ ρ (η₁.tailOf l₁).val (η₂.tailOf l₂).val := by
  induction η₁, l₁ using Heap.tailOf.induct with
  | case1 η l A hd b l' _ hlook ih =>
      intro η₂ l₂ ps h₁ h₂ hR hφ hr
      rcases hφ _ _ hr with ⟨p, hp, hl, rfl⟩ | ⟨hn, -⟩
      · subst hl
        have e₁ := Heap.lookup_of_sublist h₁ (List.mem_map_of_mem hp)
        have e₂ := Heap.lookup_of_sublist h₂ (List.mem_map_of_mem hp)
        have rs := hR p hp
        rw [hlook, Option.some.injEq] at e₁
        rw [← e₁] at rs
        obtain ⟨l₂', ht, rl⟩ := rs.2.2.2.tail_inv
        rw [Heap.tailOf_tail hlook rfl, Heap.tailOf_tail e₂ ht]
        obtain ⟨pre, post, rfl⟩ := List.append_of_mem hp
        simp only [List.map_append, List.map_cons] at h₁ h₂
        refine ih (ps := post) ?_ ?_ (fun q hq => hR q (by simp [hq])) ?_ rl
        · exact afterLoc_of_cons_sublist (List.sublist_append_right _ _ |>.trans h₁)
        · exact afterLoc_of_cons_sublist (List.sublist_append_right _ _ |>.trans h₂)
        · intro a c hac
          rcases hφ a c hac with ⟨q, hq, rfl, rfl⟩ | ⟨na, nc⟩
          · rcases List.mem_append.mp hq with hq | hq
            · exact .inr ⟨afterLoc_not_mem_of_sublist η.nodupKeys h₁ (List.mem_map_of_mem hq),
                afterLoc_not_mem_of_sublist η₂.nodupKeys h₂ (List.mem_map_of_mem hq)⟩
            rcases List.mem_cons.mp hq with rfl | hq
            · exact .inr ⟨Heap.not_mem_below_self, Heap.not_mem_below_self⟩
            · exact .inl ⟨q, hq, rfl, rfl⟩
          · exact .inr ⟨fun h => na (Heap.below_le.mem h), fun h => nc (Heap.below_le.mem h)⟩
      · exact absurd (AList.mem_of_lookup_eq_some hlook) hn
  | case2 η l hn =>
      intro η₂ l₂ ps h₁ h₂ hR hφ hr
      have n₁ : ∀ s l', η.lookup l = some s → s.tail ≠ MVal.tail l' := by
        intro s l' hs ht
        obtain ⟨A, hd, b, tl⟩ := s
        simp only at ht; subst ht
        exact hn A hd b l' _ hs
      rw [Heap.tailOf_not_tail n₁, Heap.tailOf_not_tail]
      · exact .tail (.loc hr)
      intro s l' hs ht
      rcases hφ _ _ hr with ⟨p, hp, rfl, rfl⟩ | ⟨-, hn₂⟩
      · have e₁ := Heap.lookup_of_sublist h₁ (List.mem_map_of_mem hp)
        have e₂ := Heap.lookup_of_sublist h₂ (List.mem_map_of_mem hp)
        rw [hs, Option.some.injEq] at e₂
        have rt := (hR p hp).2.2.2.swap
        rw [← e₂, ht] at rt
        obtain ⟨l₁', ht₁, -⟩ := rt.tail_inv
        exact n₁ _ _ e₁ ht₁
      · exact hn₂ (AList.mem_of_lookup_eq_some hs)

/-- The contents that an update stores for related signals are related,
in heaps as in `Heap.tailOf.ren`. -/
lemma Sig.tickAt.ren {φ : LocRel} {ρ : ChanRen} {η₁ η₂ : Heap} {l₁ l₂ : Loc} {s₁ s₂ : Sig}
    {ps : List ((Σ _ : Loc, Sig) × (Σ _ : Loc, Sig))} :
    (ps.map Prod.fst).Sublist η₁.entries → (ps.map Prod.snd).Sublist η₂.entries →
    (∀ p ∈ ps, Sig.Ren φ ρ p.1.2 p.2.2) →
    (∀ a b, φ a b → (∃ p ∈ ps, p.1.1 = a ∧ p.2.1 = b) ∨ (a ∉ η₁ ∧ b ∉ η₂)) →
    Sig.Ren φ ρ s₁ s₂ → φ l₁ l₂ → Sig.Ren φ ρ (s₁.tickAt η₁ l₁) (s₂.tickAt η₂ l₂) :=
  fun h₁ h₂ hR hφ rs hr => ⟨rs.1, rfl, rs.2.2.1, Heap.tailOf.ren h₁ h₂ hR hφ hr⟩

-----------------------------------
-- The simulation invariant      --
-----------------------------------

/-- Signals equal up to the renaming but for their flags. Updates read flags
only in the now heap, so those of the earlier heap do not matter. -/
def Sig.RenAnyFlag (φ : LocRel) (ρ : ChanRen) (s₁ s₂ : Sig) : Prop :=
  s₁.type = s₂.type ∧ Term.Ren φ ρ s₁.head.val s₂.head.val ∧ Term.Ren φ ρ s₁.tail.val s₂.tail.val

lemma Sig.Ren.anyFlag {φ : LocRel} {ρ : ChanRen} {s₁ s₂ : Sig} :
    Sig.Ren φ ρ s₁ s₂ → Sig.RenAnyFlag φ ρ s₁ s₂ :=
  fun h => ⟨h.1, h.2.2.1, h.2.2.2⟩

lemma Sig.RenAnyFlag.mono {φ φ' : LocRel} {ρ ρ' : ChanRen} (hφ : φ ≤ φ') (hρ : ρ ≤ ρ')
    {s₁ s₂ : Sig} (h : Sig.RenAnyFlag φ ρ s₁ s₂) : Sig.RenAnyFlag φ' ρ' s₁ s₂ :=
  ⟨h.1, h.2.1.mono hφ hρ, h.2.2.mono hφ hρ⟩

/-- **The collected machine `(v₂, ε₂)` simulates the plain one `(v₁, ε₁)`.**
Each heap of `ε₂` is the second components of pairs whose first components
are, in order, entries of the same heap of `ε₁` with related contents (but
for the flags in the earlier heaps); `φ` relates exactly the pairs'
locations. Unpaired plain signals are *junk*. `ρ` pairs channels at the same
type and is the identity on `Δ`. -/
structure GcSim (Δ : ChanCtx) (φ : LocRel) (ρ : ChanRen) (v₁ : MVal) (ε₁ : Env) (v₂ : MVal)
    (ε₂ : Env) : Prop where
  val : Term.Ren φ ρ v₁.val v₂.val
  heaps : ∃ psN psE : List ((Σ _ : Loc, Sig) × (Σ _ : Loc, Sig)),
    (psN.map Prod.fst).Sublist ε₁.now.entries ∧ psN.map Prod.snd = ε₂.now.entries ∧
    (psE.map Prod.fst).Sublist ε₁.earlier.entries ∧ psE.map Prod.snd = ε₂.earlier.entries ∧
    (∀ p ∈ psN, Sig.Ren φ ρ p.1.2 p.2.2) ∧ (∀ p ∈ psE, Sig.RenAnyFlag φ ρ p.1.2 p.2.2) ∧
    ∀ l₁ l₂, φ l₁ l₂ ↔ ∃ p ∈ psN ++ psE, p.1.1 = l₁ ∧ p.2.1 = l₂
  chans : ∃ cs : List (Chan × Chan × Typ),
    (cs.map fun c => (⟨c.1, c.2.2⟩ : Σ _ : Chan, Typ)).Sublist ε₁.chans.entries ∧
    cs.map (fun c => (⟨c.2.1, c.2.2⟩ : Σ _ : Chan, Typ)) = ε₂.chans.entries ∧
    ∀ κ₁ κ₂, ρ κ₁ κ₂ ↔ ∃ A, (κ₁, κ₂, A) ∈ cs
  id : (ChanRen.id Δ).Le ρ

namespace GcSim

variable {Δ : ChanCtx} {φ φ' : LocRel} {ρ ρ' : ChanRen} {v₁ v₂ : MVal} {ε₁ ε₂ ε₁' ε₂' : Env}
  {l₁ l₂ : Loc} {κ : Chan}

/-- The now heaps correspond under the renaming. -/
lemma heapRen : GcSim Δ φ ρ v₁ ε₁ v₂ ε₂ → HeapRen φ ρ ε₁ ε₂ := by
  intro S
  obtain ⟨psN, psE, hN₁, hN₂, hE₁, hE₂, hR, -, hφ⟩ := S.heaps
  refine ⟨fun a b s₁ hr hl => ?_, fun a b hr => ?_, fun a b hr => ?_⟩
  · obtain ⟨p, hp, rfl, rfl⟩ := (hφ a b).mp hr
    rcases List.mem_append.mp hp with hp | hp
    · have e₁ := Heap.lookup_of_sublist hN₁ (List.mem_map_of_mem hp)
      rw [hl, Option.some.injEq] at e₁
      exact ⟨p.2.2, Heap.lookup_of_map_snd hN₂ hp, e₁ ▸ hR p hp⟩
    · exact absurd (Heap.mem_of_sublist hE₁ (List.mem_map_of_mem hp))
        (ε₁.store.disjoint _ (AList.mem_of_lookup_eq_some hl))
  · obtain ⟨p, hp, rfl, rfl⟩ := (hφ a b).mp hr
    rcases List.mem_append.mp hp with hp | hp
    · exact .inl (Heap.mem_of_sublist hN₁ (List.mem_map_of_mem hp))
    · exact .inr (Heap.mem_of_sublist hE₁ (List.mem_map_of_mem hp))
  · obtain ⟨p, hp, rfl, rfl⟩ := (hφ a b).mp hr
    rcases List.mem_append.mp hp with hp | hp
    · exact .inl (Heap.mem_of_map_snd hN₂ hp)
    · exact .inr (Heap.mem_of_map_snd hE₂ hp)

/-- A signal of the collected now heap is related only to one of the
plain now heap. -/
lemma back : GcSim Δ φ ρ v₁ ε₁ v₂ ε₂ → φ l₁ l₂ → l₂ ∈ ε₂.now → l₁ ∈ ε₁.now := by
  intro S hr hl
  obtain ⟨psN, psE, hN₁, hN₂, hE₁, hE₂, -, -, hφ⟩ := S.heaps
  obtain ⟨p, hp, rfl, rfl⟩ := (hφ _ _).mp hr
  rcases List.mem_append.mp hp with hp | hp
  · exact Heap.mem_of_sublist hN₁ (List.mem_map_of_mem hp)
  · exact absurd (Heap.mem_of_map_snd hE₂ hp) (ε₂.store.disjoint _ hl)

/-- A location that `φ` relates is in a pair of the now heaps, or in
neither now heap. -/
lemma now_or : GcSim Δ φ ρ v₁ ε₁ v₂ ε₂ → ∃ psN : List ((Σ _ : Loc, Sig) × (Σ _ : Loc, Sig)),
    (psN.map Prod.fst).Sublist ε₁.now.entries ∧ (psN.map Prod.snd).Sublist ε₂.now.entries ∧
    (∀ p ∈ psN, Sig.Ren φ ρ p.1.2 p.2.2) ∧
    ∀ a b, φ a b → (∃ p ∈ psN, p.1.1 = a ∧ p.2.1 = b) ∨ (a ∉ ε₁.now ∧ b ∉ ε₂.now) := by
  intro S
  obtain ⟨psN, psE, hN₁, hN₂, hE₁, hE₂, hR, -, hφ⟩ := S.heaps
  refine ⟨psN, hN₁, (hN₂ ▸ List.Sublist.refl _), hR, fun a b hr => ?_⟩
  obtain ⟨p, hp, rfl, rfl⟩ := (hφ a b).mp hr
  rcases List.mem_append.mp hp with hp | hp
  · exact .inl ⟨p, hp, rfl, rfl⟩
  · exact .inr ⟨fun h => ε₁.store.disjoint _ h (Heap.mem_of_sublist hE₁ (List.mem_map_of_mem hp)),
      fun h => ε₂.store.disjoint _ h (Heap.mem_of_map_snd hE₂ hp)⟩

/-- The contents that an update stores for related signals of the now
heaps are related. -/
lemma tickAt {s₁ s₂ : Sig} : GcSim Δ φ ρ v₁ ε₁ v₂ ε₂ → Sig.Ren φ ρ s₁ s₂ → φ l₁ l₂ →
    Sig.Ren φ ρ (s₁.tickAt ε₁.now l₁) (s₂.tickAt ε₂.now l₂) := by
  intro S rs hr
  obtain ⟨psN, h₁, h₂, hR, hφ⟩ := S.now_or
  exact Sig.tickAt.ren h₁ h₂ hR hφ rs hr

/-- The renaming of the channels is between channels of the same type. -/
lemma typed : GcSim Δ φ ρ v₁ ε₁ v₂ ε₂ → ∀ ⦃κ₁ κ₂ : Chan⦄, ρ κ₁ κ₂ →
    ∃ B, ε₁.chans.lookup κ₁ = some B ∧ ε₂.chans.lookup κ₂ = some B := by
  intro S κ₁ κ₂ hb
  obtain ⟨cs, h₁, h₂, hρ⟩ := S.chans
  obtain ⟨B, hB⟩ := (hρ κ₁ κ₂).mp hb
  refine ⟨B, Option.mem_def.mp (AList.mem_lookup_iff.mpr (h₁.subset ?_)),
    Option.mem_def.mp (AList.mem_lookup_iff.mpr ?_)⟩
  · exact List.mem_map_of_mem (f := fun c : Chan × Chan × Typ => (⟨c.1, c.2.2⟩ : Σ _ : Chan, Typ)) hB
  · exact h₂ ▸ List.mem_map_of_mem (f := fun c : Chan × Chan × Typ => (⟨c.2.1, c.2.2⟩ : Σ _ : Chan, Typ)) hB

/-- The renaming of the channels is a function… -/
lemma func : GcSim Δ φ ρ v₁ ε₁ v₂ ε₂ → ∀ ⦃κ₁ κ₂ κ₂' : Chan⦄, ρ κ₁ κ₂ → ρ κ₁ κ₂' → κ₂ = κ₂' := by
  intro S κ₁ κ₂ κ₂' hb hb'
  obtain ⟨cs, h₁, -, hρ⟩ := S.chans
  have n₁ : (cs.map fun c => c.1).Nodup := by
    have := ε₁.chans.nodupKeys.sublist h₁
    unfold List.NodupKeys List.keys at this; simpa [List.map_map, Function.comp_def] using this
  obtain ⟨A, hA⟩ := (hρ κ₁ κ₂).mp hb
  obtain ⟨B, hB⟩ := (hρ κ₁ κ₂').mp hb'
  exact congrArg (fun c => c.2.1) (List.inj_on_of_nodup_map n₁ hA hB rfl)

/-- …and one to one. -/
lemma inj : GcSim Δ φ ρ v₁ ε₁ v₂ ε₂ → ∀ ⦃κ₁ κ₁' κ₂ : Chan⦄, ρ κ₁ κ₂ → ρ κ₁' κ₂ → κ₁ = κ₁' := by
  intro S κ₁ κ₁' κ₂ hb hb'
  obtain ⟨cs, -, h₂, hρ⟩ := S.chans
  have n₂ : (cs.map fun c => c.2.1).Nodup := by
    have := ε₂.chans.nodupKeys
    rw [← h₂] at this
    unfold List.NodupKeys List.keys at this; simpa [List.map_map, Function.comp_def] using this
  obtain ⟨A, hA⟩ := (hρ κ₁ κ₂).mp hb
  obtain ⟨B, hB⟩ := (hρ κ₁' κ₂).mp hb'
  exact congrArg (fun c => c.1) (List.inj_on_of_nodup_map n₂ hA hB rfl)

/-- Every channel of the collected machine is paired. -/
lemma total : GcSim Δ φ ρ v₁ ε₁ v₂ ε₂ → κ ∈ ε₂.chans → ∃ κ₁, ρ κ₁ κ := by
  intro S hκ
  obtain ⟨cs, -, h₂, hρ⟩ := S.chans
  obtain ⟨A, hA⟩ := List.mem_keys.mp (show κ ∈ ε₂.chans.entries.keys from AList.mem_keys.mpr hκ)
  rw [← h₂] at hA
  obtain ⟨⟨κ₁, κ₂, B⟩, hc, he⟩ := List.mem_map.mp hA
  simp only [Sigma.mk.inj_iff] at he
  obtain ⟨rfl, -⟩ := he
  exact ⟨κ₁, (hρ _ _).mpr ⟨B, hc⟩⟩

/-- **A lockstep growth keeps the simulation**: the pairs that it adds
are pairs of the now heaps and of the channel contexts. -/
lemma of_grows : GcSim Δ φ ρ v₁ ε₁ v₂ ε₂ → Grows φ φ' ε₁.store ε₁'.store ε₂.store ε₂'.store →
    GrowsC ρ ρ' ε₁.chans ε₁'.chans ε₂.chans ε₂'.chans → HeapRen φ' ρ' ε₁' ε₂' →
    GcSim Δ φ' ρ' v₁ ε₁' v₂ ε₂' := by
  intro S G K hh
  obtain ⟨psN, psE, hN₁, hN₂, hE₁, hE₂, hR, hRE, hφ⟩ := S.heaps
  obtain ⟨cs, c₁, c₂, hρ⟩ := S.chans
  refine ⟨S.val.mono G.le K.le, ?_, ?_, fun _ _ h => K.le _ _ (S.id h)⟩
  · have hle := G.le
    obtain ⟨ps, g₁, g₂, g₃, g₄, hg⟩ := G
    have hφ' : ∀ l₁ l₂, φ' l₁ l₂ ↔ ∃ p ∈ (ps ++ psN) ++ psE, p.1.1 = l₁ ∧ p.2.1 = l₂ := by
      intro l₁ l₂
      rw [hg, hφ]
      simp only [List.mem_append, or_and_right, exists_or, or_assoc, or_comm, or_left_comm]
    refine ⟨ps ++ psN, psE, ?_, ?_, ?_, ?_, fun p hp => ?_, fun p hp => (hRE p hp).mono hle K.le,
      hφ'⟩
    · show List.Sublist _ ε₁'.store.now.entries
      rw [g₁, List.map_append]; exact hN₁.append_left _
    · show _ = ε₂'.store.now.entries
      rw [g₂, List.map_append, hN₂]
    · show List.Sublist _ ε₁'.store.earlier.entries
      rw [g₃]; exact hE₁
    · show _ = ε₂'.store.earlier.entries
      rw [g₄]; exact hE₂
    · by_cases hp' : p ∈ ps
      · have e₁ : ε₁'.now.lookup p.1.1 = some p.1.2 :=
          Heap.lookup_of_sublist (L := ps.map Prod.fst ++ ε₁.now.entries)
            (by show List.Sublist _ ε₁'.store.now.entries; rw [g₁])
            (List.mem_append_left _ (List.mem_map_of_mem hp'))
        have e₂ : ε₂'.now.lookup p.2.1 = some p.2.2 :=
          Heap.lookup_of_sublist (L := ps.map Prod.snd ++ ε₂.now.entries)
            (by show List.Sublist _ ε₂'.store.now.entries; rw [g₂])
            (List.mem_append_left _ (List.mem_map_of_mem hp'))
        obtain ⟨s₂, hs₂, rs⟩ := hh.look ((hφ' _ _).mpr ⟨p, List.mem_append_left _ hp, rfl, rfl⟩) e₁
        rw [e₂, Option.some.injEq] at hs₂
        exact hs₂ ▸ rs
      · have hp'' : p ∈ psN := by
          simp only [List.mem_append] at hp; tauto
        exact (hR p hp'').mono hle K.le
  · obtain ⟨cs', k₁, k₂, hk⟩ := K
    refine ⟨cs' ++ cs, ?_, ?_, fun κ₁ κ₂ => ?_⟩
    · rw [k₁, List.map_append]; exact c₁.append_left _
    · rw [k₂, List.map_append, c₂]
    · rw [hk, hρ]
      simp only [List.mem_append, exists_or, or_comm]

/-- The pairs of the earlier heaps, when the collected one is not empty:
its oldest signal is paired last. -/
lemma split_last {psE : List ((Σ _ : Loc, Sig) × (Σ _ : Loc, Sig))} {ηE₂ : Heap} {s₂ : Sig}
    {p₂ : l₂ ∉ ηE₂} : psE.map Prod.snd = (ηE₂.concat l₂ s₂ p₂).entries →
    ∃ psE' x, psE = psE' ++ [(x, ⟨l₂, s₂⟩)] ∧ psE'.map Prod.snd = ηE₂.entries := by
  intro h
  simp only [AList.concat, List.concat_eq_append] at h
  obtain ⟨psE', ps, rfl, h', hs⟩ := List.map_eq_append_iff.mp h
  obtain ⟨⟨x, y⟩, rfl, hy⟩ := List.map_eq_singleton_iff.mp hs
  simp only at hy
  subst hy
  exact ⟨psE', x, rfl, h'⟩

/-- **The oldest signal of the collected earlier heap** is paired with a
signal of the plain earlier heap, and every signal of the plain earlier
heap older than that one is junk. -/
lemma oldest {ηE₂ : Heap} {s₂ : Sig} {p₂ : l₂ ∉ ηE₂} :
    GcSim Δ φ ρ v₁ ε₁ v₂ ε₂ → ε₂.earlier = ηE₂.concat l₂ s₂ p₂ →
    ∃ l₁ s₁, φ l₁ l₂ ∧ ε₁.earlier.lookup l₁ = some s₁ ∧ Sig.RenAnyFlag φ ρ s₁ s₂ ∧
      ∀ l ∈ ε₁.earlier.below l₁, ∀ l', ¬ φ l l' := by
  intro S hE
  obtain ⟨psN, psE, hN₁, hN₂, hE₁, hE₂, -, hR, hφ⟩ := S.heaps
  rw [hE] at hE₂
  obtain ⟨psE', x, rfl, -⟩ := split_last hE₂
  refine ⟨x.1, x.2, (hφ _ _).mpr ⟨(x, ⟨l₂, s₂⟩), by simp, rfl, rfl⟩,
    Heap.lookup_of_sublist hE₁ (by simp), hR (x, ⟨l₂, s₂⟩) (by simp), ?_⟩
  intro l hl l' hl'
  obtain ⟨r, hr, rfl, rfl⟩ := (hφ _ _).mp hl'
  have hlE : r.1.1 ∈ ε₁.earlier := Heap.below_le.mem hl
  simp only [List.map_append, List.map_cons, List.map_nil] at hE₁
  rcases List.mem_append.mp hr with hr | hr
  · exact ε₁.store.disjoint _ (Heap.mem_of_sublist hN₁ (List.mem_map_of_mem hr)) hlE
  rcases List.mem_append.mp hr with hr | hr
  · exact afterLoc_not_mem_of_sublist (B := []) ε₁.earlier.nodupKeys hE₁
      (List.mem_map_of_mem hr) hl
  · rw [List.mem_singleton.mp hr] at hl; exact Heap.not_mem_below_self hl

/-- The pairs of two machines whose oldest earlier signals are related:
the two signals are paired last, and their contents are related. -/
lemma split {ηN₁ ηE₁ ηN₂ ηE₂ : Heap} {s₁ s₂ : Sig} {Δ₁ Δ₂ : ChanCtx} {p₁ : l₁ ∉ ηE₁}
    {p₂ : l₂ ∉ ηE₂} {D₁ : ηN₁.Disjoint (ηE₁.concat l₁ s₁ p₁)}
    {D₂ : ηN₂.Disjoint (ηE₂.concat l₂ s₂ p₂)} :
    GcSim Δ φ ρ v₁ (ηN₁ ✓[D₁] ηE₁.concat l₁ s₁ p₁ ⧸ Δ₁) v₂ (ηN₂ ✓[D₂] ηE₂.concat l₂ s₂ p₂ ⧸ Δ₂) →
    φ l₁ l₂ → ∃ psN psE : List ((Σ _ : Loc, Sig) × (Σ _ : Loc, Sig)),
      (psN.map Prod.fst).Sublist ηN₁.entries ∧ psN.map Prod.snd = ηN₂.entries ∧
      (psE.map Prod.fst).Sublist ηE₁.entries ∧ psE.map Prod.snd = ηE₂.entries ∧
      (∀ p ∈ psN, Sig.Ren φ ρ p.1.2 p.2.2) ∧ (∀ p ∈ psE, Sig.RenAnyFlag φ ρ p.1.2 p.2.2) ∧
      Sig.RenAnyFlag φ ρ s₁ s₂ ∧
      ∀ a b, φ a b ↔ (l₁ = a ∧ l₂ = b) ∨ ∃ p ∈ psN ++ psE, p.1.1 = a ∧ p.2.1 = b := by
  intro S hr
  obtain ⟨psN, psE, hN₁, hN₂, hE₁, hE₂, hR, hRE, hφ⟩ := S.heaps
  obtain ⟨psE', x, rfl, hE₂'⟩ := split_last (p₂ := p₂) hE₂
  have hx : x.1 = l₁ := by
    obtain ⟨r, hr, h₁, h₂⟩ := (hφ _ _).mp hr
    rcases List.mem_append.mp hr with hr | hr
    · exact absurd (AList.mem_concat.mpr (.inr rfl))
        (D₂ _ (h₂ ▸ Heap.mem_of_map_snd hN₂ hr))
    rcases List.mem_append.mp hr with hr | hr
    · exact absurd (h₂ ▸ Heap.mem_of_map_snd hE₂' hr) p₂
    · rw [List.mem_singleton.mp hr] at h₁; exact h₁
  have hx' : x = ⟨l₁, s₁⟩ := by
    have := hE₁.subset (List.mem_map_of_mem (f := Prod.fst) (by simp : (x, (⟨l₂, s₂⟩ : Σ _ : Loc, Sig)) ∈ psE' ++ [(x, ⟨l₂, s₂⟩)]))
    simp only [AList.concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at this
    rcases this with h | h
    · exact absurd (hx ▸ AList.mem_keys.mp (List.mem_keys_of_mem h)) p₁
    · exact h
  subst hx'
  simp only [List.map_append, List.map_cons, List.map_nil] at hE₁
  refine ⟨psN, psE', hN₁, hN₂, ?_, hE₂', hR, fun p hp => hRE p (by simp [hp]),
    hRE (⟨l₁, s₁⟩, ⟨l₂, s₂⟩) (by simp), fun a b => ?_⟩
  · simp only [AList.concat, List.concat_eq_append] at hE₁
    exact (List.append_sublist_append_right _).mp hE₁
  · rw [hφ]
    simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left,
      or_comm, or_left_comm]

/-- Processing the oldest earlier signals of two machines, if they are
related, with related contents stored for them, keeps the simulation:
the pair moves from the earlier heaps to the now heaps. -/
lemma move {ηN₁ ηE₁ ηN₂ ηE₂ : Heap} {s₁ s₂ t₁ t₂ : Sig} {Δ₁ Δ₂ : ChanCtx} {p₁ : l₁ ∉ ηE₁}
    {p₂ : l₂ ∉ ηE₂} {D₁ : ηN₁.Disjoint (ηE₁.concat l₁ s₁ p₁)}
    {D₂ : ηN₂.Disjoint (ηE₂.concat l₂ s₂ p₂)} {q₁ : l₁ ∉ ηN₁} {q₂ : l₂ ∉ ηN₂}
    {D₁' : (ηN₁.cons l₁ t₁ q₁).Disjoint ηE₁} {D₂' : (ηN₂.cons l₂ t₂ q₂).Disjoint ηE₂} :
    GcSim Δ φ ρ v₁ (ηN₁ ✓[D₁] ηE₁.concat l₁ s₁ p₁ ⧸ Δ₁) v₂ (ηN₂ ✓[D₂] ηE₂.concat l₂ s₂ p₂ ⧸ Δ₂) →
    φ l₁ l₂ → Sig.Ren φ ρ t₁ t₂ →
    GcSim Δ φ ρ v₁ (ηN₁.cons l₁ t₁ q₁ ✓[D₁'] ηE₁ ⧸ Δ₁) v₂ (ηN₂.cons l₂ t₂ q₂ ✓[D₂'] ηE₂ ⧸ Δ₂) := by
  intro S hr rt
  obtain ⟨psN, psE, hN₁, hN₂, hE₁, hE₂, hR, hRE, -, hφ⟩ := S.split hr
  refine ⟨S.val, ⟨(⟨l₁, t₁⟩, ⟨l₂, t₂⟩) :: psN, psE, hN₁.cons_cons _, ?_, hE₁, hE₂, ?_, hRE, ?_⟩,
    S.chans, S.id⟩
  · show _ :: psN.map Prod.snd = ⟨l₂, t₂⟩ :: ηN₂.entries
    rw [hN₂]
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact rt
    · exact hR p hp
  · intro a b
    rw [hφ]
    simp only [List.cons_append, List.mem_cons, List.mem_append, or_and_right, exists_or,
      exists_eq_left, or_assoc, or_comm, or_left_comm]

end GcSim

-----------------------------------
-- One update                    --
-----------------------------------

/-- The entries of a sublist of a heap's entries, but for its oldest
signal, are entries of the rest of the heap. -/
lemma Heap.sublist_of_concat {ηE : Heap} {l : Loc} {s : Sig} {p : l ∉ ηE}
    {L : List (Σ _ : Loc, Sig)} :
    L.Sublist (ηE.concat l s p).entries → (∀ x ∈ L, x.1 ≠ l) → L.Sublist ηE.entries := by
  intro h hn
  have h' : L.Sublist (ηE.entries ++ [⟨l, s⟩]) := by simpa [AList.concat] using h
  obtain ⟨L₁, L₂, hL, h₁, h₂⟩ := List.sublist_append_iff.mp h'
  rcases List.sublist_singleton.mp h₂ with rfl | rfl
  · rw [hL, List.append_nil]; exact h₁
  · exact absurd rfl (hn ⟨l, s⟩ (hL ▸ List.mem_append_right L₁ (List.mem_singleton_self _)))

/-- An update leaves the signals of the earlier heap but the one it
processes. -/
lemma Update.earlier_eq {ηN ηE : Heap} {s : Sig} {Δ' : ChanCtx} {l : Loc} {p : l ∉ ηE}
    {D : ηN.Disjoint (ηE.concat l s p)} {e : Event} {ε' : Env} :
    (ηN ✓[D] ηE.concat l s p ⧸ Δ') [e]⇒ ε' → ε'.earlier = ηE := by
  intro R
  obtain ⟨ηN, ηE, l, s, p, D, Δ', E, hE, -⟩ := R.source
  obtain ⟨-, E, -⟩ := Env.eq_inv E
  obtain ⟨rfl, -, -⟩ := AList.concat_inj E
  exact hE

section

variable {Δ : ChanCtx} {φ : LocRel} {ρ : ChanRen} {v₁ v₂ : MVal} {ε₂ ε₁' ε₂' : Env}
  {l₁ l₂ : Loc} {e : Event}

/-- **An update of a junk signal keeps the simulation.** It moves a
signal that no pair holds, and the signals and channels that its
advance allocates are not paired either. -/
theorem Update.ren_junk {ηN₁ ηE₁ : Heap} {s₁ : Sig} {Δ₁ : ChanCtx} {p₁ : l₁ ∉ ηE₁}
    {D₁ : ηN₁.Disjoint (ηE₁.concat l₁ s₁ p₁)} :
    GcSim Δ φ ρ v₁ (ηN₁ ✓[D₁] ηE₁.concat l₁ s₁ p₁ ⧸ Δ₁) v₂ ε₂ → (∀ l₂, ¬ φ l₁ l₂) →
    (ηN₁ ✓[D₁] ηE₁.concat l₁ s₁ p₁ ⧸ Δ₁) [e]⇒ ε₁' → GcSim Δ φ ρ v₁ ε₁' v₂ ε₂ := by
  intro S hj R
  obtain ⟨psN, psE, hN₁, hN₂, hE₁, hE₂, hR, hRE, hφ⟩ := S.heaps
  obtain ⟨cs, c₁, c₂, hρ⟩ := S.chans
  refine ⟨S.val, ⟨psN, psE, hN₁.trans R.incr_now, hN₂, ?_, hE₂, hR, hRE, hφ⟩,
    ⟨cs, c₁.trans R.incr_chans, c₂, hρ⟩, S.id⟩
  rw [R.earlier_eq]
  refine Heap.sublist_of_concat (p := p₁) hE₁ fun x hx hx₁ => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  exact hj p.2.1 ((hφ _ _).mpr ⟨p, List.mem_append_right _ hp, hx₁, rfl⟩)

/-- **An update of related signals keeps the simulation**, for larger
relations, on events on related channels with values equal up to the renaming:
the signals tick together and allocate in lockstep. -/
theorem Update.ren {ηN₁ ηE₁ ηN₂ ηE₂ : Heap} {s₁ s₂ : Sig} {Δ₁ Δ₂ : ChanCtx} {p₁ : l₁ ∉ ηE₁}
    {p₂ : l₂ ∉ ηE₂} {D₁ : ηN₁.Disjoint (ηE₁.concat l₁ s₁ p₁)}
    {D₂ : ηN₂.Disjoint (ηE₂.concat l₂ s₂ p₂)} {e₁ e₂ : Event} :
    GcSim Δ φ ρ v₁ (ηN₁ ✓[D₁] ηE₁.concat l₁ s₁ p₁ ⧸ Δ₁) v₂ (ηN₂ ✓[D₂] ηE₂.concat l₂ s₂ p₂ ⧸ Δ₂) →
    φ l₁ l₂ → ρ e₁.chan e₂.chan → Term.Ren (fun _ _ => False) ρ e₁.val e₂.val →
    (ηN₁ ✓[D₁] ηE₁.concat l₁ s₁ p₁ ⧸ Δ₁) [e₁]⇒ ε₁' →
    (ηN₂ ✓[D₂] ηE₂.concat l₂ s₂ p₂ ⧸ Δ₂) [e₂]⇒ ε₂' →
    ∃ φ' ρ', φ ≤ φ' ∧ ρ ≤ ρ' ∧ GcSim Δ φ' ρ' v₁ ε₁' v₂ ε₂' := by
  intro S hr hb hv R₁ R₂
  have hev : Term.Ren φ ρ e₁.val e₂.val := hv.mono (fun _ _ h => h.elim) le_rfl
  obtain ⟨-, -, -, -, -, -, -, -, rs, -⟩ := S.split hr
  have hκ : ∀ ⦃κ₁ κ₂⦄, ρ κ₁ κ₂ → (κ₁ = e₁.chan ↔ κ₂ = e₂.chan) := fun κ₁ κ₂ h =>
    ⟨by rintro rfl; exact S.func h hb, by rintro rfl; exact S.inj h hb⟩
  obtain ⟨B, m₁, m₂⟩ := S.typed hb
  have tk : s₁.tail.ticked ηN₁ e₁.chan = s₂.tail.ticked ηN₂ e₂.chan :=
    Term.Ren.ticked S.heapRen.look (fun _ _ hr' hl => S.back hr' hl) hκ rs.2.2
  by_cases ht : s₁.tail.ticked ηN₁ e₁.chan = true
  · obtain ⟨ηN₁', l₁', Δ₁', s₁', q₁, D₁', D₁'', A₁, L₁, rfl⟩ := Update.adv_inv R₁ ht
    obtain ⟨ηN₂', l₂', Δ₂', s₂', q₂, D₂', D₂'', A₂, L₂, rfl⟩ := Update.adv_inv R₂ (tk ▸ ht)
    obtain ⟨φ₁, ρ₁, w, F, G, K, A₂', rw, hh⟩ := Adv.ren A₁ rs.2.2 S.heapRen
      (fun _ _ hr' hl => S.back hr' hl) hκ (AList.mem_of_lookup_eq_some m₁)
      (AList.mem_of_lookup_eq_some m₂) hev
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Adv.determ A₂' A₂)
    have rl : φ₁ l₁' l₂' := by cases rw with | loc h => exact h
    have S₁ := S.of_grows G K hh
    obtain ⟨s, hs, rs'⟩ := hh.look rl (Option.mem_def.mp L₁)
    rw [Option.mem_def.mp L₂, Option.some.injEq] at hs
    subst hs
    exact ⟨φ₁, ρ₁, G.le, K.le, S₁.move (G.le _ _ hr) (S₁.tickAt rs' rl)⟩
  · have ht' : ¬ s₂.tail.ticked ηN₂ e₂.chan = true := tk ▸ ht
    obtain ⟨A₁, hd₁, b₁, tl₁⟩ := s₁
    obtain ⟨A₂, hd₂, b₂, tl₂⟩ := s₂
    obtain ⟨q₁, D₁', rfl⟩ := Update.skip_inv R₁ ht
    obtain ⟨q₂, D₂', rfl⟩ := Update.skip_inv R₂ ht'
    exact ⟨φ, ρ, le_rfl, le_rfl, S.move hr ⟨rs.1, rfl, rs.2.1, rs.2.2⟩⟩

end

-----------------------------------
-- Collections                   --
-----------------------------------

/-- A renaming needs `φ` only at the locations of the right-hand term. -/
lemma Term.Ren.restrict {φ φ' : LocRel} {ρ : ChanRen} {t₁ t₂ : Term} (h : Term.Ren φ ρ t₁ t₂)
    (hφ : ∀ l₁ l₂, φ l₁ l₂ → l₂ ∈ t₂.locs → φ' l₁ l₂) : Term.Ren φ' ρ t₁ t₂ := by
  induction h with
  | loc h => exact .loc (hφ _ _ h (by simp [Term.locs]))
  | _ => constructor <;> first
      | assumption
      | (apply_assumption; intro a b h' hb; apply hφ a b h'; simp [Term.locs, hb])

/-- …or only at the locations of the left-hand term. -/
lemma Term.Ren.restrict_left {φ φ' : LocRel} {ρ : ChanRen} {t₁ t₂ : Term} (h : Term.Ren φ ρ t₁ t₂)
    (hφ : ∀ l₁ l₂, φ l₁ l₂ → l₁ ∈ t₁.locs → φ' l₁ l₂) : Term.Ren φ' ρ t₁ t₂ :=
  (h.swap.restrict (φ' := flip φ') fun a b h hb => hφ b a h hb).swap

/-- The locations of a heap whose entries are the second components of
a list of pairs. -/
lemma Heap.mem_iff_of_map_snd {η : Heap} {ps : List ((Σ _ : Loc, Sig) × (Σ _ : Loc, Sig))}
    {l : Loc} : ps.map Prod.snd = η.entries → (l ∈ η ↔ ∃ p ∈ ps, p.2.1 = l) := by
  intro h
  show l ∈ η.entries.keys ↔ _
  rw [← h]
  simp [List.keys, List.map_map]

/-- Such a list holds one pair per location of the heap. -/
lemma Heap.pair_eq_of_map_snd {η : Heap} {ps : List ((Σ _ : Loc, Sig) × (Σ _ : Loc, Sig))}
    {p q : (Σ _ : Loc, Sig) × (Σ _ : Loc, Sig)} :
    ps.map Prod.snd = η.entries → p ∈ ps → q ∈ ps → p.2.1 = q.2.1 → p = q := by
  intro h hp hq e
  have n : (ps.map fun p => p.2.1).Nodup := by
    have := η.nodupKeys
    rw [← h] at this
    unfold List.NodupKeys List.keys at this; simpa [List.map_map, Function.comp_def] using this
  exact List.inj_on_of_nodup_map n hp hq e

/-- A pair whose second location is in the heap of a sublist of the
pairs is in the sublist. -/
lemma Heap.mem_of_map_snd_sublist {η η' : Heap} {ps ps' : List ((Σ _ : Loc, Sig) × (Σ _ : Loc, Sig))}
    {p : (Σ _ : Loc, Sig) × (Σ _ : Loc, Sig)} :
    ps.map Prod.snd = η.entries → ps'.Sublist ps → ps'.map Prod.snd = η'.entries → p ∈ ps →
    p.2.1 ∈ η' → p ∈ ps' := by
  intro h hs h' hp hl
  obtain ⟨q, hq, e⟩ := (Heap.mem_iff_of_map_snd h').mp hl
  rwa [Heap.pair_eq_of_map_snd h hp (hs.subset hq) e.symm]

namespace GcSim

variable {Δ : ChanCtx} {φ : LocRel} {ρ : ChanRen} {v₁ v₂ : MVal} {ε₁ : Env}

/-- **A safe collection keeps the simulation**, for `φ` restricted to
the signals that it keeps: the pairs of the signals that it removes are
dropped, and the value and the kept signals refer only to kept ones. -/
lemma gc {σ σ' : Store} {Δ₂ : ChanCtx} : GcSim Δ φ ρ v₁ ε₁ v₂ (σ ⧸ Δ₂) → SafeGc v₂ σ σ' →
    GcSim Δ (fun l₁ l₂ => φ l₁ l₂ ∧ l₂ ∈ σ') ρ v₁ ε₁ v₂ (σ' ⧸ Δ₂) := by
  intro S G
  have hrng : ∀ ⦃a b⦄, φ a b → b ∈ σ := fun _ _ h => S.heapRen.rng h
  obtain ⟨psN, psE, hN₁, hN₂, hE₁, hE₂, hR, hRE, hφ⟩ := S.heaps
  obtain ⟨psN', sN, eN⟩ := List.sublist_map_iff.mp
    (show List.Sublist σ'.now.entries (psN.map Prod.snd) from hN₂ ▸ G.now)
  obtain ⟨psE', sE, eE⟩ := List.sublist_map_iff.mp
    (show List.Sublist σ'.earlier.entries (psE.map Prod.snd) from hE₂ ▸ G.earlier)
  have keep : ∀ p ∈ psN' ++ psE', ∀ a b, φ a b → b ∈ p.2.2.locs → φ a b ∧ b ∈ σ' := by
    intro p hp a b h hb
    refine ⟨h, G.sig p.2.1 p.2.2 ?_ b hb (hrng h)⟩
    rcases List.mem_append.mp hp with hp | hp
    · exact .inl (Heap.lookup_of_map_snd eN.symm hp)
    · exact .inr (Heap.lookup_of_map_snd eE.symm hp)
  refine ⟨S.val.restrict fun a b h hb => ⟨h, G.root b hb (hrng h)⟩,
    ⟨psN', psE', (sN.map _).trans hN₁, eN.symm, (sE.map _).trans hE₁, eE.symm,
      fun p hp => ?_, fun p hp => ?_, fun a b => ?_⟩, S.chans, S.id⟩
  · have rs := hR p (sN.subset hp)
    have k := keep p (List.mem_append_left _ hp)
    exact ⟨rs.1, rs.2.1, rs.2.2.1.restrict fun a b h hb => k a b h (by simp [Sig.locs, hb]),
      rs.2.2.2.restrict fun a b h hb => k a b h (by simp [Sig.locs, hb])⟩
  · have rs := hRE p (sE.subset hp)
    have k := keep p (List.mem_append_right _ hp)
    exact ⟨rs.1, rs.2.1.restrict fun a b h hb => k a b h (by simp [Sig.locs, hb]),
      rs.2.2.restrict fun a b h hb => k a b h (by simp [Sig.locs, hb])⟩
  constructor
  · rintro ⟨h, hb⟩
    obtain ⟨p, hp, rfl, rfl⟩ := (hφ a b).mp h
    refine ⟨p, ?_, rfl, rfl⟩
    rcases List.mem_append.mp hp with hp | hp
    · have hn : p.2.1 ∈ σ.now := (Heap.mem_iff_of_map_snd hN₂).mpr ⟨p, hp, rfl⟩
      refine List.mem_append_left _ (Heap.mem_of_map_snd_sublist hN₂ sN eN.symm hp ?_)
      rcases hb with hb | hb
      · exact hb
      · exact absurd (G.earlier.mem hb) (σ.disjoint _ hn)
    · have hn : p.2.1 ∈ σ.earlier := (Heap.mem_iff_of_map_snd hE₂).mpr ⟨p, hp, rfl⟩
      refine List.mem_append_right _ (Heap.mem_of_map_snd_sublist hE₂ sE eE.symm hp ?_)
      rcases hb with hb | hb
      · exact absurd hn (σ.disjoint _ (G.now.mem hb))
      · exact hb
  · rintro ⟨p, hp, rfl, rfl⟩
    refine ⟨(hφ _ _).mpr ⟨p, (sN.append sE).subset hp, rfl, rfl⟩, ?_⟩
    rcases List.mem_append.mp hp with hp | hp
    · exact .inl ((Heap.mem_iff_of_map_snd eN.symm).mpr ⟨p, hp, rfl⟩)
    · exact .inr ((Heap.mem_iff_of_map_snd eE.symm).mpr ⟨p, hp, rfl⟩)

/-- When the collected earlier heap is empty, every signal of the plain
earlier heap is junk. -/
lemma junk {ε₂ : Env} : GcSim Δ φ ρ v₁ ε₁ v₂ ε₂ → ε₂.earlier = ∅ →
    ∀ l ∈ ε₁.earlier, ∀ l₂, ¬ φ l l₂ := by
  intro S h l hl l₂ hr
  rcases S.heapRen.rng hr with h₂ | h₂
  · exact ε₁.store.disjoint _ (S.back hr h₂) hl
  · have h₂' : l₂ ∈ ε₂.earlier := h₂
    rw [h] at h₂'; exact AList.notMem_empty _ h₂'

/-- **The simulation at the start of a reactive step**, from the one at
the end of the last: every signal moves from the now heap to the
earlier heap. -/
lemma start {η₁ η₂ : Heap} {Δ₁ Δ₂ : ChanCtx} {D₁ : η₁.Disjoint ∅} {D₂ : η₂.Disjoint ∅}
    {D₁' : (∅ : Heap).Disjoint η₁} {D₂' : (∅ : Heap).Disjoint η₂} :
    GcSim Δ φ ρ v₁ (η₁ ✓[D₁] ∅ ⧸ Δ₁) v₂ (η₂ ✓[D₂] ∅ ⧸ Δ₂) →
    GcSim Δ φ ρ v₁ (∅ ✓[D₁'] η₁ ⧸ Δ₁) v₂ (∅ ✓[D₂'] η₂ ⧸ Δ₂) := by
  intro S
  obtain ⟨psN, psE, hN₁, hN₂, hE₁, hE₂, hR, -, hφ⟩ := S.heaps
  obtain rfl : psE = [] := List.map_eq_nil_iff.mp hE₂
  refine ⟨S.val, ⟨[], psN, by simp, by simp; rfl, hN₁, hN₂, by simp, fun p hp => (hR p hp).anyFlag,
    by simpa using hφ⟩, S.chans, S.id⟩

end GcSim

-----------------------------------
-- The update sequence           --
-----------------------------------

/-- The signals below a signal of a heap, after a signal is put
beneath the oldest. -/
lemma afterLoc_append_of_mem {l : Loc} (ys : List (Σ _ : Loc, Sig)) :
    ∀ {xs : List (Σ _ : Loc, Sig)}, l ∈ xs.keys → afterLoc l (xs ++ ys) = afterLoc l xs ++ ys
  | [], h => absurd h (by simp)
  | x :: xs, h => by
      rw [List.cons_append, afterLoc, afterLoc]
      split
      · rfl
      · rename_i hne
        simp only [List.keys_cons, List.mem_cons] at h
        exact afterLoc_append_of_mem ys (h.resolve_left fun e => hne e.symm)

lemma Heap.mem_below_concat {η : Heap} {l l' k : Loc} {s : Sig} {p : l ∉ η} :
    l' ∈ η → (k ∈ Heap.below (η.concat l s p) l' ↔ k ∈ η.below l' ∨ k = l) := by
  intro h
  show k ∈ (afterLoc l' (η.entries.concat ⟨l, s⟩)).keys ↔ k ∈ (afterLoc l' η.entries).keys ∨ k = l
  rw [List.concat_eq_append, afterLoc_append_of_mem _ h]
  simp [List.keys]

section

variable {Δ : ChanCtx} {φ : LocRel} {ρ : ChanRen} {v₁ v₂ : MVal} {ε₁ ε₂ ε₁' ε₂' : Env}
  {l₁ : Loc} {e e₁ e₂ : Event}

/-- **Updates of junk keep the simulation**: if every signal of the
plain earlier heap is junk, the plain machine may update them all while
the collected one stands still. -/
theorem Updates.ren_junk : ε₁ [e]⇒* ε₁' → GcSim Δ φ ρ v₁ ε₁ v₂ ε₂ →
    (∀ l ∈ ε₁.earlier, ∀ l₂, ¬ φ l l₂) → GcSim Δ φ ρ v₁ ε₁' v₂ ε₂ := by
  intro U
  induction U with
  | nil => exact fun S _ => S
  | cons R _ ih =>
      intro S hj
      obtain ⟨ηN, ηE, l, s, p, D, Δ', rfl, hE, -⟩ := R.source
      refine ih (Update.ren_junk S (hj l ((AList.mem_concat (p := p)).mpr (.inr rfl))) R)
        fun l' hl' => ?_
      rw [hE] at hl'
      exact hj l' ((AList.mem_concat (p := p)).mpr (.inl hl'))

/-- **The plain machine updates the junk below `l₁` first**: an emptying
plain update sequence, whose earlier signals older than `l₁` are junk, passes
through a machine whose oldest earlier signal is `l₁`, still in simulation. -/
theorem Updates.peel_junk {s₁ : Sig} : ε₁ [e]⇒* ε₁' → ε₁'.earlier = ∅ →
    GcSim Δ φ ρ v₁ ε₁ v₂ ε₂ → ε₁.earlier.lookup l₁ = some s₁ →
    (∀ l ∈ ε₁.earlier.below l₁, ∀ l₂, ¬ φ l l₂) →
    ∃ ηN ηE : Heap, ∃ p D Δ₁, (ηN ✓[D] ηE.concat l₁ s₁ p ⧸ Δ₁) [e]⇒* ε₁' ∧
      GcSim Δ φ ρ v₁ (ηN ✓[D] ηE.concat l₁ s₁ p ⧸ Δ₁) v₂ ε₂ := by
  intro U
  induction U with
  | nil =>
      intro h _ hl _
      rw [h] at hl; simp at hl
  | cons R U ih =>
      intro h S hl hj
      obtain ⟨ηN, ηE, l, s, p, D, Δ', rfl, hE, -⟩ := R.source
      by_cases hl₁ : l = l₁
      · subst hl₁
        have : s = s₁ := by
          rw [show (ηN ✓[D] ηE.concat l s p ⧸ Δ').earlier = ηE.concat l s p from rfl,
            Heap.lookup_concat_self] at hl
          exact Option.some.inj hl
        subst this
        exact ⟨ηN, ηE, p, D, Δ', .cons R U, S⟩
      · have hl' : ηE.lookup l₁ = some s₁ := by
          rwa [show (ηN ✓[D] ηE.concat l s p ⧸ Δ').earlier = ηE.concat l s p from rfl,
            Heap.lookup_concat_ne p (Ne.symm hl₁)] at hl
        have hm : l₁ ∈ ηE := AList.mem_of_lookup_eq_some hl'
        refine ih h (Update.ren_junk S (hj l ((Heap.mem_below_concat (p := p) hm).mpr (.inr rfl))) R)
          (hE ▸ hl') fun l' hl'' => hj l' ((Heap.mem_below_concat (p := p) hm).mpr (.inl ?_))
        rwa [hE] at hl''

/-- **A collected update sequence simulates the plain one**, on events on
related channels with values equal up to the renaming; both empty their
earlier heaps. -/
theorem UpdatesGc.sim : ε₂ [e₂]⇒*[v₂] ε₂' → ε₂'.earlier = ∅ →
    ∀ {φ ρ ε₁}, GcSim Δ φ ρ v₁ ε₁ v₂ ε₂ → ρ e₁.chan e₂.chan →
    Term.Ren (fun _ _ => False) ρ e₁.val e₂.val → ε₁ [e₁]⇒* ε₁' → ε₁'.earlier = ∅ →
    ∃ φ' ρ', ρ ≤ ρ' ∧ GcSim Δ φ' ρ' v₁ ε₁' v₂ ε₂' := by
  intro U₂
  induction U₂ with
  | nil =>
      intro h₂ φ ρ ε₁ S _ _ U₁ _
      exact ⟨φ, ρ, le_rfl, Updates.ren_junk U₁ S (S.junk h₂)⟩
  | upd R₂ _ ih =>
      intro h₂ φ ρ ε₁ S hb hv U₁ h₁
      obtain ⟨ηN₂, ηE₂, l₂, s₂, p₂, D₂, Δ₂, rfl, -, -⟩ := R₂.source
      obtain ⟨l₁, s₁, hr, hl, -, hj⟩ := S.oldest (p₂ := p₂) rfl
      obtain ⟨ηN₁, ηE₁, p₁, D₁, Δ₁, U₁, S⟩ := Updates.peel_junk U₁ h₁ S hl hj
      cases U₁ with
      | nil => simp [AList.concat, AList.ext_iff] at h₁
      | cons R₁ U₁ =>
          obtain ⟨φ₁, ρ₁, -, hρ₁, S₁⟩ := Update.ren S hr hb hv R₁ R₂
          obtain ⟨φ', ρ', hρ', S'⟩ := ih h₂ S₁ (hρ₁ _ _ hb) (hv.mono le_rfl hρ₁) U₁ h₁
          exact ⟨φ', ρ', hρ₁.trans hρ', S'⟩
  | gc G _ ih =>
      intro h₂ φ ρ ε₁ S hb hv U₁ h₁
      exact ih h₂ (S.gc G) hb hv U₁ h₁

/-- **A collected reactive step simulates the plain one**, on events on
related channels with values equal up to the renaming, between machines that
start a time step (all signals in the earlier heaps). Neither value changes. -/
theorem ReactStepGc.sim {η₁ η₂ η₁' η₂' : Heap} {Δ₁ Δ₂ Δ₁' Δ₂' : ChanCtx} {v₁' v₂' : MVal}
    {D₁ : (∅ : Heap).Disjoint η₁} {D₂ : (∅ : Heap).Disjoint η₂}
    {D₁' : (∅ : Heap).Disjoint η₁'} {D₂' : (∅ : Heap).Disjoint η₂'} :
    GcSim Δ φ ρ v₁ (∅ ✓[D₁] η₁ ⧸ Δ₁) v₂ (∅ ✓[D₂] η₂ ⧸ Δ₂) → ρ e₁.chan e₂.chan →
    Term.Ren (fun _ _ => False) ρ e₁.val e₂.val →
    (v₁, η₁, Δ₁) [e₁]⟹ (v₁', η₁', Δ₁') → (v₂, η₂, Δ₂) [e₂]⟹ᵍᶜ (v₂', η₂', Δ₂') →
    v₁' = v₁ ∧ v₂' = v₂ ∧
      ∃ φ' ρ', ρ ≤ ρ' ∧ GcSim Δ φ' ρ' v₁ (∅ ✓[D₁'] η₁' ⧸ Δ₁') v₂ (∅ ✓[D₂'] η₂' ⧸ Δ₂') := by
  intro S hb hv R₁ R₂
  cases R₁ with | react U₁ =>
  cases R₂ with | react U₂ =>
  obtain ⟨φ', ρ', hρ, S'⟩ := UpdatesGc.sim U₂ rfl S hb hv U₁ rfl
  exact ⟨rfl, rfl, φ', ρ', hρ, S'.start⟩

end

-----------------------------------
-- The plain machine alone       --
-----------------------------------

/-- **A term that mentions only related channels does not tick on an
unpaired one**, in a heap whose signals related by `φ` did not tick. -/
lemma Term.Ren.not_ticked {φ : LocRel} {ρ : ChanRen} {η : Heap} {κ : Chan}
    (hl : ∀ ⦃l₁ l₂ : Loc⦄ ⦃s : Sig⦄, φ l₁ l₂ → η.lookup l₁ = some s → s.ticked = false)
    (hκ : ∀ ⦃κ₁ κ₂ : Chan⦄, ρ κ₁ κ₂ → κ₁ ≠ κ) {p₁ p₂ : Term} :
    Term.Ren φ ρ p₁ p₂ → p₁.ticked η κ = false := by
  intro h
  induction h with
  | wait h =>
      cases h with
      | chan h => simp only [Term.ticked]; exact decide_eq_false fun e => hκ h e.symm
      | _ => rfl
  | watch h =>
      cases h with
      | @loc a b h =>
          cases hs : η.lookup a with
          | none => simp [Term.ticked, hs]
          | some s => simp [Term.ticked, hs, hl h hs]
      | _ => rfl
  | tail h =>
      cases h with
      | @loc a b h =>
          cases hs : η.lookup a with
          | none => simp [Term.ticked, hs]
          | some s => simp [Term.ticked, hs, hl h hs]
      | _ => rfl
  | select _ _ ih₁ ih₂ => simp [Term.ticked, ih₁, ih₂]
  | appE _ _ _ ih => simp [Term.ticked, ih]
  | _ => rfl

/-- A list of pairs whose first components are a sublist of a heap's
entries, one of them at the heap's oldest signal: that pair is the
last. -/
lemma Heap.split_last_fst {ηE : Heap} {l : Loc} {s : Sig} {p : l ∉ ηE}
    {ps : List ((Σ _ : Loc, Sig) × (Σ _ : Loc, Sig))} :
    (ps.map Prod.fst).Sublist (ηE.concat l s p).entries → (∃ q ∈ ps, q.1.1 = l) →
    ∃ ps' y, ps = ps' ++ [(⟨l, s⟩, y)] ∧ (ps'.map Prod.fst).Sublist ηE.entries := by
  rintro h ⟨q, hq, hql⟩
  have h' : (ps.map Prod.fst).Sublist (ηE.entries ++ [⟨l, s⟩]) := by simpa [AList.concat] using h
  obtain ⟨L₁, L₂, hL, h₁, h₂⟩ := List.sublist_append_iff.mp h'
  rcases List.sublist_singleton.mp h₂ with rfl | rfl
  · rw [List.append_nil] at hL
    have hm : q.1 ∈ L₁ := by rw [← hL]; exact List.mem_map_of_mem hq
    exact absurd (hql ▸ Heap.mem_of_sublist h₁ hm) p
  · obtain ⟨ps', ps'', rfl, h₁', h₂'⟩ := List.map_eq_append_iff.mp hL
    obtain ⟨⟨x, y⟩, rfl, hx⟩ := List.map_eq_singleton_iff.mp h₂'
    simp only at hx
    subst hx
    exact ⟨ps', y, rfl, h₁' ▸ h₁⟩

/-- **The plain machine in the middle of a step the collected one does not
take.** The collected machine (channels `Δ₂`, all signals `η₂` in its earlier
heap) pairs, in order, with plain signals already updated (`psN`, now heap)
after those not yet updated (`psE`, earlier heap): contents related but for
flags, and the updated ones did not tick. -/
structure GcSimL (Δ : ChanCtx) (φ : LocRel) (ρ : ChanRen) (v₁ : MVal) (ε₁ : Env) (v₂ : MVal)
    (η₂ : Heap) (Δ₂ : ChanCtx) : Prop where
  val : Term.Ren φ ρ v₁.val v₂.val
  heaps : ∃ psN psE : List ((Σ _ : Loc, Sig) × (Σ _ : Loc, Sig)),
    (psN.map Prod.fst).Sublist ε₁.now.entries ∧ (psE.map Prod.fst).Sublist ε₁.earlier.entries ∧
    (psE ++ psN).map Prod.snd = η₂.entries ∧
    (∀ p ∈ psN ++ psE, Sig.RenAnyFlag φ ρ p.1.2 p.2.2) ∧ (∀ p ∈ psN, p.1.2.ticked = false) ∧
    ∀ l₁ l₂, φ l₁ l₂ ↔ ∃ p ∈ psN ++ psE, p.1.1 = l₁ ∧ p.2.1 = l₂
  chans : ∃ cs : List (Chan × Chan × Typ),
    (cs.map fun c => (⟨c.1, c.2.2⟩ : Σ _ : Chan, Typ)).Sublist ε₁.chans.entries ∧
    cs.map (fun c => (⟨c.2.1, c.2.2⟩ : Σ _ : Chan, Typ)) = Δ₂.entries ∧
    ∀ κ₁ κ₂, ρ κ₁ κ₂ ↔ ∃ A, (κ₁, κ₂, A) ∈ cs
  id : (ChanRen.id Δ).Le ρ

section

variable {Δ : ChanCtx} {φ : LocRel} {ρ : ChanRen} {v₁ v₂ : MVal} {ε₁ ε₁' : Env} {η₂ : Heap}
  {Δ₂ : ChanCtx} {l₁ l₂ : Loc} {e : Event}

/-- The plain machine starts a step alone. -/
lemma GcSim.alone {D₂ : (∅ : Heap).Disjoint η₂} :
    GcSim Δ φ ρ v₁ ε₁ v₂ (∅ ✓[D₂] η₂ ⧸ Δ₂) → GcSimL Δ φ ρ v₁ ε₁ v₂ η₂ Δ₂ := by
  intro S
  obtain ⟨psN, psE, -, hN₂, hE₁, hE₂, -, hR, hφ⟩ := S.heaps
  obtain rfl : psN = [] := List.map_eq_nil_iff.mp hN₂
  exact ⟨S.val, ⟨[], psE, by simp, hE₁, by simpa using hE₂, by simpa using hR, by simp, hφ⟩,
    S.chans, S.id⟩

/-- The plain machine ends its step alone: the two machines start the
next. -/
lemma GcSimL.done {ηN₁ : Heap} {Δ₁ : ChanCtx} {D₁ : ηN₁.Disjoint ∅}
    {D₁' : (∅ : Heap).Disjoint ηN₁} {D₂ : (∅ : Heap).Disjoint η₂} :
    GcSimL Δ φ ρ v₁ (ηN₁ ✓[D₁] ∅ ⧸ Δ₁) v₂ η₂ Δ₂ →
    GcSim Δ φ ρ v₁ (∅ ✓[D₁'] ηN₁ ⧸ Δ₁) v₂ (∅ ✓[D₂] η₂ ⧸ Δ₂) := by
  intro S
  obtain ⟨psN, psE, hN₁, hE₁, h₂, hR, -, hφ⟩ := S.heaps
  obtain rfl : psE = [] := List.map_eq_nil_iff.mp (List.sublist_nil.mp hE₁)
  exact ⟨S.val, ⟨[], psN, by simp, by simp; rfl, hN₁, by simpa using h₂, by simp,
    by simpa using hR, by simpa using hφ⟩, S.chans, S.id⟩

/-- **An update of a junk signal keeps the simulation of the plain
machine alone**, as it keeps `GcSim` (`Update.ren_junk`). -/
theorem Update.alone_junk {ηN₁ ηE₁ : Heap} {s₁ : Sig} {Δ₁ : ChanCtx} {p₁ : l₁ ∉ ηE₁}
    {D₁ : ηN₁.Disjoint (ηE₁.concat l₁ s₁ p₁)} :
    GcSimL Δ φ ρ v₁ (ηN₁ ✓[D₁] ηE₁.concat l₁ s₁ p₁ ⧸ Δ₁) v₂ η₂ Δ₂ → (∀ l₂, ¬ φ l₁ l₂) →
    (ηN₁ ✓[D₁] ηE₁.concat l₁ s₁ p₁ ⧸ Δ₁) [e]⇒ ε₁' → GcSimL Δ φ ρ v₁ ε₁' v₂ η₂ Δ₂ := by
  intro S hj R
  obtain ⟨psN, psE, hN₁, hE₁, h₂, hR, hf, hφ⟩ := S.heaps
  obtain ⟨cs, c₁, c₂, hρ⟩ := S.chans
  refine ⟨S.val, ⟨psN, psE, hN₁.trans R.incr_now, ?_, h₂, hR, hf, hφ⟩,
    ⟨cs, c₁.trans R.incr_chans, c₂, hρ⟩, S.id⟩
  rw [R.earlier_eq]
  refine Heap.sublist_of_concat (p := p₁) hE₁ fun x hx hx₁ => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  exact hj p.2.1 ((hφ _ _).mpr ⟨p, List.mem_append_right _ hp, hx₁, rfl⟩)

/-- **An update of a paired signal keeps `GcSimL`**, on an event on an
unpaired channel: the signal does not tick, so the update turns its flag off
and moves it to the now heap. -/
theorem Update.alone {ηN₁ ηE₁ : Heap} {s₁ : Sig} {Δ₁ : ChanCtx} {p₁ : l₁ ∉ ηE₁}
    {D₁ : ηN₁.Disjoint (ηE₁.concat l₁ s₁ p₁)} :
    GcSimL Δ φ ρ v₁ (ηN₁ ✓[D₁] ηE₁.concat l₁ s₁ p₁ ⧸ Δ₁) v₂ η₂ Δ₂ → φ l₁ l₂ →
    (∀ κ₂, ¬ ρ e.chan κ₂) → (ηN₁ ✓[D₁] ηE₁.concat l₁ s₁ p₁ ⧸ Δ₁) [e]⇒ ε₁' →
    GcSimL Δ φ ρ v₁ ε₁' v₂ η₂ Δ₂ := by
  obtain ⟨A₁, hd₁, b₁, tl₁⟩ := s₁
  intro S hr he R
  obtain ⟨psN, psE, hN₁, hE₁, h₂, hR, hf, hφ⟩ := S.heaps
  have hm : ∃ q ∈ psE, q.1.1 = l₁ := by
    obtain ⟨q, hq, hq₁, -⟩ := (hφ _ _).mp hr
    refine ⟨q, ?_, hq₁⟩
    rcases List.mem_append.mp hq with hq | hq
    · exact absurd (AList.mem_concat.mpr (.inr rfl))
        (D₁ _ (hq₁ ▸ Heap.mem_of_sublist hN₁ (List.mem_map_of_mem hq)))
    · exact hq
  obtain ⟨psE', y, rfl, hE₁'⟩ := Heap.split_last_fst (p := p₁) hE₁ hm
  have rs := hR (⟨l₁, ⟨A₁, hd₁, b₁, tl₁⟩⟩, y) (by simp)
  have ht : tl₁.ticked ηN₁ e.chan = false := by
    refine rs.2.2.not_ticked (fun a b s hab hs => ?_) (fun κ₁ κ₂ hb hκ => he κ₂ (by rw [← hκ]; exact hb))
    obtain ⟨q, hq, rfl, rfl⟩ := (hφ _ _).mp hab
    rcases List.mem_append.mp hq with hq | hq
    · have e := hs.symm.trans (Heap.lookup_of_sublist hN₁ (List.mem_map_of_mem hq))
      rw [Option.some.injEq] at e
      exact e ▸ hf q hq
    · exact absurd (Heap.mem_of_sublist hE₁ (List.mem_map_of_mem hq))
        (D₁ _ (AList.mem_of_lookup_eq_some hs))
  obtain ⟨q₁, D₁', rfl⟩ := Update.skip_inv R (by rw [ht]; exact Bool.false_ne_true)
  obtain ⟨cs, c₁, c₂, hρ⟩ := S.chans
  refine ⟨S.val, ⟨(⟨l₁, ⟨A₁, hd₁, false, tl₁⟩⟩, y) :: psN, psE', hN₁.cons_cons _, hE₁',
    by simpa using h₂, fun p hp => ?_, fun p hp => ?_, fun a b => ?_⟩, ⟨cs, c₁, c₂, hρ⟩, S.id⟩
  · simp only [List.cons_append, List.mem_cons, List.mem_append] at hp
    rcases hp with rfl | hp | hp
    · exact ⟨rs.1, rs.2.1, rs.2.2⟩
    · exact hR p (by simp [hp])
    · exact hR p (by simp [hp])
  · rcases List.mem_cons.mp hp with rfl | hp
    · rfl
    · exact hf p hp
  · rw [hφ]
    constructor
    · rintro ⟨q, hq, rfl, rfl⟩
      simp only [List.mem_append, List.mem_singleton] at hq
      rcases hq with hq | hq | rfl
      · exact ⟨q, by simp [hq], rfl, rfl⟩
      · exact ⟨q, by simp [hq], rfl, rfl⟩
      · exact ⟨(⟨l₁, ⟨A₁, hd₁, false, tl₁⟩⟩, y), by simp, rfl, rfl⟩
    · rintro ⟨q, hq, rfl, rfl⟩
      simp only [List.cons_append, List.mem_cons, List.mem_append] at hq
      rcases hq with rfl | hq | hq
      · exact ⟨(⟨l₁, ⟨A₁, hd₁, b₁, tl₁⟩⟩, y), by simp, rfl, rfl⟩
      · exact ⟨q, by simp [hq], rfl, rfl⟩
      · exact ⟨q, by simp [hq], rfl, rfl⟩

/-- **The plain machine's update sequence alone keeps the simulation**,
on an event on an unpaired channel: it updates the junk, and the paired
signals without ticking them. -/
theorem Updates.alone : ε₁ [e]⇒* ε₁' → GcSimL Δ φ ρ v₁ ε₁ v₂ η₂ Δ₂ → (∀ κ₂, ¬ ρ e.chan κ₂) →
    GcSimL Δ φ ρ v₁ ε₁' v₂ η₂ Δ₂ := by
  intro U
  induction U with
  | nil => exact fun S _ => S
  | cons R _ ih =>
      intro S he
      obtain ⟨ηN, ηE, l, s, p, D, Δ', rfl, -, -⟩ := R.source
      by_cases hj : ∃ l₂, φ l l₂
      · obtain ⟨l₂, hr⟩ := hj
        exact ih (Update.alone S hr he R) he
      · exact ih (Update.alone_junk S (fun l₂ h => hj ⟨l₂, h⟩) R) he

/-- **A plain reactive step alone keeps the simulation**, on an event on an
unpaired channel, between machines that start a time step: the collected
machine stands still and the plain value does not change. -/
theorem ReactStep.alone {η₁ η₁' : Heap} {Δ₁ Δ₁' : ChanCtx} {v₁' : MVal}
    {D₁ : (∅ : Heap).Disjoint η₁} {D₂ : (∅ : Heap).Disjoint η₂}
    {D₁' : (∅ : Heap).Disjoint η₁'} :
    GcSim Δ φ ρ v₁ (∅ ✓[D₁] η₁ ⧸ Δ₁) v₂ (∅ ✓[D₂] η₂ ⧸ Δ₂) → (∀ κ₂, ¬ ρ e.chan κ₂) →
    (v₁, η₁, Δ₁) [e]⟹ (v₁', η₁', Δ₁') →
    v₁' = v₁ ∧ GcSim Δ φ ρ v₁ (∅ ✓[D₁'] η₁' ⧸ Δ₁') v₂ (∅ ✓[D₂] η₂ ⧸ Δ₂) := by
  intro S he R
  cases R with | react U =>
  exact ⟨rfl, (Updates.alone U S.alone he).done⟩

end

-----------------------------------
-- What the two machines show    --
-----------------------------------

/-- A location of a term is related to one of the term it is renamed
to. -/
lemma Term.Ren.rel_of_mem {φ : LocRel} {ρ : ChanRen} {t₁ t₂ : Term} (h : Term.Ren φ ρ t₁ t₂) :
    ∀ l ∈ t₁.locs, ∃ l₂, φ l l₂ := by
  induction h with
  | loc h => intro l hl; simp only [Term.locs, Finset.mem_singleton] at hl; exact ⟨_, hl ▸ h⟩
  | _ => intro l hl; simp only [Term.locs, Finset.mem_union, Finset.notMem_empty] at hl <;> aesop

/-- Substituting a signal of each heap for two locations that the
renaming relates to each other alone keeps the renaming, if the
contents substituted are related. -/
lemma Term.Ren.locSigSub {φ : LocRel} {ρ : ChanRen} {t₁ t₂ hd₁ hd₂ tl₁ tl₂ : Term} {l₁ l₂ : Loc}
    {A : Typ} (h : Term.Ren φ ρ t₁ t₂) (hl : ∀ a b, φ a b → (a = l₁ ↔ b = l₂))
    (hhd : Term.Ren φ ρ hd₁ hd₂) (htl : Term.Ren φ ρ tl₁ tl₂) :
    Term.Ren φ ρ (t₁.locSigSub l₁ A hd₁ tl₁) (t₂.locSigSub l₂ A hd₂ tl₂) := by
  induction h with
  | @loc a b h =>
      simp only [Term.locSigSub_loc]
      by_cases ha : a = l₁
      · rw [ite_eq_left ha, ite_eq_left ((hl a b h).mp ha)]; exact .sig hhd htl
      · rw [ite_eq_right ha, ite_eq_right fun hb => ha ((hl a b h).mpr hb)]; exact .loc h
  | tail h ih =>
      cases h with
      | @loc a b h =>
          simp only [Term.locSigSub_tail_loc]
          by_cases ha : a = l₁
          · rw [ite_eq_left ha, ite_eq_left ((hl a b h).mp ha)]; exact htl
          · rw [ite_eq_right ha, ite_eq_right fun hb => ha ((hl a b h).mpr hb)]; exact .tail (.loc h)
      | _ => exact .tail ih
  | _ => simp only [Term.locSigSub]; constructor <;> assumption

/-- **Substituting two heaps whose signals are paired in order keeps a
renaming**, with `ps` as in `GcSim`. The first heap's unpaired entries
substitute nothing: the terms mention only related locations. -/
lemma locListSub.ren {φ : LocRel} {ρ : ChanRen} :
    ∀ {es : List (Σ _ : Loc, Sig)} {ps : List ((Σ _ : Loc, Sig) × (Σ _ : Loc, Sig))} {t₁ t₂ : Term},
    es.NodupKeys → (ps.map Prod.snd).NodupKeys → (ps.map Prod.fst).Sublist es →
    (∀ p ∈ ps, Sig.RenAnyFlag φ ρ p.1.2 p.2.2) →
    (∀ a b, φ a b → (∃ p ∈ ps, p.1.1 = a ∧ p.2.1 = b) ∨
      (a ∉ es.keys ∧ b ∉ (ps.map Prod.snd).keys)) →
    Term.Ren φ ρ t₁ t₂ → Term.Ren φ ρ (locListSub t₁ es) (locListSub t₂ (ps.map Prod.snd))
  | [], ps, _, _, _, _, h, _, _, r => by
      obtain rfl : ps = [] := List.map_eq_nil_iff.mp (List.sublist_nil.mp h)
      exact r
  | e :: es, ps, t₁, t₂, n₁, n₂, h, hR, hφ, r => by
      have he : e.1 ∉ es.keys := (List.nodupKeys_cons.mp n₁).1
      have n₁' : es.NodupKeys := (List.nodupKeys_cons.mp n₁).2
      rcases List.sublist_cons_iff.mp h with h | ⟨r', hr', hs⟩
      · -- `e` is junk, so the term does not mention it
        have hfresh : e.1 ∉ t₁.locs := by
          intro hm
          obtain ⟨l₂, hl⟩ := r.rel_of_mem _ hm
          rcases hφ _ _ hl with ⟨p, hp, hp₁, -⟩ | ⟨hn, -⟩
          · exact he (hp₁ ▸ List.mem_keys_of_mem (h.subset (List.mem_map_of_mem hp)))
          · exact hn (by simp [List.keys_cons])
        show Term.Ren φ ρ (locListSub (t₁.locSigSub e.1 e.2.type e.2.head e.2.tail) es) _
        rw [Term.locSigSub_fresh hfresh]
        refine locListSub.ren n₁' n₂ h hR (fun a b hab => ?_) r
        rcases hφ a b hab with hp | ⟨ha, hb⟩
        · exact .inl hp
        · exact .inr ⟨fun h' => ha (by simp [List.keys_cons, h']), hb⟩
      · -- `e` is paired with the second heap's newest signal
        obtain ⟨p, ps', rfl, hp, rfl⟩ := List.map_eq_cons_iff.mp hr'
        subst hp
        have rs := hR p (by simp)
        have hp₂ : p.2.1 ∉ (ps'.map Prod.snd).keys := (List.nodupKeys_cons.mp n₂).1
        have n₂' : (ps'.map Prod.snd).NodupKeys := (List.nodupKeys_cons.mp n₂).2
        show Term.Ren φ ρ (locListSub (t₁.locSigSub p.1.1 p.1.2.type p.1.2.head p.1.2.tail) es)
          (locListSub (t₂.locSigSub p.2.1 p.2.2.type p.2.2.head p.2.2.tail) (ps'.map Prod.snd))
        rw [← rs.1]
        refine locListSub.ren n₁' n₂' hs (fun q hq => hR q (by simp [hq])) ?_
          (r.locSigSub ?_ rs.2.1 rs.2.2)
        · intro a b hab
          rcases hφ a b hab with ⟨q, hq, rfl, rfl⟩ | ⟨ha, hb⟩
          · rcases List.mem_cons.mp hq with rfl | hq
            · exact .inr ⟨he, hp₂⟩
            · exact .inl ⟨q, hq, rfl, rfl⟩
          · exact .inr ⟨fun h' => ha (by simp [List.keys_cons, h']),
              fun h' => hb (by simp [List.keys_cons, h'])⟩
        · intro a b hab
          rcases hφ a b hab with ⟨q, hq, rfl, rfl⟩ | ⟨ha, hb⟩
          · rcases List.mem_cons.mp hq with rfl | hq
            · exact iff_of_true rfl rfl
            · exact iff_of_false
                (fun e => he (e ▸ List.mem_keys_of_mem (hs.subset (List.mem_map_of_mem hq))))
                (fun e => hp₂ (e ▸ List.mem_keys_of_mem (List.mem_map_of_mem hq)))
          · exact iff_of_false (fun e => ha (by simp [List.keys_cons, e]))
              (fun e => hb (by simp [List.keys_cons, e]))

namespace GcSim

variable {Δ : ChanCtx} {φ : LocRel} {ρ : ChanRen} {v₁ v₂ : MVal}

/-- **What the two machines show is equal up to the renaming**, between
two time steps, as the next starts: their values with their heaps
substituted in. -/
lemma heapSub {η₁ η₂ : Heap} {Δ₁ Δ₂ : ChanCtx} {D₁ : (∅ : Heap).Disjoint η₁}
    {D₂ : (∅ : Heap).Disjoint η₂} :
    GcSim Δ φ ρ v₁ (∅ ✓[D₁] η₁ ⧸ Δ₁) v₂ (∅ ✓[D₂] η₂ ⧸ Δ₂) →
    Term.Ren φ ρ (v₁.val.heapSub η₁) (v₂.val.heapSub η₂) := by
  intro S
  obtain ⟨psN, psE, -, hN₂, hE₁, hE₂, -, hR, hφ⟩ := S.heaps
  obtain rfl : psN = [] := List.map_eq_nil_iff.mp hN₂
  have hE₂' : psE.map Prod.snd = η₂.entries := hE₂
  simp only [List.nil_append] at hφ
  rw [heapSub_eq_locListSub, heapSub_eq_locListSub, ← hE₂']
  exact locListSub.ren η₁.nodupKeys (hE₂' ▸ η₂.nodupKeys) hE₁ hR
    (fun a b h => .inl ((hφ a b).mp h)) S.val

/-- **A machine simulates itself** between two time steps, under the
identity on its signals and its channels, when its heap and its value
are well typed: its signals mention only signals it holds. -/
lemma refl {Δ' : ChanCtx} {v : MVal} {η : Heap} {A : Typ} {D : η.Disjoint ∅} :
    Δ.le Δ' → ⊢[Δ'] η ⦂now → ⊢[Δ', η.type] v.val ⦂ A →
    GcSim Δ η.idRen (ChanRen.id Δ') v (η ✓[D] ∅ ⧸ Δ') v (η ✓[D] ∅ ⧸ Δ') := by
  intro hle Th Tv
  have hφ : ∀ l, l ∈ η.type → η.idRen l l := fun l h => ⟨rfl, Heap.type_fresh.mp h⟩
  have hρ : ∀ κ ∈ Δ', ChanRen.id Δ' κ κ := fun κ h => ⟨rfl, h⟩
  have h₁ : (η.entries.map fun x => (x, x)).map Prod.fst = η.entries := by
    simp [List.map_map, Function.comp_def]
  have h₂ : (η.entries.map fun x => (x, x)).map Prod.snd = η.entries := by
    simp [List.map_map, Function.comp_def]
  refine ⟨HasType.ren_refl Tv hφ hρ, ⟨η.entries.map fun x => (x, x), [], by rw [h₁],
    h₂, List.nil_sublist _, rfl, fun p hp => ?_, by simp, fun a b => ?_⟩,
    ⟨Δ'.entries.map fun x => (x.1, x.1, x.2), ?_, ?_, fun κ₁ κ₂ => ?_⟩,
    fun κ₁ κ₂ ⟨e, h⟩ => ⟨e, hle.mem h⟩⟩
  · simp only [List.mem_map] at hp
    obtain ⟨x, hx, rfl⟩ := hp
    have ST := Th.lookup_SigType (Option.mem_def.mpr (Heap.lookup_of_sublist (List.Sublist.refl _) hx))
    exact ⟨rfl, rfl, HasType.ren_refl ST.head hφ hρ, HasType.ren_refl ST.tail hφ hρ⟩
  · simp only [List.append_nil]
    constructor
    · rintro ⟨rfl, ha⟩
      obtain ⟨p, hp, rfl⟩ := (Heap.mem_iff_of_map_snd h₂).mp ha
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp hp
      exact ⟨(x, x), hp, rfl, rfl⟩
    · rintro ⟨p, hp, rfl, rfl⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
      exact ⟨rfl, Heap.mem_of_sublist (List.Sublist.refl _) hx⟩
  · show List.Sublist _ Δ'.entries
    simp [List.map_map, Function.comp_def]
  · show _ = Δ'.entries
    simp [List.map_map, Function.comp_def]
  · constructor
    · rintro ⟨rfl, h⟩
      obtain ⟨A, hA⟩ := AList.exists_lookup_of_mem h
      exact ⟨A, List.mem_map.mpr ⟨⟨κ₁, A⟩, AList.mem_lookup_iff.mp (Option.mem_def.mpr hA), rfl⟩⟩
    · rintro ⟨A, hA⟩
      obtain ⟨x, hx, he⟩ := List.mem_map.mp hA
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, -⟩ := he
      exact ⟨rfl, AList.mem_keys.mp (List.mem_keys_of_mem hx)⟩

end GcSim

-----------------------------------
-- Runs                          --
-----------------------------------

/-- **A machine as it starts a time step simulates itself**, under the
identity on its signals and its channels, when its heap and its value
are well typed. -/
lemma GcSim.refl_start {Δ Δ' : ChanCtx} {v : MVal} {η : Heap} {A : Typ} :
    Δ.le Δ' → ⊢[Δ'] η ⦂now → ⊢[Δ', η.type] v.val ⦂ A →
    GcSim Δ η.idRen (ChanRen.id Δ') v (∅ ✓[η.empty_disjoint] η ⧸ Δ')
      v (∅ ✓[η.empty_disjoint] η ⧸ Δ') :=
  fun hle Th Tv => (GcSim.refl (D := η.disjoint_empty) hle Th Tv).start

/-- **A collected run simulates the plain run** of a well-typed program on
the same events: the two runs end in machines related by a simulation, as
they start the next time step. -/
theorem StepsGc.sim {Δ : ChanCtx} {t : Term} {A : Typ} : ⊢[Δ] t ⦂ A →
    ∀ {τ : List Event}, (∀ e ∈ τ, ⊢[Δ] e ⦂Event) →
    ∀ {v₁ v₂ : MVal} {η₁ η₂ : Heap} {Δ₁ Δ₂ : ChanCtx}, (t, Δ) [τ]⟹+ (v₁, η₁, Δ₁) →
    (t, Δ) [τ]⟹+ᵍᶜ (v₂, η₂, Δ₂) → ∃ φ ρ,
      GcSim Δ φ ρ v₁ (∅ ✓[η₁.empty_disjoint] η₁ ⧸ Δ₁) v₂ (∅ ✓[η₂.empty_disjoint] η₂ ⧸ Δ₂) := by
  intro T τ
  induction τ with
  | nil =>
      intro _ v₁ v₂ η₁ η₂ Δ₁ Δ₂ S₁ S₂
      cases S₁ with | init I₁ =>
      cases S₂ with | init I₂ =>
      cases InitStep.determ I₁ I₂
      exact ⟨_, _, GcSim.refl_start (InitStep.incr_chans I₁) (Steps.preserve T (.init I₁))
        (Steps.welltyped T (.init I₁))⟩
  | cons e τ ih =>
      intro he v₁ v₂ η₁ η₂ Δ₁ Δ₂ S₁ S₂
      cases S₁ with | react S₁ _ R₁ =>
      cases S₂ with | react S₂ _ R₂ =>
      obtain ⟨φ, ρ, S⟩ := ih (fun e' h => he e' (List.mem_cons_of_mem _ h)) S₁ S₂
      obtain ⟨B, hB, T⟩ := he e (by simp)
      obtain ⟨rfl, rfl, φ', ρ', -, S'⟩ := ReactStepGc.sim S
        (S.id ⟨rfl, AList.mem_of_lookup_eq_some hB⟩)
        (HasType.ren_refl T (fun _ h => absurd h (by simp)) (fun _ h => S.id ⟨rfl, h⟩)) R₁ R₂
      exact ⟨φ', ρ', S'⟩

/-- **A run under any safe collection shows what the plain run shows**, up
to a typed one-to-one renaming of the allocated channels that is the identity
on `Δ`. -/
theorem Steps.gc_sim {Δ : ChanCtx} {t : Term} {A : Typ} {τ : List Event} {v₁ v₂ : MVal}
    {η₁ η₂ : Heap} {Δ₁ Δ₂ : ChanCtx} : ⊢[Δ] t ⦂ A → (∀ e ∈ τ, ⊢[Δ] e ⦂Event) →
    (t, Δ) [τ]⟹+ (v₁, η₁, Δ₁) → (t, Δ) [τ]⟹+ᵍᶜ (v₂, η₂, Δ₂) →
    ∃ ρ : ChanRen, (ChanRen.id Δ).Le ρ ∧
      (∀ ⦃κ₁ κ₂⦄, ρ κ₁ κ₂ → ∃ B, Δ₁.lookup κ₁ = some B ∧ Δ₂.lookup κ₂ = some B) ∧
      (∀ ⦃κ₁ κ₂ κ₂'⦄, ρ κ₁ κ₂ → ρ κ₁ κ₂' → κ₂ = κ₂') ∧
      (∀ ⦃κ₁ κ₁' κ₂⦄, ρ κ₁ κ₂ → ρ κ₁' κ₂ → κ₁ = κ₁') ∧
      Term.Ren (fun _ _ => False) ρ (v₁.val.heapSub η₁) (v₂.val.heapSub η₂) := by
  intro T hτ S₁ S₂
  obtain ⟨φ, ρ, S⟩ := StepsGc.sim T hτ S₁ S₂
  have T' := HasType.heapSub (Steps.welltyped T S₁) (Steps.preserve T S₁)
  exact ⟨ρ, S.id, S.typed, S.func, S.inj,
    S.heapSub.restrict_left fun l _ _ hl => AList.notMem_empty _ (T'.locs_sub l hl)⟩
