import Mathlib.Data.Finset.Defs
import Rizzo.AList

import Rizzo.Terms

/-!
Environments and their components (channel contexts, stores, heaps), and
the order of the signals of a heap.
-/

open Term
open Typ

---------------------------
-- Definition of events. --
-- (`e` in Fig. 1)     --
---------------------------
structure Event : Type where
    mk ::
    chan : Chan
    val : Term

notation κ " ↦ " v  => Event.mk κ v



structure Sig where
  mk ::
  type : Typ
  head : MVal
  ticked : Bool
  tail : MVal

notation "mksig" => Sig.mk


abbrev HeapTy := AList' Loc Typ

abbrev HeapTy.le : HeapTy → HeapTy → Prop := AList.le


abbrev Heap := AList' Loc Sig

--  The suffix of a heap after a location
def afterLoc (l : Loc) : List (Σ _ : Loc, Sig) → List (Σ _ : Loc, Sig)
  | [] => []
  | e :: rest => if e.fst = l then rest else afterLoc l rest

lemma afterLoc_sublist (l : Loc) : ∀ es : List (Σ _ : Loc, Sig), (afterLoc l es).Sublist es
  | [] => by simp [afterLoc]
  | e :: rest => by
      rw [afterLoc]
      split
      · exact (List.Sublist.refl rest).cons e
      · exact (afterLoc_sublist l rest).cons e

lemma keys_afterLoc_sub {l : Loc} {rest : List (Σ _ : Loc, Sig)} {x} :
    x ∈ (afterLoc l rest).keys → x ∈ rest.keys :=
  fun h => (List.Sublist.map _ (afterLoc_sublist l rest)).mem h

lemma afterLoc_length_lt (l : Loc) : ∀ {es : List (Σ _ : Loc, Sig)},
    (∃ e ∈ es, e.fst = l) → (afterLoc l es).length < es.length
  | [], h => by simp at h
  | e :: rest, h => by
      rw [afterLoc]
      split
      · simp
      · rename_i hne
        have hrest : ∃ e' ∈ rest, e'.fst = l := by
          obtain ⟨e', he', hfst⟩ := h
          rcases List.mem_cons.mp he' with rfl | hmem
          · exact absurd hfst hne
          · exact ⟨e', hmem, hfst⟩
        have := afterLoc_length_lt l hrest
        simp only [List.length_cons]; omega

-- `afterLoc` of a cons at the matching key drops the head.
lemma afterLoc_cons_self {l s es} :
    afterLoc l (⟨l, s⟩ :: es) = es := by simp [afterLoc]

-- `afterLoc` of a cons at a different key ignores the head.
lemma afterLoc_cons_ne {l l' s es} :
    l' ≠ l → afterLoc l (⟨l', s⟩ :: es) = afterLoc l es := by intro h; simp [afterLoc, h]

/-- `afterLoc` is monotone along sublists. -/
lemma afterLoc_mono {l : Loc} : ∀ {xs ys : List (Σ _ : Loc, Sig)},
    xs.Sublist ys → (afterLoc l xs).Sublist (afterLoc l ys) := by
  intro xs ys h
  induction h with
  | slnil => exact List.Sublist.refl _
  | cons a h ih =>
      rw [afterLoc]
      split
      · exact (afterLoc_sublist l _).trans h
      · exact ih
  | cons_cons a h ih =>
      rw [afterLoc, afterLoc]
      split
      · exact h
      · exact ih

/-- For `c` after `m`, what follows `c` is the same in the whole list and after `m`. -/
lemma afterLoc_afterLoc {m c : Loc} : ∀ {es : List (Σ _ : Loc, Sig)}, es.NodupKeys →
    c ∈ (afterLoc m es).keys → afterLoc c es = afterLoc c (afterLoc m es)
  | [], _, h => by simp [afterLoc] at h
  | e :: rest, N, h => by
      rw [List.nodupKeys_cons] at N
      obtain ⟨hne, N'⟩ := N
      by_cases hm : e.fst = m
      · have h' : afterLoc m (e :: rest) = rest := by simp [afterLoc, hm]
        rw [h'] at h ⊢
        have hc : e.fst ≠ c := fun he => hne (he ▸ h)
        simp [afterLoc, hc]
      · have h' : afterLoc m (e :: rest) = afterLoc m rest := by simp [afterLoc, hm]
        rw [h'] at h ⊢
        have hc : e.fst ≠ c := fun he => hne (he ▸ keys_afterLoc_sub h)
        simp only [afterLoc, hc, ite_false]
        exact afterLoc_afterLoc N' h

/-- A signal is not below itself. -/
lemma afterLoc_not_mem_self {l : Loc} : ∀ {es : List (Σ _ : Loc, Sig)}, es.NodupKeys →
    l ∉ (afterLoc l es).keys
  | [], _ => by simp [afterLoc]
  | e :: rest, N => by
      rw [List.nodupKeys_cons] at N
      by_cases h : e.fst = l
      · simp only [afterLoc, h, ite_true]; exact h ▸ N.1
      · simp only [afterLoc, h, ite_false]; exact afterLoc_not_mem_self N.2

lemma afterLoc_total {l l' : Loc} : ∀ {es : List (Σ _ : Loc, Sig)}, l ∈ es.keys → l' ∈ es.keys →
    l ≠ l' → l ∈ (afterLoc l' es).keys ∨ l' ∈ (afterLoc l es).keys
  | [], h, _, _ => by simp at h
  | e :: rest, h, h', hne => by
      simp only [List.keys_cons, List.mem_cons] at h h'
      by_cases hl : e.fst = l
      · right
        have hr : l' ∈ rest.keys := by
          rcases h' with h' | h'
          · exact absurd (hl.symm.trans h'.symm) hne
          · exact h'
        simpa [afterLoc, hl] using hr
      · by_cases hl' : e.fst = l'
        · left
          have hr : l ∈ rest.keys := by
            rcases h with h | h
            · exact absurd h.symm hl
            · exact h
          simpa [afterLoc, hl'] using hr
        · have hr : l ∈ rest.keys := by
            rcases h with h | h
            · exact absurd h.symm hl
            · exact h
          have hr' : l' ∈ rest.keys := by
            rcases h' with h' | h'
            · exact absurd h'.symm hl'
            · exact h'
          simpa [afterLoc, hl, hl'] using afterLoc_total hr hr' hne

namespace Heap

abbrev le : Heap → Heap → Prop := AList.le

lemma le.trans' {η η' η'' : Heap} : η'.le η'' → η.le η' → η.le η'' := by
  intros S1 S2; apply S2.trans S1

def type (η : Heap) : HeapTy :=  ⟨ η.entries.entryMap (fun r => r.type  ) , List.entryMap_NodupKeys _ _ (η.nodupKeys) ⟩

@[simp] lemma type_empty : (∅ : Heap).type = ∅ := rfl


lemma type_lookup {η : Heap} : η.type.lookup l = (η.lookup l).map Sig.type := by
  simp [AList.lookup,Heap.type,List.dlookup_entryMap]



lemma type_cons {η : Heap} {p p'} :
    type (η.cons l s p) = η.type.cons l s.type p' := by
  rw [AList.ext_iff]
  cases η with | mk η D
  simp[AList.cons,type,List.entryMap]


@[simp]
lemma type_keys {η : Heap} : η.type.keys = η.keys := by
  cases η with | mk η D
  simp[AList.keys,type]



lemma type_Disjoint {η η' : Heap} : η.Disjoint η' → η.type.Disjoint (η'.type) := by
  simp[AList.Disjoint]

/-- The empty heap is disjoint from every heap… -/
lemma disjoint_empty (η : Heap) : η.Disjoint ∅ := by simp [AList.Disjoint]

/-- …on either side. -/
lemma empty_disjoint (η : Heap) : (∅ : Heap).Disjoint η := by simp [AList.Disjoint]

lemma type_fresh {η:Heap} : l ∈ η.type ↔ l ∈ η := by
  rw[<-AList.lookup_isSome]
  rw[Heap.type_lookup]
  simp
  rw[<-AList.lookup_isSome]

/-- Looking up the freshly-concatenated key returns its value. -/
lemma lookup_concat_self {ηE : Heap} {l₀ s₀} (p : l₀ ∉ ηE) :
    (ηE.concat l₀ s₀ p).lookup l₀ = some s₀ := by
  have hp : l₀ ∉ ηE.entries.keys := by rw [AList.mem_keys] at p; exact p
  simp [AList.lookup, AList.concat, List.concat_eq_append, List.dlookup_eq_none.mpr hp]

/-- Looking up a different key ignores the concatenated entry. -/
lemma lookup_concat_ne {ηE : Heap} {l₀ l s₀} (p : l₀ ∉ ηE) :
    l ≠ l₀ → (ηE.concat l₀ s₀ p).lookup l = ηE.lookup l := by
  intro h
  simp [AList.lookup, AList.concat, List.concat_eq_append, h]

--  The heap restricted to the entries after a location

def below (η : Heap) (l : Loc) : Heap :=
  ⟨ afterLoc l η.entries,
    List.NodupKeys.sublist (afterLoc_sublist l η.entries) η.nodupKeys ⟩

lemma below_le {η : Heap} {l} : (η.below l).le η :=
  afterLoc_sublist l η.entries

lemma below_length_lt {η : Heap} {l} :
    l ∈ η → (η.below l).entries.length < η.entries.length := by
  intro h
  apply afterLoc_length_lt
  obtain ⟨s, hs⟩ := AList.exists_lookup_of_mem h
  exact ⟨⟨l, s⟩, AList.mem_lookup_iff.mp hs, rfl⟩

lemma below_mono {η η' : Heap} {l} : η.le η' → (η.below l).le (η'.below l) :=
  afterLoc_mono

/-- The signals below a just-added `l` are those of the heap it was added to. -/
lemma below_cons {η : Heap} {l s p} : Heap.below (η.cons l s p) l = η := by
  rw [AList.ext_iff]; exact afterLoc_cons_self

/-- A heap below which `l` was added lies below `l` in every larger heap. -/
lemma le_below_of_cons {η η' : Heap} {l s p} : (η.cons l s p).le η' → η.le (η'.below l) :=
  fun h => by simpa only [below_cons] using below_mono (l := l) h

lemma not_mem_below_self {η : Heap} {l : Loc} : l ∉ η.below l :=
  afterLoc_not_mem_self η.nodupKeys

/-- Below `c` within the part below `l` is below `c` in the whole heap. -/
lemma below_below {η : Heap} {l c : Loc} (h : c ∈ η.below l) :
    (η.below l).below c = η.below c := by
  rw [AList.ext_iff]
  exact (afterLoc_afterLoc η.nodupKeys h).symm

/-- Of two signals of a heap, one is older than the other. -/
lemma below_total {η : Heap} {l l' : Loc} (h : l ∈ η) (h' : l' ∈ η) (hne : l ≠ l') :
    l ∈ η.below l' ∨ l' ∈ η.below l :=
  afterLoc_total h h' hne

/-- The signals older than an older signal are older. -/
lemma below_le_below {η : Heap} {l l' : Loc} (h : l ∈ η.below l') :
    (η.below l).le (η.below l') := by
  rw [← Heap.below_below h]; exact Heap.below_le

/-- Follow stored tails of the form `tail l'` (in the heap below) to the last
signal; `MVal.tail` of that. -/
def tailOf (η : Heap) (l : Loc) : MVal :=
  match _h : η.lookup l with
  | some ⟨_, _, _, ⟨.tail (.loc l'), _⟩⟩ => (η.below l).tailOf l'
  | _ => MVal.tail l
termination_by η.entries.length
decreasing_by exact below_length_lt (AList.lookup_isSome.mp (by simp [_h]))

-- `tailOf` follows a stored tail that refers to the tail of another signal ...
lemma tailOf_tail {η : Heap} {l l' s} :
    η.lookup l = some s → s.tail = MVal.tail l' → η.tailOf l = (η.below l).tailOf l' := by
  intro hs ht
  obtain ⟨A, hd, b, tl⟩ := s
  simp only at ht; subst ht
  rw [tailOf]
  split
  · simp_all [MVal.tail]
  · rename_i hn
    exact absurd hs (hn _ _ _ _ _)

-- ... and otherwise refers to the tail of the signal at `l` itself.
lemma tailOf_not_tail {η : Heap} {l} :
    (∀ s l', η.lookup l = some s → s.tail ≠ MVal.tail l') → η.tailOf l = MVal.tail l := by
  intro hn
  rw [tailOf]
  split
  · rename_i hs
    exact absurd rfl (hn _ _ hs)
  · rfl

/-- `Heap.tailOf` stops at a signal whose stored tail is not a `tail`. -/
lemma tailOf_of_not_tail {η : Heap} {z : Loc} {Z : Sig} :
    η.lookup z = some Z → (¬ ∃ a, Z.tail = MVal.tail a) → η.tailOf z = MVal.tail z :=
  fun hz h => Heap.tailOf_not_tail fun s b hs hb =>
    h ⟨b, by rw [hz, Option.some.injEq] at hs; subst hs; exact hb⟩

/-- `Heap.tailOf` only looks at the entry of `l` and the entries below it. -/
lemma tailOf_congr {η η' : Heap} {l : Loc} :
    η.lookup l = η'.lookup l → η.below l = η'.below l → η.tailOf l = η'.tailOf l := by
  intro hl hb
  by_cases h : ∃ s l', η.lookup l = some s ∧ s.tail = MVal.tail l'
  · obtain ⟨s, l', hs, ht⟩ := h
    have hs' : η'.lookup l = some s := by rwa [← hl]
    rw [Heap.tailOf_tail hs ht, Heap.tailOf_tail hs' ht, hb]
  · have hn : ∀ s l', η.lookup l = some s → s.tail ≠ MVal.tail l' :=
      fun s l' hs ht => h ⟨s, l', hs, ht⟩
    have hn' : ∀ s l', η'.lookup l = some s → s.tail ≠ MVal.tail l' :=
      fun s l' hs => hn s l' (by rwa [hl])
    rw [Heap.tailOf_not_tail hn, Heap.tailOf_not_tail hn']

end Heap


def Sig.tickAt (s : Sig) (η : Heap) (l : Loc)
  := {s with ticked := true, tail := η.tailOf l}

def Term.isSome (t : Term) :=
  match t with
  | in1 _ => true
  | _ => false
def MVal.isSome (v : MVal) := v.val.isSome

-- simp lemmas at the injections, not the definition: unfolding `MVal.isSome`
-- first would hide `(MVal.in1 v).isSome`
@[simp] lemma MVal.isSome_in1 {v : MVal} : (MVal.in1 v).isSome = true := rfl
@[simp] lemma MVal.isSome_in2 {v : MVal} : (MVal.in2 v).isSome = false := rfl

lemma Term.isSome_ex {t : Term} : t.isSome → ∃ (s : Term), t = s.in1 := by
  intros T
  simp[Term.isSome] at T
  grind

------------------------------------
-- Definition of ticked predicate --
-- (Fig. 8)                       --
------------------------------------

def Term.ticked (t : Term) (η : Heap) (κ : Chan) : Bool :=
  match t with
  | .wait (.chan κ') => κ = κ'
  | .watch (.loc l) =>
    match η.lookup l with
    | .some s => s.ticked /\ s.head.val.isSome
    | .none => false
  | .never => false
  | .select s t => s.ticked η κ \/ t.ticked η κ
  | .appE _ t => t.ticked η κ
  | .tail (.loc l) =>
    match η.lookup l with
    | .some r => r.ticked
    | .none => false
  | _ => false


abbrev MVal.ticked (t : MVal) (η : Heap) (κ : Chan) : Bool := t.val.ticked η κ

structure Store where
  now : Heap
  earlier : Heap
  disjoint : now.Disjoint earlier

notation : 191 ηN : 201 "✓[" D : 201 "]" ηE : 201 => Store.mk ηN ηE D

instance : EmptyCollection Store where
  emptyCollection := ∅ ✓[by simp[AList.Disjoint]] ∅

@[simp] lemma Store.empty_now : (∅ : Store).now = ∅ := rfl
@[simp] lemma Store.empty_earlier : (∅ : Store).earlier = ∅ := rfl

namespace Store

@[grind]
structure le (σ σ' : Store) : Prop where
  now : σ.now.le σ'.now
  earlier : σ.earlier = σ'.earlier

@[refl,simp]
theorem refl (σ : Store) : σ.le σ
  := by constructor <;> rfl


theorem le.trans {σ σ' σ'' : Store} : σ.le σ' → σ'.le σ'' → σ.le σ'' := by
  intros S T; constructor;
  apply S.now.trans T.now
  rw [S.earlier, T.earlier]

instance : IsTrans Store Store.le where
  trans := by
    intros σ σ2 σ3 S T; apply S.trans T

instance : Membership Loc Store :=
  ⟨fun σ l => l ∈ σ.now \/ l ∈ σ.earlier⟩

lemma now_fresh {σ : Store} : l ∉ σ → l ∉ σ.now := by
  intros N M; apply N; apply Or.inl; assumption

def insert (σ : Store) (l : Loc) (s : Sig) (p : l ∉ σ) : Store :=
 σ.now.cons l s (σ.now_fresh p)
   ✓[by
      intros l M M'
      apply p
      cases M
      case head => simp at *; apply Or.inr; apply M'
      case tail M'' => apply σ.disjoint at M''; contradiction]
  σ.earlier

/-- The signals below the one just inserted are those the now heap held. -/
@[simp] lemma insert_now_below {σ : Store} {l : Loc} {s : Sig} {p : l ∉ σ} :
    (σ.insert l s p).now.below l = σ.now :=
  Heap.below_cons (p := now_fresh p)

@[simp]
lemma le.insert (σ : Store) (l : Loc) (s : Sig) (p : l ∉ σ)
  : σ.le (σ.insert l s p) := by
  constructor; apply AList.le.cons; apply Store.now_fresh p
  simp [Store.insert]

def alloc (σ : Store) : Loc := max (σ.now.alloc) (σ.earlier.alloc)

lemma alloc_fresh' (σ : Store) : k ≥ σ.alloc → k ∉ σ := by
  intro L M
  simp [Store.alloc] at *
  cases L
  cases M
  case inl M => apply AList.alloc_fresh' at M; contradiction; assumption
  case inr M => apply AList.alloc_fresh' at M; contradiction; assumption

@[simp]
lemma alloc_fresh (σ : Store) : σ.alloc ∉ σ := by
  apply σ.alloc_fresh'; grind

/-- The location a store allocates next is not in its now heap. -/
lemma alloc_not_mem_now (σ : Store) : σ.alloc ∉ σ.now := now_fresh σ.alloc_fresh


def type (σ : Store) := σ.earlier.type.append (σ.now.type) (Heap.type_Disjoint σ.disjoint.symm)


end Store

abbrev ChanCtx : Type := AList (fun _ : Chan => Typ)


abbrev ChanCtx.le : ChanCtx → ChanCtx → Prop := AList.le

structure Env where
  store : Store
  chans : ChanCtx

infix : 190 " ⧸ "  => Env.mk

namespace Env

abbrev now (ε : Env) := ε.store.now
abbrev earlier (ε : Env) := ε.store.earlier

@[grind]
structure le (ε ε' : Env) : Prop where
  store : ε.store.le ε'.store
  chans : ε.chans.le ε'.chans

@[refl,simp]
theorem refl (ε : Env) : ε.le ε := by constructor <;> rfl


theorem le.trans {ε ε' ε'' : Env} : ε.le ε' → ε'.le ε'' → ε.le ε'' := by
  intros S T; constructor;
  apply IsTrans.trans; apply S.store; apply T.store
  apply IsTrans.trans; apply S.chans; apply T.chans

instance : IsTrans Env Env.le where
  trans := by
    intros ε ε2 ε3 S T; apply S.trans T

lemma eq_inv :
    ηN ✓[D] ηE ⧸ Δ = ηN' ✓[D'] ηE' ⧸ Δ' → ηN = ηN' /\ ηE = ηE' /\ Δ = Δ' := by
  intros E
  cases E
  grind
end Env

notation ε ".σ" => Env.store ε
notation ε ".σN" => Env.now ε


------------------------------------------------------
-- Lemmas about the environments, stores, and heaps --
------------------------------------------------------


@[simp]
lemma Store.lookup_insert (k : Loc) x (σ : Store) (p : k ∉ σ) :
  x ∈ (σ.insert k x p).now.lookup k := by
  simp[AList.lookup,Store.insert,AList.cons]

@[grind .,simp]
lemma Heap.le.type (η η' : Heap) : η.le η' → η.type.le η'.type := by
  intro S
  simp [Heap.type,List.entryMap, AList.le] at *
  apply List.Sublist.map
  apply S


lemma Store.le_type {σ σ' : Store} : σ.le σ' → σ.type.le σ'.type := by
  intros S
  rcases S with ⟨S1, S2⟩
  apply Heap.le.type at S1
  simp[Store.type, AList.le, AList.append] at *
  rw[S2]
  apply List.Sublist.append_left
  assumption

/-- The now heap cut down to the signals older than `l`. -/
def Store.below (σ : Store) (l : Loc) : Store :=
  σ.now.below l ✓[AList.le_Disjoint _ _ _ Heap.below_le σ.disjoint] σ.earlier

/-- A location of a store is not the one it allocates next. -/
lemma Store.ne_alloc {σ : Store} {l : Loc} (h : l ∈ σ) : l ≠ σ.alloc :=
  fun e => σ.alloc_fresh (e ▸ h)

/-- A store holds what it held before an insertion. -/
lemma Store.mem_insert {σ : Store} {l k : Loc} {s : Sig} (p : k ∉ σ) (h : l ∈ σ) :
    l ∈ σ.insert k s p := by
  rcases h with h | h
  · exact .inl (AList.le.mem (Store.le.insert σ k s p).now h)
  · exact .inr h

/-- The new entry of an insertion. -/
lemma Store.mem_insert_self {σ : Store} {k : Loc} {s : Sig} (p : k ∉ σ) :
    k ∈ σ.insert k s p :=
  .inl (AList.mem_of_lookup_eq_some (Option.mem_def.mp (Store.lookup_insert k s σ p)))

/-- An insertion leaves the other entries of the now heap alone. -/
lemma Store.lookup_insert_ne {σ : Store} {l k : Loc} {s : Sig} (p : k ∉ σ) (h : l ≠ k) :
    (σ.insert k s p).now.lookup l = σ.now.lookup l :=
  AList.lookup_cons_ne (σ.now_fresh p) h
