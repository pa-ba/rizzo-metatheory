import Init.Data.List.Perm
import Mathlib.Data.List.Lattice
import Mathlib.Data.List.AList
import Mathlib.Data.Finset.Defs

/-!
Additional definitions and lemmas for Mathlib's association list type `AList`
-/

/-- `headTail h` splits `h : x ∈ a :: l` into `x = a` (by `rfl`) and `h : x ∈ l`. -/
macro "headTail " h:ident : tactic =>
  `(tactic| rcases List.mem_cons.mp $h with $(Lean.mkIdent `rfl) | $h:ident)


notation "⟪ " l ", " p " ⟫" => AList.mk l p

abbrev AList' α β := AList (fun _ : α => β)


def AList.le (xs ys : AList β) : Prop := xs.entries.Sublist ys.entries

@[refl,simp]
lemma AList.refl (xs : AList β) : xs.le xs := by simp [AList.le]


lemma AList.refl' (xs : AList β) : xs = xs' → xs.le xs' := fun h => h ▸ AList.refl _

@[simp]
lemma AList.le_empty (xs : AList β) : AList.le ∅ xs := by simp [AList.le]



lemma AList.length_nonempty {xs : AList β} :   xs.entries.length > 0 → xs ≠ ∅ :=
  fun L h => by simp [h] at L

lemma AList.le.trans {l l' l'' : (AList β)} : l.le l' → l'.le l'' → l.le l'' := by
    intros S T
    simp [AList.le] at *
    apply S.trans T

instance : Trans (α := AList β) AList.le AList.le AList.le where
  trans := by
    intros xs ys zs S T
    simp [AList.le] at *
    apply S.trans T


def AList.cons {α} [DecidableEq α] {β : α → Type} (k : α) (v : β k) (l : AList β) (p : k ∉ l) : AList β :=
  ⟨ ⟨ k, v ⟩ :: l.entries , l.nodupKeys.cons p ⟩

@[simp]
lemma AList.le.cons {α} [DecidableEq α] {β : α → Type}  (k : α) (v : β k)  (l : AList β) (p : k ∉ l)
  : l.le (l.cons k v p) := by
  simp[AList.le]; apply List.Sublist.cons; rfl

@[grind .,simp]
lemma AList.lookup_cons {α} [DecidableEq α] {β : α → Type} (k : α) (x : β k) (xs : AList β) (p : k ∉ xs) :
  x ∈ (xs.cons k x p).lookup k := by
  simp[AList.lookup,AList.cons]



@[simp]
lemma AList.le.cons_both {α} [DecidableEq α] {β : α → Type} {k v} {xs ys : AList β} {p : k ∉ xs} {p' : k ∉ ys}
  : xs.le ys → (xs.cons k v p).le (ys.cons k v p') := by
  intros S
  simp[AList.le]; apply List.Sublist.cons_cons;
  assumption

lemma AList.le.mem {α} {β : α → Type} {xs ys : AList β} {l} :
    xs.le ys → l ∈ xs → l ∈ ys := by
  intro h hl
  rw [AList.mem_keys] at hl ⊢
  exact ((h.map Sigma.fst).subset) hl

/-- Looking up a different key is unaffected by a `cons`. -/
lemma AList.lookup_cons_ne {α} [DecidableEq α] {β : α → Type} {k k' v}
    {xs : AList β} (p : k ∉ xs) :
    k' ≠ k → (xs.cons k v p).lookup k' = xs.lookup k' := by
  intro h
  simp [AList.lookup, AList.cons, List.dlookup_cons_ne _ ⟨k, v⟩ h]

def AList.alloc {β : Nat → Type } (η : AList β) : Nat := (η.keys.max?.getD 0).succ



lemma AList.alloc_greater {β : Nat → Type } (η : AList β) : k ∈ η →  (η.alloc > k) := by
  intro M
  simp [AList.alloc]
  have M' : k ∈ η.keys := by assumption
  apply List.le_max?_getD_of_mem (k := 0) at M'
  grind


lemma AList.alloc_fresh' {β : Nat → Type } (η : AList β) : k ≥ η.alloc → k ∉ η := by
  intros L M
  apply η.alloc_greater at M
  generalize η.alloc = m at *
  grind

@[simp]
lemma AList.alloc_fresh {β : Nat → Type } (η : AList β) : η.alloc ∉ η := by
  apply η.alloc_fresh'
  grind

def List.entryMap (f: β → β') (l : List (Sigma (fun _ : α => β))) : List (Sigma (fun _ : α => β')) :=
  l.map (fun ⟨x,y⟩ => ⟨ x , f y⟩ )

@[simp]
lemma List.entryMap_keys (l : List (Sigma (fun _ : α => β))) (f : β → β') :
  (l.entryMap f).keys = l.keys := by
  cases l
  case nil => simp[entryMap]
  case cons => simp[entryMap]; apply List.entryMap_keys

@[simp]
lemma List.entryMap_NodupKeys (l : List (Sigma (fun _ : α => β))) (f : β → β')
  : l.NodupKeys → (l.entryMap f).NodupKeys := by
  simp[NodupKeys]

lemma List.dlookup_entryMap {α β γ} {f : β → γ} {xs : List (Sigma (fun _ : α => β))} [DecidableEq α] {l}:
   List.dlookup l (List.entryMap f xs) = Option.map f (List.dlookup l xs) := by
    cases xs
    . simp [List.entryMap]
    . simp [List.entryMap,dlookup]
      split
      . simp
      . apply dlookup_entryMap

def AList.concat {α} [DecidableEq α] {β : α → Type} (l : AList β) (k : α) (v : β k)
     (p : k ∉ l) : AList β :=
  ⟨ l.entries.concat ⟨ k, v ⟩ , by
    simp[List.NodupKeys,List.keys]
    rw[List.nodup_append]
    split_ands <;> try simp
    apply l.nodupKeys
    intros x y E Q
    subst_eqs
    apply p
    simp[AList.mem_keys,AList.keys.eq_1]
    apply List.mem_keys_of_mem at E
    simp at E
    assumption
   ⟩


lemma AList.mem_concat {α} [DecidableEq α] {β : α → Type} {xs : AList β} {k k' : α} {v : β k'}
    {p : k' ∉ xs} : k ∈ xs.concat k' v p ↔ k ∈ xs ∨ k = k' := by
  show k ∈ (xs.concat k' v p).keys ↔ k ∈ xs.keys ∨ k = k'
  simp [AList.keys, AList.concat, List.keys]

def AList.append {α} [DecidableEq α] {β : α → Type}
  (xs ys : AList β) (D : xs.Disjoint ys) : AList β :=
  ⟨ xs.entries ++ ys.entries, by
  simp[List.NodupKeys,List.keys]
  apply List.Nodup.append xs.nodupKeys ys.nodupKeys
  apply D
  ⟩


lemma AList.concat_inj {α} [DecidableEq α] {β : Type}  {η η' : AList' α β}
    {l l' s s' p' p}
    : η.concat l s p = η'.concat l' s' p' → η = η' /\ l = l' /\ s = s' := by
  intros E
  rw[AList.ext_iff] at E
  simp[AList.concat,-List.concat_eq_append] at E
  rw[List.concat_inj] at E
  rw[<-AList.ext_iff] at E
  grind

lemma AList.concat_append  {α} [DecidableEq α] {β : α → Type} {l s} {xs ys : AList β}
    {p' : l ∉ ys}
    {D' : xs.Disjoint (ys.cons l s p')}
    {p : l ∉ xs}
    {D : (xs.concat l s p).Disjoint ys}:
    (xs.concat l s p).append ys D = xs.append (ys.cons l s p') D'
    := by
  rw [AList.ext_iff]
  cases xs with | mk xs D
  cases ys with | mk ys D
  simp[cons,append,concat]


lemma List.concat_non_empty {xs} : [] ≠ xs ++ [x] := by simp


lemma AList.length_empty {xs : AList β} :   xs.entries.length = 0 → xs = ∅ :=
  fun L => AList.ext (List.length_eq_zero_iff.mp L)

lemma AList.cons_decompose {α} [DecidableEq α] {β : α → Type} {xs : AList β} {n : Nat} :
  xs.entries.length = n.succ →
  ∃ (ys : AList β), ∃ l x, ∃ (p : l ∉ ys), xs = ys.cons l x p /\ ys.entries.length = n := by
  intros E
  cases xs with | mk xs D
  cases xs
  case nil =>
    simp! at E
  case cons x xs =>
    simp! at E
    exists ⟪xs, List.nodupKeys_of_nodupKeys_cons D⟫, x.1, x.2, (List.nodupKeys_cons.mp D).1


/-- An association list without its last entry. -/
def AList.dropLast {α} [DecidableEq α] {β : α → Type} (xs : AList β) : AList β :=
  ⟨xs.entries.dropLast, List.NodupKeys.sublist (List.dropLast_sublist _) xs.nodupKeys⟩

theorem AList.dropLast_concat {α} [DecidableEq α] {β : α → Type} {xs : AList β} {l : α}
    {x : β l} :
    xs.entries.getLast? = some ⟨l, x⟩ →
      ∃ p, xs = xs.dropLast.concat l x p := by
  intro h
  have hs : xs.entries = xs.entries.dropLast ++ [⟨l, x⟩] :=
    (List.dropLast_append_getLast? _ h).symm
  have hnd := xs.nodupKeys
  have hp : l ∉ xs.dropLast := by
    rw [AList.mem_keys]
    intro hm
    rw [hs] at hnd
    have := (List.nodupKeys_middle (l₁ := xs.entries.dropLast) (l₂ := [])
      (s := ⟨l, x⟩)).mp (by simpa using hnd)
    simp only [List.append_nil] at this
    exact (List.nodupKeys_cons.mp this).1 (by simpa [AList.keys, AList.dropLast] using hm)
  refine ⟨hp, ?_⟩
  rw [AList.ext_iff]
  simp only [AList.concat, AList.dropLast, List.concat_eq_append]
  exact hs

lemma AList.concat_decompose {α} [DecidableEq α] {β : α → Type} {xs : AList β} {n : Nat}:
  xs.entries.length = n.succ →
  ∃ (ys : AList β), ∃ l x, ∃ (p : l ∉ ys), xs = ys.concat l x p /\ ys.entries.length = n := by
  intro E
  obtain ⟨⟨l, x⟩, hl⟩ := Option.isSome_iff_exists.mp
    (List.getLast?_isSome.mpr (List.ne_nil_of_length_eq_add_one E))
  obtain ⟨p, hx⟩ := AList.dropLast_concat hl
  exact ⟨xs.dropLast, l, x, p, hx, by simp [AList.dropLast, List.length_dropLast, E]⟩

lemma AList.nonempty_decompose {α} [DecidableEq α] {β : α → Type} {xs : AList β} :
    xs ≠ ∅ → ∃ (ys : AList β), ∃ l x, ∃ (p : l ∉ ys), xs = ys.concat l x p := by
  intros N
  have N : ∃ (n : Nat), xs.entries.length = n.succ := by
    cases xs with | mk xs M
    cases xs
    case nil => contradiction
    case cons tl => exists tl.length
  rcases N with ⟨n,L⟩
  apply AList.concat_decompose at L
  grind


@[symm]
lemma AList.Disjoint.symm {xs ys : AList β} : xs.Disjoint ys → ys.Disjoint xs := by
  intros D
  have D' : xs.keys.Disjoint ys.keys := by assumption
  symm at D'
  apply D'

-------------------------
-- Disjointness lemmas --
-------------------------


lemma AList.le_Disjoint  (η η' η'' : AList β) : η.le η' → η'.Disjoint η'' → η.Disjoint η'' := by
  simp[Disjoint, AList.le, AList.keys]
  intros S D k E
  apply List.Sublist.subset at S
  unfold Subset at S
  apply List.exists_of_mem_keys at E
  rcases E with ⟨v,E⟩
  apply S at E
  apply List.mem_keys_of_mem at E; simp at E
  apply D at E
  apply E

/-- A key concatenated to `xs` is not in a list disjoint from the result. -/
lemma AList.Disjoint.concat_nin {α} [DecidableEq α] {β β' : α → Type} {l s} {xs : AList β}
    {ys : AList β'} {p : l ∉ xs} : (xs.concat l s p).keys.Disjoint ys.keys → l ∉ ys :=
  fun D => D (by simp [AList.concat, AList.keys, List.keys])

/-- The last key of `xs.concat l s p` moves to the front of a list disjoint from it. -/
lemma AList.Disjoint.concat_cons {α} [DecidableEq α] {β β' : α → Type} {l s s'} {xs : AList β}
    {ys : AList β'} {p : l ∉ xs} {p' : l ∉ ys} :
    (xs.concat l s p).keys.Disjoint ys.keys → xs.keys.Disjoint (ys.cons l s' p').keys := by
  have := AList.mem_keys.not.mp p
  simp_all [AList.concat, AList.cons, AList.keys, List.keys, List.disjoint_append_left,
    List.disjoint_cons_right]


lemma AList.Disjoint_cons {α} [DecidableEq α] {β : α → Type} {xs ys : AList β}
    {l x}  {p : l ∉ xs} : (xs.cons l x p).Disjoint ys →  xs.Disjoint ys := by
  intros D
  apply List.disjoint_of_disjoint_cons_left
  assumption

@[grind .]
lemma AList.le.lookup {α} [DecidableEq α] {β : α → Type} {k x} {xs ys : AList β} :
  xs.le ys → x ∈ xs.lookup k → x ∈ ys.lookup k := by
  intros S L
  simp [AList.le, AList.lookup] at *
  have L' : x ∈ List.dlookup k xs.entries := by assumption
  rw [List.mem_dlookup_iff xs.nodupKeys] at L'
  have E := List.Sublist.mem L' S
  rw [<- List.mem_dlookup_iff ys.nodupKeys] at E
  apply E

/-- A present key has the same lookup in a larger heap. -/
lemma AList.lookup_eq_of_le_mem {α} [DecidableEq α] {β : α → Type} {xs ys : AList β} {l} :
    xs.le ys → l ∈ xs → ys.lookup l = xs.lookup l := by
  intro hle hl
  obtain ⟨sl, hsl⟩ := Option.isSome_iff_exists.mp (AList.lookup_isSome.mpr hl)
  rw [hsl]; exact AList.le.lookup hle hsl

/-- Disjointness of two association lists, as a test. -/
def AList.disjointB {α} [DecidableEq α] {β : α → Type} (a b : AList β) : Bool :=
  a.keys.all fun k => !(b.keys.contains k)

theorem AList.disjointB_sound {α} [DecidableEq α] {β : α → Type} {a b : AList β} :
    a.disjointB b = true → a.Disjoint b := by
  intro h k hk hk'
  simp only [AList.disjointB, List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    List.contains_eq_mem, decide_eq_false_iff_not] at h
  exact h k hk hk'

lemma AList.mem_of_lookup_eq_some {α} [DecidableEq α] {β : α → Type} {l : AList β} {a : α}
    {b : β a} (h : l.lookup a = some b) : a ∈ l :=
  AList.lookup_isSome.mp (by rw [h]; rfl)

lemma AList.exists_lookup_of_mem {α} [DecidableEq α] {β : α → Type} {l : AList β} {a : α}
    (h : a ∈ l) : ∃ b, l.lookup a = some b :=
  Option.isSome_iff_exists.mp (AList.lookup_isSome.mpr h)
