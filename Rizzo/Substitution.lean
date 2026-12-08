import Rizzo.Typing


@[simp]
def Term.subs (t : Term) (s : Subs) (m : Nat) : Term  :=
  match t with
  | unit => unit
  | pair t1 t2 => pair (t1.subs s m) (t2.subs s m)
  | in1 t' => in1 (t'.subs s m)
  | in2 t' => in2 (t'.subs s m)
  | lam u => lam (u.subs s (m + 1))
  | app t1 t2 => app (t1.subs s m) (t2.subs s m)
  | case t1 t2 t3 => case (t1.subs s m) (t2.subs s (m + 1)) (t3.subs s (m + 1))
  | pr1 t' => pr1 (t'.subs s m)
  | pr2 t' => pr2 (t'.subs s m)
  | delay t' => delay (t'.subs s m)
  | never => never
  | wait t' => wait (t'.subs s m)
  | watch t' => watch (t'.subs s m)
  | newchan A => newchan A
  | chan κ => chan κ
  | select t1 t2 => select (t1.subs s m) (t2.subs s m)
  | appE t1 t2 => appE (t1.subs s m) (t2.subs s m)
  | appA t1 t2 => appA (t1.subs s m) (t2.subs s m)
  | head t' => head (t'.subs s m)
  | tail t' => tail (t'.subs s m)
  | sig A t1 t2 => sig A (t1.subs s m) (t2.subs s m)
  | cons A t' => cons A (t'.subs s m)
  | recur F B t1 t2 => recur F B (t1.subs s (m + 1)) (t2.subs s m)
  | var x => if LT : x < m then (.var x) else if LT' : x - m < s.length then s.get ⟨ x - m , by omega ⟩ else .var x
  | loc l => loc l
  | fix u => fix (u.subs s (m + 1))


def Term.sub (t : Term) (s : Term) : Term  :=
  t.subs [s] 0



-----------------------------
-- Typing of substitutions --
-----------------------------

inductive SubsType (H : HeapTy) (Δ : ChanCtx) : Subs → Ctx → Prop where
| nil : SubsType H Δ [] []
| cons : ⊢[Δ, H] t ⦂ A → SubsType H Δ γ Γ → SubsType H Δ (t :: γ) (A :: Γ)

-- `⊢C[Δ, H] γ ⦂ Γ`: each term of `γ` has the matching type in `Γ`; `⊢C{ε}` takes `H`,
-- `Δ` from `ε`.
notation:50 (name := subs_type_notation) " ⊢C[" Δ ", " H "] " γ:60 " ⦂ " Γ:60 => SubsType H Δ γ Γ
notation:50 (name := subs_type_env_notation) " ⊢C{" ε "} " γ:60 " ⦂ " Γ:60 => SubsType (Heap.type (Env.now ε)) (Env.chans ε) γ Γ



--------------------------------
-- Lemmas about substitutions --
--------------------------------

lemma Subs.empty {t : Term} : t.subs [] i = t := by
  revert i
  induction t <;> intro i <;> try simp <;> try grind

-- Pushing a substitution under `nlam`'s `k` lambdas raises the offset by `k`.
lemma Term.subs_nlam {t s} : ∀ {k m},
    (Term.nlam k t).subs s m = Term.nlam k (t.subs s (m + k)) := by
  intro k
  induction k with
  | zero => intro m; simp only [Term.nlam, Nat.add_zero]
  | succ k ih =>
      intro m
      simp only [Term.nlam, Term.subs]
      rw [ih, show m + 1 + k = m + (k + 1) from by omega]


-------------
-- Scoping --
-------------

/-- `t.ClosedAt n` states that all free variables of `t` are smaller
than `n`. -/
def Term.ClosedAt (n : Nat) : Term → Prop
  | var x => x < n
  | unit | never | newchan _ | chan _ | loc _ => True
  | in1 t | in2 t | pr1 t | pr2 t | delay t | wait t | watch t | head t | tail t | cons _ t =>
    t.ClosedAt n
  | pair s t | app s t | select s t | appE s t | appA s t | sig _ s t =>
    s.ClosedAt n ∧ t.ClosedAt n
  | case t t₁ t₂ => t.ClosedAt n ∧ t₁.ClosedAt (n + 1) ∧ t₂.ClosedAt (n + 1)
  | recur _ _ s t => s.ClosedAt (n + 1) ∧ t.ClosedAt n
  | lam t | fix t => t.ClosedAt (n + 1)

abbrev Term.Closed (t : Term) : Prop := t.ClosedAt 0

lemma Term.ClosedAt.mono {t : Term} : ∀ {n m}, t.ClosedAt n → n ≤ m → t.ClosedAt m := by
  induction t <;> intro n m C h <;>
    simp only [Term.ClosedAt] at * <;> (try casesm* _ ∧ _) <;>
    (repeat' apply And.intro) <;>
    first | trivial | omega | (apply_assumption <;> first | assumption | omega)

/-- Substituting at the index bounding the free variables has no effect. -/
theorem Term.subs_closedAt {t : Term} : ∀ {i γ}, t.ClosedAt i → t.subs γ i = t := by
  induction t <;> intro i γ C <;> simp_all [Term.ClosedAt, Term.subs]

theorem Term.ClosedAt.subs_eq {t : Term} (C : t.ClosedAt n) (h : n ≤ i) : t.subs γ i = t :=
  Term.subs_closedAt (C.mono h)

lemma Term.Closed.subs {t : Term} : t.Closed → t.subs γ i = t :=
  fun C => C.subs_eq (Nat.zero_le i)

/-- Substituting closed terms for all free variables at or above `i`
yields a term whose free variables are below `i`. -/
theorem Term.ClosedAt.subs {t : Term} {γ : List Term} (hγ : ∀ v ∈ γ, v.Closed) :
    ∀ {i}, t.ClosedAt (i + γ.length) → (t.subs γ i).ClosedAt i := by
  induction t <;> intro i C <;>
    simp only [Term.ClosedAt, Term.subs] at * <;> (try casesm* _ ∧ _) <;>
    (try (repeat' apply And.intro)) <;>
    try (first
      | trivial
      | (apply_assumption <;> first
          | assumption
          | (rw [show i + 1 + γ.length = i + γ.length + 1 by omega]; assumption)))
  case var x =>
    split
    · simpa [Term.ClosedAt]
    · split
      · exact ((hγ _ (List.getElem_mem (by simpa using ‹_›))).mono (Nat.zero_le i))
      · simp only [Term.ClosedAt]; omega

/-- Structural closedness is equivalent to substitution invariance. -/
theorem Term.closedAt_iff {t : Term} : ∀ {n}, t.ClosedAt n ↔ ∀ γ, t.subs γ n = t := by
  intro n
  constructor
  · intro C γ; exact Term.subs_closedAt C
  · intro h
    induction t generalizing n <;>
      simp only [Term.ClosedAt] <;>
      (try (repeat' apply And.intro)) <;>
      try (apply_assumption; intro γ; have := h γ; simp only [Term.subs] at this; grind)
    case var x =>
      by_contra hx
      have := h (List.replicate (x - n + 1) Term.unit)
      simp only [Term.subs, dite_eq_right hx,
        dite_eq_left (show x - n < (List.replicate (x - n + 1) Term.unit).length by simp)] at this
      simp [List.get_eq_getElem] at this

/-- A term that is invariant under all substitutions is closed. -/
lemma Term.Closed.of_subs {t : Term} : (∀ γ k, t.subs γ k = t) → t.Closed :=
  fun h => Term.closedAt_iff.mpr (fun γ => h γ 0)

/-- Well-typed terms are closed at the length of their context. -/
lemma HasType.closedAt : HasType H Δ Γ t A → t.ClosedAt Γ.length := by
  intro T
  induction T <;> simp_all [Term.ClosedAt]
  case var L => exact (List.getElem?_eq_some_iff.mp L).1

/-- Substitution composes: substituting the closed terms `γ` above
`j + |δ|` and then `δ` at `j` is the same as substituting `δ ++ γ` at `j`. -/
theorem Term.subs_append_closed {t : Term} {γ : List Term} (hγ : ∀ v ∈ γ, v.Closed) :
    ∀ {δ : List Term} {j}, (t.subs γ (j + δ.length)).subs δ j = t.subs (δ ++ γ) j := by
  induction t <;> intro δ j <;> simp only [Term.subs] <;>
    (try simp only [show j + δ.length + 1 = j + 1 + δ.length by omega]) <;> try grind
  case var x =>
    by_cases h₁ : x < j
    · simp [h₁, show x < j + δ.length by omega]
    by_cases h₂ : x < j + δ.length
    · simp [h₁, h₂, show x - j < δ.length by omega, List.getElem_append_left]; omega
    by_cases h₃ : x - (j + δ.length) < γ.length
    · have hmem : γ[x - (j + δ.length)] ∈ γ := List.getElem_mem h₃
      simp only [h₂, h₃, dite_eq_left, dite_eq_right, not_false_eq_true, List.get_eq_getElem,
        (hγ _ hmem).subs]
      simp only [h₁, dite_eq_right, not_false_eq_true, List.length_append,
        show x - j < δ.length + γ.length by omega, dite_eq_left]
      rw [List.getElem_append_right (by omega)]
      congr 1; omega
    · simp [h₁, h₂, h₃, show ¬ x - j < δ.length by omega,
        show ¬ x - j < δ.length + γ.length by omega]

/-- `Term.subs_append_closed` for a single term `s`. -/
theorem Term.subs_subs_closed {t s : Term} {γ : List Term} (hγ : ∀ v ∈ γ, v.Closed) :
    (t.subs γ (i + 1)).subs [s] i = t.subs (s :: γ) i :=
  Term.subs_append_closed hγ (δ := [s])

/-- Substituting above `k` replaces the variable `k + i` by the `i`-th
term. -/
lemma Term.subs_var_add {γ : List Term} {k i : Nat} {u : Term} (h : γ[i]? = some u) :
    (Term.var (k + i)).subs γ k = u := by
  have hi : i < γ.length := (List.getElem?_eq_some_iff.mp h).1
  have hu : γ[i] = u := (List.getElem?_eq_some_iff.mp h).2
  simp only [Term.subs, dite_eq_right (show ¬ k + i < k by omega),
    dite_eq_left (show k + i - k < γ.length by omega), List.get_eq_getElem]
  rw [← hu]
  congr 1
  omega

/-- Substituting closed terms at index `0` looks the value of a variable
up in the substitution. -/
lemma Term.subs_var_zero {γ : List Term} {k t} (h : γ[k]? = some t) :
    (Term.var k).subs γ 0 = t := by
  simpa using Term.subs_var_add (k := 0) h

@[simp] lemma Term.closedAt_nlam {t : Term} :
    ∀ {k i}, (Term.nlam k t).ClosedAt i ↔ t.ClosedAt (i + k) := by
  intro k
  induction k with
  | zero => intro i; simp [Term.nlam]
  | succ k ih =>
    intro i
    rw [Term.nlam,
      show Term.ClosedAt i (Term.lam (Term.nlam k t)) = (Term.nlam k t).ClosedAt (i + 1) from rfl,
      ih, show i + 1 + k = i + (k + 1) by omega]

lemma Term.ClosedAt.apps : ∀ {as : List Term} {f : Term} {i},
    f.ClosedAt i → (∀ a ∈ as, a.ClosedAt i) → (Term.apps f as).ClosedAt i := by
  intro as
  induction as with
  | nil => intro f i hf _; exact hf
  | cons a as ih =>
    intro f i hf ha
    exact ih (show (Term.app f a).ClosedAt i from ⟨hf, ha a (by simp)⟩)
      (fun a' ha' => ha a' (by simp [ha']))

/-- `fmap A Ss Cs` is closed: it refers only to the variables its own
`λ`s bind. -/
lemma Term.fmap_closedAt : ∀ {A : Typ} {Ss Cs : List Typ}, (Term.fmap A Ss Cs).Closed := by
  have hfns : ∀ {m n : Nat} (f : Nat → Nat), (∀ i < m, f i < n) →
      ∀ a ∈ (List.range m).map (fun i => Term.var (f i)), a.ClosedAt n := by
    intro m n f hf a ha
    simp only [List.mem_map, List.mem_range] at ha
    obtain ⟨i, hi, rfl⟩ := ha
    exact hf i hi
  have hsmap : ∀ {B : Typ} {n}, (Term.smap B).ClosedAt n := by
    intro B n; simp only [Term.smap, Term.ClosedAt]; omega
  intro A
  induction A with
  | unit | delayA _ _ | delayE _ _ | chan _ _ =>
      intro Ss Cs; rw [Term.fmap.eq_def]
      simp only [Term.Closed, Term.closedAt_nlam]; split <;> simp [Term.ClosedAt]
  | var i =>
      intro Ss Cs; rw [Term.fmap_var]
      simp only [Term.Closed, Term.closedAt_nlam]; split <;> (simp [Term.ClosedAt]; try omega)
  | prod A1 A2 ih1 ih2 =>
      intro Ss Cs; rw [Term.fmap.eq_def]
      simp only [Term.Closed, Term.closedAt_nlam]
      split
      · simp [Term.ClosedAt]
      · simp only [Term.ClosedAt]
        exact ⟨⟨Term.ClosedAt.apps (ih1.mono (Nat.zero_le _)) (hfns _ fun i hi => by omega),
            by omega⟩,
          ⟨Term.ClosedAt.apps (ih2.mono (Nat.zero_le _)) (hfns _ fun i hi => by omega), by omega⟩⟩
  | sum A1 A2 ih1 ih2 =>
      intro Ss Cs; rw [Term.fmap.eq_def]
      simp only [Term.Closed, Term.closedAt_nlam]
      split
      · simp [Term.ClosedAt]
      · simp only [Term.ClosedAt]
        exact ⟨by omega,
          ⟨Term.ClosedAt.apps (ih1.mono (Nat.zero_le _)) (hfns _ fun i hi => by omega), by omega⟩,
          ⟨Term.ClosedAt.apps (ih2.mono (Nat.zero_le _)) (hfns _ fun i hi => by omega), by omega⟩⟩
  | arr A1 A2 _ ih2 =>
      intro Ss Cs; rw [Term.fmap.eq_def]
      simp only [Term.Closed, Term.closedAt_nlam]
      split
      · simp [Term.ClosedAt]
      · simp only [Term.ClosedAt]
        exact ⟨Term.ClosedAt.apps (ih2.mono (Nat.zero_le _)) (hfns _ fun i hi => by omega),
          by omega, by omega⟩
  | sig A' ih =>
      intro Ss Cs; rw [Term.fmap.eq_def]
      simp only [Term.Closed, Term.closedAt_nlam]
      split
      · simp [Term.ClosedAt]
      · simp only [Term.ClosedAt]
        exact ⟨⟨hsmap, Term.ClosedAt.apps (ih.mono (Nat.zero_le _)) (hfns _ fun i hi => by omega)⟩,
          by omega⟩
  | mu A' ih =>
      intro Ss Cs; rw [Term.fmap.eq_def]
      simp only [Term.Closed, Term.closedAt_nlam]
      split
      · simp [Term.ClosedAt]
      · simp only [Term.ClosedAt]
        refine ⟨⟨Term.ClosedAt.apps (ih.mono (Nat.zero_le _)) ?_, by omega⟩, by omega⟩
        intro a ha
        simp only [List.mem_cons] at ha
        rcases ha with rfl | ha
        · simp [Term.ClosedAt]
        · exact hfns _ (fun i hi => by omega) a ha

/-- Substitution distributes over the `⊛`-fold of the `delay` translation. -/
lemma Term.subs_foldl_appA {γ : List Term} {ρ : Nat → Nat} {i} :
    ∀ (zs : List Nat) (f : Term),
      (zs.foldl (fun f z => Term.appA f (.var (ρ z))) f).subs γ i =
        zs.foldl (fun f z => Term.appA f ((Term.var (ρ z)).subs γ i)) (f.subs γ i) := by
  intro zs
  induction zs with
  | nil => intro f; rfl
  | cons z zs ih => intro f; simpa [Term.subs] using ih (Term.appA f (.var (ρ z)))

lemma HasType.closed' :  Γ ⊢[Δ, H] t ⦂ A → i ≥ Γ.length → t.subs γ i = t :=
  fun T h => Term.subs_closedAt (T.closedAt.mono h)

lemma HasType.closed :  ⊢[Δ, H] t ⦂ A → t.subs γ i = t :=
  fun T => T.closed' (Nat.zero_le _)


@[simp]
lemma Term.fmap₁_subs : (Term.fmap₁ A B C).subs s n = Term.fmap₁ A B C :=
  Term.fmap_closedAt.subs

@[simp]
lemma Term.smap_subs : (Term.smap B).subs s n = Term.smap B := by
  have h0 : 0 < n + 3 := by omega
  have h1 : 1 < n + 3 := by omega
  have h2 : 2 < n + 3 := by omega
  simp [Term.smap, h0, h1, h2]

------------------------------------------
-- Lemmas about typing of substitutions --
------------------------------------------


lemma SubsType.HasType {t} {γ : List Term} {Γ} {i : Nat}   :
  ⊢C[Δ, H] γ ⦂ Γ → t ∈ γ[i]? → ∃ A : Typ , A ∈ Γ[i]? /\ ⊢[Δ, H] t ⦂ A := by
  intros G L
  revert i
  induction G <;> intro i L
  case nil => simp at *
  case cons IH =>
    cases i
    case zero => simp at L;grind
    case succ => simp at *; apply IH L;

lemma SubsType.HasType' {t} {γ : List Term} {Γ} {i : Nat} :
  ⊢C[Δ, H] γ ⦂ Γ → t ∈ γ[i]? → A ∈ Γ[i]? →  ⊢[Δ, H] t ⦂ A := by
  intros G L L'
  apply SubsType.HasType G at L
  rcases L with ⟨A, E, T⟩
  rw [E] at L'
  cases L'
  assumption


lemma SubsType.length : ⊢C[Δ, H] γ ⦂ Γ → γ.length = Γ.length := by
  intros G
  induction G <;> simp
  assumption




-- The terms of a well-typed substitution are closed.
lemma SubsType.closed_mem {γ : List Term} : ⊢C[Δ, H] γ ⦂ Γ → ∀ v ∈ γ, v.Closed := by
  intro T
  induction T with
  | nil => simp
  | cons Tt _ ih =>
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact Tt.closedAt
    · exact ih v hv

/-
Lemma for combining two substitutions
-/

lemma Term.subs_subs {t : Term} : ⊢C[Δ, H] γ ⦂ Γ → (t.subs γ i.succ).subs [s] i = t.subs (s::γ) i :=
  fun T => Term.subs_subs_closed T.closed_mem

lemma Term.subs_one_append {f : Term} :
    (∀ s k, f.subs s k = f) →
    ∀ {t : Term} {δ : List Term} {j},
    (t.subs [f] (j + δ.length)).subs δ j = t.subs (δ ++ [f]) j :=
  fun hf => Term.subs_append_closed (by simpa using Term.Closed.of_subs hf)

-- Substitution distributes over the N-ary application `apps f as`.
lemma Term.subs_apps {f as σ n} :
    (Term.apps f as).subs σ n = Term.apps (f.subs σ n) (as.map (·.subs σ n)) := by
  induction as generalizing f with
  | nil => rfl
  | cons a as ih => simp only [Term.apps, List.map_cons, ih, Term.subs]

@[simp high] lemma Term.subs_var0 {a σ'} : (Term.var 0).subs (a :: σ') 0 = a := by
  simp [Term.subs]

@[simp high] lemma Term.subs_var_lt {i m σ} :
    i < m → (Term.var i).subs σ m = Term.var i := by intro h; simp [Term.subs, h]

-- `fmap A Ss Cs` is closed, so its term substitution is the identity.
lemma Term.fmap_subs {A : Typ} {Ss Cs : List Typ} {s n} :
    (Term.fmap A Ss Cs).subs s n = Term.fmap A Ss Cs :=
  Term.fmap_closedAt.subs

-- The lookup performed by the `nlam_funcsTo` substitution on the `fmap`
-- function arguments: `var (m - i)` resolves to the `i`-th function value.
private lemma Term.sigma_lookup {m} (xt : Term) {fv : List MVal} (h : fv.length = m)
    {i} (hi : i < m) :
    (xt :: fv.reverse.map Subtype.val)[m - i]? = some (fv[i]'(by omega)).val := by
  have hmi : m - i = (m - i - 1) + 1 := by omega
  rw [hmi, List.getElem?_cons_succ, List.getElem?_map,
      List.getElem?_reverse (by rw [h]; omega)]
  have hidx : fv.length - 1 - (m - i - 1) = i := by omega
  rw [hidx, List.getElem?_eq_getElem (show i < fv.length by omega)]; rfl

-- A single `fmap` function argument `var (m - i)` (offset 0) resolves to the `i`-th value.
lemma Term.subs_var_fns0 {m i xt} {fv : List MVal} (h : fv.length = m) (hi : i < m) :
    (Term.var (m - i)).subs (xt :: fv.reverse.map Subtype.val) 0 = (fv[i]'(by omega)).val := by
  have e2 : m - i < (xt :: fv.reverse.map Subtype.val).length := by
    simp only [List.length_cons, List.length_map, List.length_reverse, h]; omega
  simp only [Term.subs, Nat.sub_zero, dite_eq_right (show ¬ (m - i < 0) from by omega), dite_eq_left e2]
  have hlk := Term.sigma_lookup xt h hi
  rw [List.getElem?_eq_getElem e2] at hlk
  simp only [Option.some.injEq] at hlk
  rw [List.get_eq_getElem]; exact hlk

-- The `fmap` function arguments `[var m, …, var 1]` (offset 0) become the function values.
lemma Term.fmap_fns_subs0 {m xt} {fv : List MVal} :
    fv.length = m →
    ((List.range m).map (fun j => Term.var (m - j))).map (·.subs (xt :: fv.reverse.map Subtype.val) 0)
      = fv.map Subtype.val := by
  intro h
  apply List.ext_getElem
  · simp [h]
  · intro i h1 _
    have hi : i < m := by simp only [List.length_map, List.length_range] at h1; exact h1
    rw [List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_map]
    exact Term.subs_var_fns0 h hi

-- The same at offset 1 (`[var (m+1), …, var 2]`, under one binder).
lemma Term.fmap_fns_subs1 {m xt} {fv : List MVal} :
    fv.length = m →
    ((List.range m).map (fun j => Term.var (m + 1 - j))).map (·.subs (xt :: fv.reverse.map Subtype.val) 1)
      = fv.map Subtype.val := by
  intro h
  apply List.ext_getElem
  · simp [h]
  · intro i h1 _
    have hi : i < m := by simp only [List.length_map, List.length_range] at h1; exact h1
    rw [List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_map]
    have e2 : m - i < (xt :: fv.reverse.map Subtype.val).length := by
      simp only [List.length_cons, List.length_map, List.length_reverse, h]; omega
    simp only [Term.subs, dite_eq_right (show ¬ (m + 1 - i < 1) from by omega),
      show m + 1 - i - 1 = m - i from by omega, dite_eq_left e2, List.get_eq_getElem]
    have hlk := Term.sigma_lookup xt h hi
    rw [List.getElem?_eq_getElem e2] at hlk
    simp only [Option.some.injEq] at hlk
    exact hlk


---------------------------------------------------
-- Typing judgement is closed under substitution --
---------------------------------------------------





lemma HasType.subs  :
  ⊢C[Δ, H] γ ⦂ Γ' →
  (T : Γ ++ Γ' ⊢[Δ, H] t ⦂ A) → Γ ⊢[Δ, H] t.subs γ Γ.length ⦂  A  := by
  intros G T
  revert A Γ
  induction t <;> intros Γ A T <;> simp <;> try {cases T; constructor <;> grind}
  case app IH1 IH2 | appA IH1 IH2 =>
    cases T; constructor; apply IH1; assumption; apply IH2;assumption
  case appE IH1 IH2 =>
    cases T; constructor; apply IH1; assumption; apply IH2;assumption
  case pr1 IH1 | pr2 IH1 => cases T; constructor; apply IH1; assumption
  case case IH1 IH2 IH3 =>
    cases T with | case W1 W2 T1 T2 T3 =>
    exact HasType.case W1 W2 (IH1 T1) (IH2 T2) (IH3 T3)
  case var =>
    cases T with | var T
    split
    . constructor; rwa [List.getElem?_append_left ‹_›] at T
    . split
      . apply HasType.weaken_closed; apply SubsType.HasType' G; rw[getElem?_pos];rfl
        rwa [List.getElem?_append_right (by omega)] at T
      . constructor; apply SubsType.length at G; grind


lemma HasType.sub  :
  ⊢[Δ, H] s ⦂ B →
  [B] ⊢[Δ, H] t ⦂ A → ⊢[Δ, H] t.sub s ⦂ A  := by
    intros T1 T2
    apply T2.subs
    solve_by_elim

lemma HasType.subs_top  :
  ⊢C[Δ, H] γ ⦂ Γ →
  Γ ⊢[Δ, H] t ⦂ A → ⊢[Δ, H] t.subs γ 0 ⦂  A  := by
    intros G T
    apply HasType.subs ; assumption; simp; assumption

---------------------------
-- location substitution --
---------------------------

def Term.locSigSub (t : Term) (l : Loc) (A : Typ) (hd tl : Term) : Term :=
  match t with
  | tail (loc l') => if l' = l then tl else tail (loc l')
  | unit => unit
  | pair t1 t2 => pair (t1.locSigSub l A hd tl) (t2.locSigSub l A hd tl)
  | in1 t' => in1 (t'.locSigSub l A hd tl)
  | in2 t' => in2 (t'.locSigSub l A hd tl)
  | lam u => lam (u.locSigSub l A hd tl)
  | app t1 t2 => app (t1.locSigSub l A hd tl) (t2.locSigSub l A hd tl)
  | case t1 t2 t3 => case (t1.locSigSub l A hd tl) (t2.locSigSub l A hd tl) (t3.locSigSub l A hd tl)
  | pr1 t' => pr1 (t'.locSigSub l A hd tl)
  | pr2 t' => pr2 (t'.locSigSub l A hd tl)
  | delay t' => delay (t'.locSigSub l A hd tl)
  | never => never
  | wait t' => wait (t'.locSigSub l A hd tl)
  | watch t' => watch (t'.locSigSub l A hd tl)
  | newchan A' => newchan A'
  | chan κ => chan κ
  | select t1 t2 => select (t1.locSigSub l A hd tl) (t2.locSigSub l A hd tl)
  | appE t1 t2 => appE (t1.locSigSub l A hd tl) (t2.locSigSub l A hd tl)
  | appA t1 t2 => appA (t1.locSigSub l A hd tl) (t2.locSigSub l A hd tl)
  | head t' => head (t'.locSigSub l A hd tl)
  | tail t' => tail (t'.locSigSub l A hd tl)
  | sig A' t1 t2 => sig A' (t1.locSigSub l A hd tl) (t2.locSigSub l A hd tl)
  | cons A' t' => cons A' (t'.locSigSub l A hd tl)
  | recur F B t1 t2 => recur F B (t1.locSigSub l A hd tl) (t2.locSigSub l A hd tl)
  | var x => var x
  | loc l' => if l' = l then sig A hd tl else loc l'
  | fix u => fix (u.locSigSub l A hd tl)

@[simp] lemma Term.locSigSub_loc {l' l A hd tl} :
    (Term.loc l').locSigSub l A hd tl = if l' = l then Term.sig A hd tl else Term.loc l' := rfl

@[simp] lemma Term.locSigSub_tail_loc {l' l A hd tl} :
    (Term.tail (Term.loc l')).locSigSub l A hd tl
      = if l' = l then tl else Term.tail (Term.loc l') := rfl

lemma HasType.locSigSub :
    Γ ⊢[Δ, ⟪ ⟨ l , A ⟩  :: H , N ⟫] t ⦂ B →
    ⊢[Δ, ⟪ H , N' ⟫] hd ⦂ A →
    ⊢[Δ, ⟪ H , N' ⟫] tl ⦂ Ⓔ (Typ.sig A) →
    Γ ⊢[Δ, ⟪ H , N' ⟫] t.locSigSub l A hd tl ⦂ B := by
  generalize M : ⟪ ⟨ l , A ⟩  :: H , N ⟫ = H'
  intros Tt Thd Ttl
  induction Tt <;> try solve_by_elim
  case loc l' A' Γ' E =>
    subst M
    simp only [Term.locSigSub_loc]
    by_cases h : l' = l
    · simp only [ite_eq_left h]
      rw [h] at E
      simp only [AList.lookup, List.dlookup_cons_eq, Option.mem_def] at E
      obtain rfl := Option.some.inj E
      exact (HasType.sig Thd Ttl).weaken_closed
    · simp only [ite_eq_right h]
      apply HasType.loc
      simp [AList.lookup, h] at E ⊢
      exact E
  case tail t' C T' IH =>
    subst M
    cases t'
    case loc l' =>
      simp only [Term.locSigSub_tail_loc]
      cases T' with | loc E =>
      by_cases h : l' = l
      · simp only [ite_eq_left h]
        rw [h] at E
        simp only [AList.lookup, List.dlookup_cons_eq, Option.mem_def] at E
        obtain rfl := Option.some.inj E
        exact Ttl.weaken_closed
      · simp only [ite_eq_right h]
        apply HasType.tail; apply HasType.loc
        simp [AList.lookup, h] at E ⊢
        exact E
    all_goals (simp only [Term.locSigSub]; exact HasType.tail (by assumption))
  case case W1 W2 T1 T2 T3 IH1 IH2 IH3 =>
    subst M; simp only [Term.locSigSub]
    exact HasType.case ‹_› ‹_› IH1 IH2 IH3

def Term.heapSub (t : Term) (η : Heap) : Term  :=
  match η with
  | ⟨ [], _ ⟩ => t
  | ⟨ ⟨ l, ⟨ A , hd , a , tl⟩ ⟩ :: η', N ⟩
    => (t.locSigSub l A hd tl).heapSub ⟪ η', List.nodupKeys_of_nodupKeys_cons N ⟫

/-- `Term.heapSub` by structural recursion on the entries, for the kernel. -/
def locListSub (t : Term) : List (Σ _ : Loc, Sig) → Term
  | [] => t
  | e :: es => locListSub (t.locSigSub e.1 e.2.type e.2.head e.2.tail) es

lemma heapSub_eq_locListSub (t : Term) (η : Heap) : t.heapSub η = locListSub t η.entries := by
  obtain ⟨es, N⟩ := η
  induction es generalizing t with
  | nil => simp [Term.heapSub, locListSub]
  | cons e es ih =>
    obtain ⟨l, ⟨A, hd, b, tl⟩⟩ := e
    simp only [Term.heapSub, locListSub]
    exact ih _ _


lemma HasType.heapSub :
    ⊢[Δ, η.type] t ⦂ A →
    ⊢[Δ] η ⦂now →
    ⊢[Δ] t.heapSub η ⦂ A := by
  intros T H
  induction H generalizing t A
  case nil =>
    have hheap : t.heapSub (∅ : Heap) = t := by
      have h : (∅ : Heap) = ⟨[], by simp [List.NodupKeys]⟩ := AList.ext (by simp)
      rw [h]; exact Term.heapSub.eq_1 t _
    rw [Heap.type_empty] at T; rw [hheap]; exact T
  case cons η M hd_v A_tp tl_v l a N H_sub hd_T tl_T IH =>
    simp only [Term.heapSub]
    have heq : (⟨η, List.nodupKeys_of_nodupKeys_cons N⟩ : Heap) = ⟨η, M⟩ := AList.ext rfl
    rw [heq]
    apply IH
    exact HasType.locSigSub T hd_T tl_T

----------------------------------------------------------
-- Heap substitution turns a machine value into a value --
----------------------------------------------------------

-- `IsGValue` ('general' value) is the common closure of the machine
-- values `IsMValue` and the values `IsValue`
open Term in
inductive IsGValue : Term → Prop
| unit : IsGValue .unit
| loc : IsGValue (loc l)
| chan : IsGValue (chan κ)
| lam : IsGValue (lam t)
| in1 : IsGValue t → IsGValue (in1 t)
| in2 : IsGValue t → IsGValue (in2 t)
| pair : IsGValue s → IsGValue t → IsGValue (pair s t)
| wait : IsGValue (wait (chan κ))
| appE : IsGValue s → IsGValue t → IsGValue (appE s t)
| delay : IsGValue (delay t)
| never : IsGValue never
| tailLoc : IsGValue (tail (loc l))
| select : IsGValue s → IsGValue t → IsGValue (select s t)
| cons : IsGValue t → IsGValue (cons A t)
| watch : IsGValue t → IsGValue (watch t)
| sig : IsGValue v → IsGValue w → IsGValue (sig A v w)

-- Every machine value is a general value.
lemma IsMValue.gvalue : IsMValue t → IsGValue t := by
  intro h; induction h with
  | watch => exact IsGValue.watch IsGValue.loc
  | _ => constructor <;> assumption

-- Substituting the stored signal at `l` preserves general values.
lemma IsGValue.locSigSub (hhd : IsGValue hd) (htl : IsGValue tl) :
    IsGValue t → IsGValue (t.locSigSub l A hd tl) := by
  intro ht
  induction ht with
  | loc =>
      simp only [Term.locSigSub_loc]
      split
      · exact IsGValue.sig hhd htl
      · exact IsGValue.loc
  | tailLoc =>
      simp only [Term.locSigSub_tail_loc]
      split
      · exact htl
      · exact IsGValue.tailLoc
  | _ => simp only [Term.locSigSub]; constructor <;> assumption

-- A general value that type-checks against the empty heap type contains
-- no unresolved locations, hence is a real value.
lemma IsGValue.isValue_emptyH : IsGValue t → ⊢[Δ] t ⦂ A → IsValue t := by
  intro hg hT
  induction hg generalizing A with
  | loc => cases hT with | loc mem => simp [AList.lookup] at mem
  | tailLoc => cases hT with | tail hT' => cases hT' with | loc mem => simp [AList.lookup] at mem
  | unit => exact IsValue.unit
  | chan => exact IsValue.chan
  | lam => exact IsValue.lam
  | delay => exact IsValue.delay
  | never => exact IsValue.never
  | in1 _ ih => cases hT; exact IsValue.in1 (ih (by assumption))
  | in2 _ ih => cases hT; exact IsValue.in2 (ih (by assumption))
  | pair _ _ ih1 ih2 => cases hT; exact IsValue.pair (ih1 (by assumption)) (ih2 (by assumption))
  | wait => exact IsValue.wait
  | appE _ _ ih1 ih2 => cases hT; exact IsValue.appE (ih1 (by assumption)) (ih2 (by assumption))
  | select _ _ ih1 ih2 => cases hT; exact IsValue.select (ih1 (by assumption)) (ih2 (by assumption))
  | cons _ ih => cases hT; exact IsValue.cons (ih (by assumption))
  | watch _ ih => cases hT; exact IsValue.watch (ih (by assumption))
  | sig _ _ ih1 ih2 => cases hT; exact IsValue.sig (ih1 (by assumption)) (ih2 (by assumption))

-- Heap substitution turns a general value into a value.
lemma IsValue.heapSub :
    IsGValue t → ⊢[Δ, η.type] t ⦂ A → ⊢[Δ] η ⦂now → IsValue (t.heapSub η) := by
  intro hg T H
  induction H generalizing t A
  case nil =>
    have hheap : t.heapSub (∅ : Heap) = t := by
      have h : (∅ : Heap) = ⟨[], by simp [List.NodupKeys]⟩ := AList.ext (by simp)
      rw [h]; exact Term.heapSub.eq_1 t _
    rw [hheap]; rw [Heap.type_empty] at T
    exact hg.isValue_emptyH T
  case cons η M A l hd a tl N H_sub hd_T tl_T IH =>
    simp only [Term.heapSub]
    have heq : (⟨η, List.nodupKeys_of_nodupKeys_cons N⟩ : Heap) = ⟨η, M⟩ := AList.ext rfl
    rw [heq]
    apply IH
    · exact IsGValue.locSigSub hd.property.gvalue tl.property.gvalue hg
    · exact HasType.locSigSub T hd_T tl_T

--------------------------------------------
-- Term-level plumbing for the N-ary fmap --
--------------------------------------------

lemma Typ.funcsTo_substAll : ∀ {Ss Cs T D},
    (Typ.funcsTo Ss Cs T).substAll D
      = Typ.funcsTo (Ss.map (·.substAll D)) (Cs.map (·.substAll D)) (T.substAll D) := by
  intro Ss
  induction Ss with
  | nil => intro Cs T D; rfl
  | cons S Ss' ih =>
      intro Cs T D
      cases Cs with
      | nil => rfl
      | cons C Cs' => simp only [Typ.funcsTo, Typ.substAll, List.map_cons]; rw [ih]

-- `Term.nlam` is injective in its body argument.
lemma Term.nlam_inj : ∀ {m t t'}, Term.nlam m t = Term.nlam m t' → t = t' := by
  intro m
  induction m with
  | zero => intro t t' h; exact h
  | succ k ih => intro t t' h; exact ih (Term.lam.inj h)

lemma Term.nlam_lam_inj {m a b} :
    Term.nlam m (Term.lam a) = Term.nlam m (Term.lam b) → a = b :=
  fun h => Term.lam.inj (Term.nlam_inj h)

-- `Term.fmap A Ss Cs` is `nlam`-headed. (`isDefEq` will not unfold it at an abstract
-- `A`; the equational lemma does.)
lemma Term.fmap_nlam (A : Typ) (Ss Cs : List Typ) :
    ∃ b, Term.fmap A Ss Cs = Term.nlam Cs.length (Term.lam b) := by
  unfold Term.fmap; exact ⟨_, rfl⟩

-- At a closed type the body of `fmap` is the variable.
lemma Term.fmap_closed_body {A : Typ} {Ss Cs : List Typ} {body : Term} (h : A.Closed)
    (hb : Term.fmap A Ss Cs = Term.nlam Cs.length (Term.lam body)) : body = Term.var 0 :=
  Term.nlam_lam_inj (hb.symm.trans (Term.fmap_closed h Ss Cs))

-- Inversion of `HasType.nlam_funcsTo`: the body is typed in the peeled context.
lemma HasType.nlam_funcsTo_inv {H Δ} :
    ∀ {Ss Cs : List Typ} {body Sx Tx Γ},
    Ss.length = Cs.length →
    Γ ⊢[Δ, H] Term.nlam Cs.length (Term.lam body) ⦂ Typ.funcsTo Ss Cs (Sx ⟶ Tx) →
    (Sx :: (List.zipWith (fun S C => S ⟶ C) Ss Cs).reverse ++ Γ) ⊢[Δ, H] body ⦂ Tx := by
  intro Ss
  induction Ss with
  | nil =>
      intro Cs body Sx Tx Γ hlen hb
      cases Cs with
      | nil =>
          simp only [Typ.funcsTo] at hb
          cases hb with | lam _ hb => simpa using hb
      | cons => simp at hlen
  | cons S Ss' ih =>
      intro Cs body Sx Tx Γ hlen hb
      cases Cs with
      | nil => simp at hlen
      | cons C Cs' =>
          simp only [Typ.funcsTo] at hb
          cases hb with | lam _ hb =>
          have := ih (by simpa using hlen) hb
          simpa [List.zipWith_cons_cons, List.reverse_cons, List.append_assoc] using this

-- Append an element to the end of a `SubsType`.
lemma SubsType.snoc {H Δ} {γ : List Term} {Γ t A} :
    ⊢C[Δ, H] γ ⦂ Γ → (⊢[Δ, H] t ⦂ A) → ⊢C[Δ, H] (γ ++ [t]) ⦂ (Γ ++ [A]) := by
  intro G hT
  induction G with
  | nil => exact SubsType.cons hT SubsType.nil
  | cons hh _ ih => exact SubsType.cons hh ih

lemma SubsType.append {Δ H} {γ γ' : List Term} {Γ Γ' : Ctx} :
    (⊢C[Δ, H] γ ⦂ Γ) → (⊢C[Δ, H] γ' ⦂ Γ') → ⊢C[Δ, H] (γ ++ γ') ⦂ (Γ ++ Γ') := by
  intro G G'
  induction G with
  | nil => exact G'
  | cons T _ ih => exact .cons T ih



/-- A typed substitution is typed with more locations and channels. -/
lemma SubsType.le {Δ Δ' H H' γ Γ} (G : ⊢C[Δ, H] γ ⦂ Γ) (hH : H.le H') (hΔ : Δ.le Δ') :
    ⊢C[Δ', H'] γ ⦂ Γ := by
  induction G with
  | nil => exact .nil
  | cons T _ ih => exact .cons (T.le hH hΔ) ih

-- The reversed `fmap` function values form a substitution for the reversed `funcsTo` context.
lemma SubsType.of_fns {H Δ} :
    ∀ {Ss Cs : List Typ} {fns : List MVal},
    Ss.length = Cs.length → fns.length = Cs.length →
    (∀ i (hiS : i < Ss.length) (hiC : i < Cs.length) (hif : i < fns.length),
        (⊢[Δ, H] (fns[i]'hif).val ⦂ Ss[i]'hiS ⟶ Cs[i]'hiC)) →
    ⊢C[Δ, H] (fns.reverse.map Subtype.val) ⦂ (List.zipWith (fun S C => S ⟶ C) Ss Cs).reverse := by
  intro Ss
  induction Ss with
  | nil =>
      intro Cs fns hlen hflen _
      cases Cs with
      | nil => cases fns with
        | nil => exact SubsType.nil
        | cons => simp at hflen
      | cons => simp at hlen
  | cons S Ss' ih =>
      intro Cs fns hlen hflen hg
      cases Cs with
      | nil => simp at hlen
      | cons C Cs' =>
          cases fns with
          | nil => simp at hflen
          | cons f fns' =>
              simp only [List.zipWith_cons_cons, List.reverse_cons, List.map_append, List.map_cons,
                List.map_nil]
              refine SubsType.snoc (ih (by simpa using hlen) (by simpa using hflen) ?_) ?_
              · intro i hiS hiC hif
                have := hg (i + 1) (by simp only [List.length_cons]; omega)
                  (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega)
                simpa using this
              · have := hg 0 (by simp) (by simp) (by simp); simpa using this

-- `fmap A Ss Cs` with its function arguments `fns` supplied, as a typed `λ`.
lemma HasType.fmap_value_typed {H Δ} {A : Typ} {Ss Cs : List Typ}
    {fns : List MVal} {body} :
    A.Wf Cs.length → Ss.length = Cs.length →
    (∀ S ∈ Ss, S.Closed) → (∀ C ∈ Cs, C.Closed) →
    Term.fmap A Ss Cs = Term.nlam Cs.length (Term.lam body) →
    fns.length = Cs.length →
    (∀ i (hiS : i < Ss.length) (hiC : i < Cs.length) (hif : i < fns.length),
        (⊢[Δ, H] (fns[i]'hif).val ⦂ Ss[i]'hiS ⟶ Cs[i]'hiC)) →
    (⊢[Δ, H] Term.lam (body.subs (fns.reverse.map Subtype.val) 1) ⦂
      (A.substAll Ss ⟶ A.substAll Cs)) := by
  intro hWf hSlen hSc hCc hbody hflen hfns
  have Tg : (⊢[Δ, H] Term.fmap A Ss Cs ⦂
      Typ.funcsTo Ss Cs (A.substAll Ss ⟶ A.substAll Cs)) := HasType.fmap hWf hSlen hSc hCc
  rw [hbody] at Tg
  have Tbody := HasType.nlam_funcsTo_inv hSlen Tg
  apply HasType.lam (Typ.substAll_Wf_closed (by rw [hSlen]; exact hWf) hSc)
  have := HasType.subs (Γ := [A.substAll Ss]) (SubsType.of_fns hSlen hflen hfns)
    (by simpa using Tbody)
  simpa using this
