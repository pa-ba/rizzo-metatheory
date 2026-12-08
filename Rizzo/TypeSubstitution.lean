import Rizzo.Types

/-!
Type operations: shifting, single and parallel substitution of type variables, the
body of a μ-type over closed types, the frozen functor of `fmap`, and value types.
-/

open Typ

-- `shift c A` increments the free type variables of `A` with index `≥ c`.
@[simp]
def Typ.shift (c : Nat) (A : Typ) : Typ :=
  match A with
  | 𝟭 => 𝟭
  | A1 ⨂ A2 => A1.shift c ⨂ A2.shift c
  | A1 ⨁ A2 => A1.shift c ⨁ A2.shift c
  | A1 ⟶ A2 => A1.shift c ⟶ A2.shift c
  | var i => if i < c then var i else var (i+1)
  | Ⓐ A' => Ⓐ (A'.shift c)
  | Ⓔ A' => Ⓔ (A'.shift c)
  | μ A' => μ (A'.shift (c+1))
  | sig A' => sig (A'.shift c)
  | chan A' => chan (A'.shift c)

-- `subAt k B A` substitutes `B` for `var k` in `A`, decrementing the variables above `k`.
@[simp]
def Typ.subAt (A : Typ) (k : Nat) (B : Typ) : Typ :=
  match A with
  | 𝟭 => 𝟭
  | A1 ⨂ A2 => A1.subAt k B ⨂ A2.subAt k B
  | A1 ⨁ A2 => A1.subAt k B ⨁ A2.subAt k B
  | A1 ⟶ A2 => A1.subAt k B ⟶ A2.subAt k B
  | var i => if i = k then B else if k < i then var (i-1) else var i
  | Ⓐ A' => Ⓐ (A'.subAt k B)
  | Ⓔ A' => Ⓔ (A'.subAt k B)
  | μ A' => μ (A'.subAt (k+1) (B.shift 0))
  | sig A' => sig (A'.subAt k B)
  | chan A' => chan (A'.subAt k B)

-- Instantiation of `var 0` (bound by the nearest enclosing `μ`).
@[simp]
def Typ.sub (A B : Typ) : Typ := A.subAt 0 B

-- Parallel substitution of `var 0, var 1, …` by `Cs`; variables beyond `Cs` stay.
def Typ.substAll (A : Typ) (Cs : List Typ) : Typ :=
  match A with
  | 𝟭 => 𝟭
  | A1 ⨂ A2 => A1.substAll Cs ⨂ A2.substAll Cs
  | A1 ⨁ A2 => A1.substAll Cs ⨁ A2.substAll Cs
  | A1 ⟶ A2 => A1.substAll Cs ⟶ A2.substAll Cs
  | var i => Cs.getD i (var i)
  | Ⓐ A' => Ⓐ (A'.substAll Cs)
  | Ⓔ A' => Ⓔ (A'.substAll Cs)
  | μ A' => μ (A'.substAll (α₀ :: Cs.map (Typ.shift 0)))
  | sig A' => sig (A'.substAll Cs)
  | chan A' => chan (A'.substAll Cs)

-- The iterated arrow `(S₀ ⟶ C₀) ⟶ … ⟶ (S_{m-1} ⟶ C_{m-1}) ⟶ T`.
def Typ.funcsTo : List Typ → List Typ → Typ → Typ
  | S :: Ss, C :: Cs, T => (S ⟶ C) ⟶ Typ.funcsTo Ss Cs T
  | _, _, T => T

-- `substAll` depends on `Cs` only through the first `n` entries (`A.Wf n`).
lemma Typ.substAll_eq : ∀ {A : Typ} {n Cs Cs'},
    A.Wf n → (∀ i, i < n → Cs[i]? = Cs'[i]?) → A.substAll Cs = A.substAll Cs' := by
  intro A n Cs Cs' W H
  have H0 {Cs Cs' : List Typ} : ∀ i, i < 0 → Cs[i]? = Cs'[i]? := fun i h => absurd h (Nat.not_lt_zero i)
  induction W generalizing Cs Cs' with
  | unit => rfl
  | prod _ _ ih1 ih2 | sum _ _ ih1 ih2 => simp only [Typ.substAll]; rw [ih1 H, ih2 H]
  | arr _ _ ih1 ih2 => simp only [Typ.substAll]; rw [ih1 H0, ih2 H]
  | var h => simp only [Typ.substAll, List.getD_eq_getElem?_getD]; rw [H _ h]
  | delayA _ ih | delayE _ ih | chan _ ih => simp only [Typ.substAll]; rw [ih H0]
  | sig _ ih => simp only [Typ.substAll]; rw [ih H]
  | mu _ ih =>
      simp only [Typ.substAll]
      rw [ih ?_]
      intro i hi
      cases i with
      | zero => rfl
      | succ j => simp only [List.getElem?_cons_succ, List.getElem?_map, H j (by omega)]

lemma Typ.var0_cons_rangeVar_shift (c : Nat) :
    α₀ :: ((List.range c).map Typ.var).map (Typ.shift 0) = (List.range (c+1)).map Typ.var := by
  simp [List.map_map, List.range_succ_eq_map, Function.comp, Typ.shift]

-- Substitution along an identity / empty list of types.
lemma Typ.substAll_rangeVar : ∀ {A : Typ} {n},
    A.substAll ((List.range n).map Typ.var) = A := by
  intro A
  induction A with
  | unit => intro n; rfl
  | prod _ _ ih1 ih2 | sum _ _ ih1 ih2 | arr _ _ ih1 ih2 => intro n; simp only [Typ.substAll]; rw [ih1, ih2]
  | var i =>
      intro n
      simp only [Typ.substAll]
      rcases Nat.lt_or_ge i n with h | h
      · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]; rfl
      · rw [List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_none (by simpa using h)]; rfl
  | delayA _ ih | delayE _ ih | chan _ ih | sig _ ih => intro n; simp only [Typ.substAll]; rw [ih]
  | mu A' ih =>
      intro n
      simp only [Typ.substAll]
      rw [Typ.var0_cons_rangeVar_shift, ih]

-- `substAll` is the identity when the list reproduces the variables it substitutes.
lemma Typ.substAll_id {A : Typ} {k Cs} (W : A.Wf k)
    (H : ∀ i, i < k → Cs[i]? = some (Typ.var i)) : A.substAll Cs = A :=
  (Typ.substAll_eq W (Cs' := (List.range k).map Typ.var) fun i hi => by
    rw [H i hi, List.getElem?_map, List.getElem?_range hi]; rfl).trans Typ.substAll_rangeVar

-- Substituting a variable that is out of scope is the identity.
lemma Typ.Wf.subAt_ge : ∀ {A : Typ} {n k B}, A.Wf n → n ≤ k → A.subAt k B = A := by
  intro A n k B W Le
  induction W generalizing k B with
  | var h => simp only [Typ.subAt]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  | _ => simp_all [Typ.subAt]

-- Likewise shifting above the scope is the identity.
lemma Typ.Wf.shift_ge : ∀ {A : Typ} {n c}, A.Wf n → n ≤ c → A.shift c = A := by
  intro A n c W Le
  induction W generalizing c <;> simp_all [Typ.shift]
  omega

-- Well-formedness as a Boolean test, which kernel reduction evaluates cheaply.
def Typ.wfB : Nat → Typ → Bool
  | _, .unit => true
  | n, .prod A B | n, .sum A B => A.wfB n && B.wfB n
  | n, .arr A B => A.wfB 0 && B.wfB n
  | n, .var i => decide (i < n)
  | _, .delayA A | _, .delayE A | _, .chan A => A.wfB 0
  | n, .mu A => A.wfB (n + 1)
  | n, .sig A => A.wfB n

lemma Typ.wfB_iff : ∀ {A : Typ} {n : Nat}, A.wfB n = true ↔ A.Wf n := by
  intro A
  induction A with
  | unit => intro n; exact ⟨fun _ => .unit, fun _ => rfl⟩
  | prod A B ihA ihB =>
      intro n; simp only [Typ.wfB, Bool.and_eq_true, ihA, ihB]
      exact ⟨fun h => .prod h.1 h.2, fun | .prod h₁ h₂ => ⟨h₁, h₂⟩⟩
  | sum A B ihA ihB =>
      intro n; simp only [Typ.wfB, Bool.and_eq_true, ihA, ihB]
      exact ⟨fun h => .sum h.1 h.2, fun | .sum h₁ h₂ => ⟨h₁, h₂⟩⟩
  | arr A B ihA ihB =>
      intro n; simp only [Typ.wfB, Bool.and_eq_true, ihA, ihB]
      exact ⟨fun h => .arr h.1 h.2, fun | .arr h₁ h₂ => ⟨h₁, h₂⟩⟩
  | var i =>
      intro n; simp only [Typ.wfB, decide_eq_true_eq]
      exact ⟨fun h => .var h, fun | .var h => h⟩
  | delayA A ih => intro n; simp only [Typ.wfB, ih]; exact ⟨.delayA, fun | .delayA h => h⟩
  | delayE A ih => intro n; simp only [Typ.wfB, ih]; exact ⟨.delayE, fun | .delayE h => h⟩
  | chan A ih => intro n; simp only [Typ.wfB, ih]; exact ⟨.chan, fun | .chan h => h⟩
  | mu A ih => intro n; simp only [Typ.wfB, ih]; exact ⟨.mu, fun | .mu h => h⟩
  | sig A ih => intro n; simp only [Typ.wfB, ih]; exact ⟨.sig, fun | .sig h => h⟩

lemma Typ.wfB_eq_false_iff {A : Typ} {n : Nat} : A.wfB n = false ↔ ¬ A.Wf n := by
  rw [← Typ.wfB_iff]; simp

lemma Typ.sub_closed {A : Typ} : A.Closed → A.sub B = A := fun W => W.subAt_ge (Nat.zero_le _)

lemma Typ.substAll_closed {A : Typ} (W : A.Closed) (Cs : List Typ) : A.substAll Cs = A :=
  Typ.substAll_id W (fun i h => (Nat.not_lt_zero i h).elim)

lemma Typ.shift_closed {A : Typ} : A.Closed → A.shift c = A := fun W => W.shift_ge (Nat.zero_le _)

lemma Typ.subAt_closed {A B : Typ} {k} : A.Closed → A.subAt k B = A :=
  fun h => h.subAt_ge (Nat.zero_le _)

/-- A closed type shifted under a binder is still closed. -/
lemma Typ.Wf.shift_closed {A : Typ} {c : Nat} : A.Closed → (A.shift c).Closed :=
  fun h => by rw [Typ.shift_closed h]; exact h

-- Shifting preserves well-formedness (introducing one extra variable).
lemma Typ.Wf.shift : ∀ {A : Typ} {n c}, A.Wf n → c ≤ n → (A.shift c).Wf (n+1) := by
  intro A n c W Le
  induction W generalizing c with
  | unit => exact .unit
  | prod _ _ ih1 ih2 => exact .prod (ih1 Le) (ih2 Le)
  | sum _ _ ih1 ih2 => exact .sum (ih1 Le) (ih2 Le)
  | arr W1 _ _ ih2 => simp only [Typ.shift]; rw [W1.shift_ge (Nat.zero_le _)]; exact .arr W1 (ih2 Le)
  | var _ => simp only [Typ.shift]; split <;> exact .var (by omega)
  | delayA W _ | delayE W _ | chan W _ => simp only [Typ.shift]; rw [W.shift_ge (Nat.zero_le _)]; constructor; exact W
  | mu _ ih => exact .mu (ih (by omega))
  | sig _ ih => exact .sig (ih Le)

-- Substitution lemma

lemma Typ.Wf.subAt : ∀ {A : Typ} {n k} {B : Typ}, A.Wf (n+1) → k ≤ n → B.Wf n → (A.subAt k B).Wf n := by
  intro A
  induction A with
  | unit => intro n k B _ _ _; exact .unit
  | prod A1 A2 ih1 ih2 => intro n k B W Le WB; cases W; simp only [Typ.subAt]; exact .prod (ih1 ‹_› Le WB) (ih2 ‹_› Le WB)
  | sum A1 A2 ih1 ih2 => intro n k B W Le WB; cases W; simp only [Typ.subAt]; exact .sum (ih1 ‹_› Le WB) (ih2 ‹_› Le WB)
  | arr A1 A2 ih1 ih2 =>
      intro n k B W Le WB; cases W
      simp only [Typ.subAt]; rw [‹A1.Wf 0›.subAt_ge (Nat.zero_le _)]
      exact .arr ‹_› (ih2 ‹_› Le WB)
  | var i =>
      intro n k B W Le WB; cases W; rename_i h; simp only [Typ.subAt]
      by_cases hik : i = k
      · rw [ite_eq_left hik]; exact WB
      · rw [ite_eq_right hik]; by_cases hki : k < i <;> simp only [hki, ite_true, ite_false] <;> exact .var (by omega)
  | delayA A' _ | delayE A' _ | chan A' _ =>
      intro n k B W Le WB; cases W; simp only [Typ.subAt]; rw [‹A'.Wf 0›.subAt_ge (Nat.zero_le _)]; constructor; assumption
  | mu A' ih => intro n k B W Le WB; cases W; simp only [Typ.subAt]; exact .mu (ih ‹_› (by omega) (WB.shift (Nat.zero_le _)))
  | sig A' ih => intro n k B W Le WB; cases W; simp only [Typ.subAt]; exact .sig (ih ‹_› Le WB)


lemma Typ.Wf.sub {A B : Typ} : A.Wf (n+1) → B.Wf n → (A.sub B).Wf n :=
  fun WA WB => WA.subAt (Nat.zero_le _) WB

lemma Typ.substAll_Wf : ∀ {A : Typ} {k n Cs},
    A.Wf k → (∀ i, i < k → ∃ C, Cs[i]? = some C ∧ C.Wf n) → (A.substAll Cs).Wf n := by
  intro A k n Cs W H
  induction W generalizing n Cs with
  | unit => exact .unit
  | prod _ _ ih1 ih2 => exact .prod (ih1 H) (ih2 H)
  | sum _ _ ih1 ih2 => exact .sum (ih1 H) (ih2 H)
  | arr W1 _ _ ih2 => simp only [Typ.substAll]; rw [Typ.substAll_closed W1]; exact .arr W1 (ih2 H)
  | var h =>
      obtain ⟨C, hC, hWf⟩ := H _ h
      simp only [Typ.substAll]; rw [List.getD_eq_getElem?_getD, hC]; exact hWf
  | delayA W _ | delayE W _ | chan W _ =>
      simp only [Typ.substAll]; rw [Typ.substAll_closed W]; constructor; exact W
  | sig _ ih => exact .sig (ih H)
  | mu _ ih =>
      refine .mu (ih ?_)
      intro i hi
      cases i with
      | zero => exact ⟨α₀, rfl, .var (by omega)⟩
      | succ j =>
          obtain ⟨C, hC, hWf⟩ := H j (by omega)
          refine ⟨C.shift 0, ?_, hWf.shift (Nat.zero_le _)⟩
          simp only [List.getElem?_cons_succ, List.getElem?_map, hC, Option.map_some]

-- Substituting closed types for all variables gives a closed type.
lemma Typ.substAll_Wf_closed {A : Typ} {Cs : List Typ} :
    A.Wf Cs.length → (∀ C ∈ Cs, C.Closed) → (A.substAll Cs).Closed :=
  fun W h => Typ.substAll_Wf W (fun i hi =>
    ⟨Cs[i], by rw [List.getElem?_eq_getElem hi], h _ (List.getElem_mem hi)⟩)

-- Commutation of single substitution with parallel substitution.
lemma Typ.substAll_subAt_comm : ∀ {A : Typ} {k} {pre L : List Typ} {X},
    A.Wf (k + L.length + 1) → pre.length = k →
    (∀ i, i < k → pre[i]? = some (Typ.var i)) → (∀ C ∈ L, C.Closed) →
    (A.substAll (pre ++ Typ.var k :: L)).subAt k X = A.substAll (pre ++ X :: L) := by
  intro A
  induction A with
  | unit => intro k pre L X _ _ _ _; rfl
  | prod _ _ ih1 ih2 | sum _ _ ih1 ih2 =>
      intro k pre L X W hp hpre hL; cases W
      simp only [Typ.substAll, Typ.subAt]; rw [ih1 ‹_› hp hpre hL, ih2 ‹_› hp hpre hL]
  | arr A1 A2 ih1 ih2 =>
      intro k pre L X W hp hpre hL; cases W; rename_i W1 W2
      simp only [Typ.substAll, Typ.subAt, Typ.substAll_closed W1, W1.subAt_ge (Nat.zero_le k),
        ih2 W2 hp hpre hL]
  | delayA _ _ | delayE _ _ | chan _ _ =>
      intro k pre L X W hp hpre hL; cases W; rename_i W'
      simp only [Typ.substAll, Typ.subAt, Typ.substAll_closed W', W'.subAt_ge (Nat.zero_le k)]
  | sig A' ih =>
      intro k pre L X W hp hpre hL; cases W
      simp only [Typ.substAll, Typ.subAt]; rw [ih ‹_› hp hpre hL]
  | var i =>
      intro k pre L X W hp hpre hL; cases W; rename_i hik
      simp only [Typ.substAll]
      subst hp
      rcases Nat.lt_trichotomy i pre.length with h | h | h
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h, hpre i h,
            List.getD_eq_getElem?_getD, List.getElem?_append_left h, hpre i h]
        simp only [Option.getD]; simp only [Typ.subAt]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      · subst h
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _), Nat.sub_self,
            List.getElem?_cons_zero,
            List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _), Nat.sub_self,
            List.getElem?_cons_zero]
        simp [Option.getD, Typ.subAt]
      · have hi1 : i - pre.length - 1 < L.length := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
            List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
        obtain ⟨d, hd⟩ : ∃ d, i - pre.length = d + 1 := ⟨i - pre.length - 1, by omega⟩
        have hcons : (Typ.var pre.length :: L)[i - pre.length]? = L[i - pre.length - 1]? := by
          rw [hd]; simp [List.getElem?_cons_succ]
        have hcons2 : (X :: L)[i - pre.length]? = L[i - pre.length - 1]? := by
          rw [hd]; simp [List.getElem?_cons_succ]
        rw [hcons, hcons2, List.getElem?_eq_getElem hi1]
        simp only [Option.getD]
        rw [(hL _ (List.getElem_mem hi1)).subAt_ge (Nat.zero_le _)]
  | mu A' ih =>
      intro k pre L X W hp hpre hL; cases W; rename_i W'
      simp only [Typ.substAll, Typ.subAt]
      have hWf' : A'.Wf ((k + 1) + (L.map (Typ.shift 0)).length + 1) := by
        simpa [List.length_map, Nat.add_right_comm, Nat.add_assoc] using W'
      have hpre' : ∀ j, j < k + 1 → (α₀ :: pre.map (Typ.shift 0))[j]? = some (Typ.var j) := by
        intro j hj
        cases j with
        | zero => rfl
        | succ d =>
            simp only [List.getElem?_cons_succ, List.getElem?_map, hpre d (by omega), Option.map_some]
            simp [Typ.shift]
      have hL' : ∀ C ∈ L.map (Typ.shift 0), C.Closed := by
        intro C hC
        simp only [List.mem_map] at hC
        obtain ⟨C', hC', rfl⟩ := hC
        rw [Typ.shift_closed (hL C' hC')]; exact hL C' hC'
      have key := ih (k := k+1) (pre := α₀ :: pre.map (Typ.shift 0))
        (L := L.map (Typ.shift 0)) (X := X.shift 0) hWf' (by simp [List.length_map, hp]) hpre' hL'
      have e : Typ.shift 0 (Typ.var k) = Typ.var (k + 1) := by simp [Typ.shift]
      simp only [List.map_append, List.map_cons, e]
      exact congrArg Typ.mu key

lemma Typ.getElem?_rangeVar_append (c i : Nat) (rest : List Typ) :
    ((List.range c).map Typ.var ++ rest)[i]? =
      if i < c then some (Typ.var i) else rest[i - c]? := by
  by_cases h : i < c
  · rw [ite_eq_left h, List.getElem?_append_left (by simpa using h)]
    simp [List.getElem?_map, List.getElem?_eq_getElem (show i < (List.range c).length by simpa using h),
          List.getElem_range]
  · rw [ite_eq_right h, List.getElem?_append_right (by simp only [List.length_map, List.length_range]; omega)]
    simp only [List.length_map, List.length_range]

lemma Typ.shift_shift : ∀ {A : Typ} {d c}, d ≤ c →
    (A.shift d).shift (c+1) = (A.shift c).shift d := by
  intro A
  induction A with
  | unit => intro d c _; rfl
  | prod _ _ ih1 ih2 | sum _ _ ih1 ih2 | arr _ _ ih1 ih2 =>
      intro d c h; simp only [Typ.shift]; rw [ih1 h, ih2 h]
  | delayA _ ih | delayE _ ih | chan _ ih | sig _ ih => intro d c h; simp only [Typ.shift]; rw [ih h]
  | mu A' ih => intro d c h; simp only [Typ.shift]; rw [ih (show d+1 ≤ c+1 by omega)]
  | var i =>
      intro d c h
      by_cases h1 : i < d
      · simp only [Typ.shift, ite_eq_left h1, ite_eq_left (show i < c by omega), ite_eq_left (show i < c+1 by omega)]
      · by_cases h2 : i < c
        · simp only [Typ.shift, ite_eq_right h1, ite_eq_left h2, ite_eq_left (show i+1 < c+1 by omega)]
        · simp only [Typ.shift, ite_eq_right h1, ite_eq_right h2, ite_eq_right (show ¬ i+1 < c+1 by omega),
                     ite_eq_right (show ¬ i+1 < d by omega)]

lemma Typ.shift_substAll' : ∀ {A : Typ} {c} {Es : List Typ},
    (A.shift c).substAll ((List.range c).map Typ.var ++ Typ.var c :: Es.map (Typ.shift c))
      = (A.substAll ((List.range c).map Typ.var ++ Es)).shift c := by
  intro A
  induction A with
  | unit => intro c Es; rfl
  | prod _ _ ih1 ih2 | sum _ _ ih1 ih2 | arr _ _ ih1 ih2 =>
      intro c Es; simp only [Typ.shift, Typ.substAll]; rw [ih1, ih2]
  | delayA _ ih | delayE _ ih | chan _ ih | sig _ ih => intro c Es; simp only [Typ.shift, Typ.substAll]; rw [ih]
  | var i =>
      intro c Es
      simp only [Typ.shift]
      by_cases h : i < c
      · rw [ite_eq_left h]
        simp only [Typ.substAll, List.getD_eq_getElem?_getD, Typ.getElem?_rangeVar_append,
                   ite_eq_left h, Option.getD_some, Typ.shift]
      · rw [ite_eq_right h]
        obtain ⟨m, rfl⟩ : ∃ m, i = c + m := ⟨i - c, by omega⟩
        simp only [Typ.substAll, List.getD_eq_getElem?_getD, Typ.getElem?_rangeVar_append,
                   ite_eq_right (show ¬ c + m + 1 < c by omega), ite_eq_right (show ¬ c + m < c by omega)]
        rw [show c + m + 1 - c = m + 1 by omega, show c + m - c = m by omega,
            List.getElem?_cons_succ, List.getElem?_map]
        cases hEs : Es[m]? with
        | none => simp [Typ.shift, show ¬ c + m < c by omega]
        | some E => simp
  | mu A' ih =>
      intro c Es
      simp only [Typ.shift, Typ.substAll]
      congr 1
      have hL : α₀ :: ((List.range c).map Typ.var ++ Typ.var c :: Es.map (Typ.shift c)).map (Typ.shift 0)
              = (List.range (c+1)).map Typ.var ++ Typ.var (c+1) :: (Es.map (Typ.shift 0)).map (Typ.shift (c+1)) := by
        have hmap : (Es.map (Typ.shift c)).map (Typ.shift 0) = (Es.map (Typ.shift 0)).map (Typ.shift (c+1)) := by
          rw [List.map_map, List.map_map]
          apply List.map_congr_left
          intro E _
          simp only [Function.comp_apply]
          exact (Typ.shift_shift (Nat.zero_le c)).symm
        rw [List.map_append, List.map_cons, ← List.cons_append, Typ.var0_cons_rangeVar_shift, hmap,
            show Typ.shift 0 (Typ.var c) = Typ.var (c+1) by simp [Typ.shift]]
      have hR : α₀ :: ((List.range c).map Typ.var ++ Es).map (Typ.shift 0)
              = (List.range (c+1)).map Typ.var ++ Es.map (Typ.shift 0) := by
        rw [List.map_append, ← List.cons_append, Typ.var0_cons_rangeVar_shift]
      rw [hL, hR]
      exact ih

lemma Typ.substAll_substAll : ∀ {A : Typ} {Cs : List Typ} {Ds},
    A.Wf Cs.length →
    (A.substAll Cs).substAll Ds = A.substAll (Cs.map (·.substAll Ds)) := by
  intro A
  induction A with
  | unit => intro Cs Ds _; rfl
  | prod _ _ ih1 ih2 | sum _ _ ih1 ih2 =>
      intro Cs Ds W; cases W; simp only [Typ.substAll]; rw [ih1 ‹_›, ih2 ‹_›]
  | arr _ _ _ ih2 =>
      intro Cs Ds W; cases W; rename_i W1 W2
      simp only [Typ.substAll, Typ.substAll_closed W1, ih2 W2]
  | delayA _ _ | delayE _ _ | chan _ _ =>
      intro Cs Ds W; cases W; rename_i W'; simp only [Typ.substAll, Typ.substAll_closed W']
  | sig A' ih => intro Cs Ds W; cases W; simp only [Typ.substAll]; rw [ih ‹_›]
  | var i =>
      intro Cs Ds W; cases W; rename_i h
      simp only [Typ.substAll, List.getD_eq_getElem?_getD,
                 List.getElem?_eq_getElem h,Option.getD_some,
                 List.getElem?_eq_getElem (show i < (Cs.map (·.substAll Ds)).length by simpa using h),
                 List.getElem_map]
  | mu A' ih =>
      intro Cs Ds W; cases W; rename_i W'
      simp only [Typ.substAll]
      congr 1
      rw [ih (Cs := α₀ :: Cs.map (Typ.shift 0)) (by simpa using W')]
      have hlist : (α₀ :: Cs.map (Typ.shift 0)).map (·.substAll (α₀ :: Ds.map (Typ.shift 0)))
                 = α₀ :: (Cs.map (·.substAll Ds)).map (Typ.shift 0) := by
        simp only [List.map_cons, List.map_map]
        refine congrArg₂ List.cons ?_ ?_
        · simp [Typ.substAll]
        · apply List.map_congr_left
          intro C _
          simp only [Function.comp_apply]
          exact Typ.shift_substAll' (A := C) (c := 0) (Es := Ds)
      rw [hlist]

@[simp] lemma Typ.substAll_nil {A : Typ} : A.substAll [] = A := by
  simpa using Typ.substAll_rangeVar (A := A) (n := 0)

-- Shifting a list of closed types is the identity.
lemma Typ.map_shift_of_closed {Cs : List Typ} (h : ∀ C ∈ Cs, C.Closed) :
    Cs.map (Typ.shift 0) = Cs := by
  conv_rhs => rw [← List.map_id Cs]
  exact List.map_congr_left (fun C hC => Typ.shift_closed (h C hC))

-- Substituting `var 0` for itself.
lemma Typ.substAll_var0 {A : Typ} : A.substAll [Typ.var 0] = A := by
  simpa using Typ.substAll_rangeVar (A := A) (n := 1)

-- `subAt k T` (with `T` closed) followed by `substAll` is `substAll` with `T` inserted at `k`.
lemma Typ.subAt_substAll : ∀ {A : Typ} {Cs₁ Cs₂ : List Typ} {T : Typ},
    A.Wf (Cs₁.length + Cs₂.length + 1) → T.Closed →
    (A.subAt Cs₁.length T).substAll (Cs₁ ++ Cs₂) = A.substAll (Cs₁ ++ T :: Cs₂) := by
  intro A
  induction A with
  | unit => intros; rfl
  | prod _ _ ih1 ih2 | sum _ _ ih1 ih2 =>
      intro Cs₁ Cs₂ T W hT; cases W; simp only [Typ.subAt, Typ.substAll]; rw [ih1 ‹_› hT, ih2 ‹_› hT]
  | arr A1 A2 ih1 ih2 =>
      intro Cs₁ Cs₂ T W hT; cases W with | arr W1 W2 =>
      simp only [Typ.subAt, Typ.substAll]
      rw [W1.subAt_ge (Nat.zero_le _), Typ.substAll_closed W1, Typ.substAll_closed W1, ih2 W2 hT]
  | var i =>
      intro Cs₁ Cs₂ T W hT; cases W with | var hi =>
      simp only [Typ.subAt]
      by_cases h1 : i = Cs₁.length
      · subst h1
        rw [ite_eq_left rfl, Typ.substAll_closed hT]
        simp only [Typ.substAll, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero]
        rfl
      · rw [ite_eq_right h1]
        by_cases h2 : Cs₁.length < i
        · rw [ite_eq_left h2]
          simp only [Typ.substAll, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
            show i - Cs₁.length = (i - 1 - Cs₁.length) + 1 by omega, List.getElem?_cons_succ,
            List.getElem?_eq_getElem (by omega)]
          rfl
        · rw [ite_eq_right h2]
          simp only [Typ.substAll, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
  | delayA _ _ | delayE _ _ | chan _ _ =>
      intro Cs₁ Cs₂ T W hT; cases W; rename_i W'
      simp only [Typ.subAt, Typ.substAll]
      rw [W'.subAt_ge (Nat.zero_le _), Typ.substAll_closed W', Typ.substAll_closed W']
  | sig A' ih =>
      intro Cs₁ Cs₂ T W hT; cases W with | sig W' =>
      simp only [Typ.subAt, Typ.substAll]; rw [ih W' hT]
  | mu A' ih =>
      intro Cs₁ Cs₂ T W hT; cases W with | mu W' =>
      simp only [Typ.subAt, Typ.substAll, Typ.shift_closed hT, List.map_append, List.map_cons]
      have := ih (Cs₁ := Typ.var 0 :: Cs₁.map (Typ.shift 0)) (Cs₂ := Cs₂.map (Typ.shift 0)) (T := T)
        (by simp only [List.length_cons, List.length_map]; exact W'.mono (by omega)) hT
      simp only [List.length_cons, List.length_map, List.cons_append] at this
      rw [this]


------------------------------------------------
-- The body of a μ-type; the frozen functor   --
------------------------------------------------

/-- The body of `μ F` with closed types `Cs` substituted for the variables above the
μ's own: `(μ F).substAll Cs = μ (F.muBody Cs)`. -/
abbrev Typ.muBody (F : Typ) (Cs : List Typ) : Typ :=
  F.substAll (α₀ :: Cs.map (Typ.shift 0))

lemma Typ.Wf.mu_body {F : Typ} {n : Nat} (hc : Typ.Wf n (μ F)) : F.Wf (n + 1) := by
  cases hc; assumption

/-- `C` with its variables from `d` on replaced by the closed types `Ts`: the functor
`fmap` runs with the first `d` positions mapped and the rest frozen. -/
def Typ.freeze (C : Typ) (d : Nat) (Ts : List Typ) : Typ :=
  C.substAll ((List.range d).map Typ.var ++ Ts)

lemma Typ.freeze_prod {A B : Typ} {d Ts} : (A ⨂ B).freeze d Ts = A.freeze d Ts ⨂ B.freeze d Ts := rfl

lemma Typ.freeze_sum {A B : Typ} {d Ts} : (A ⨁ B).freeze d Ts = A.freeze d Ts ⨁ B.freeze d Ts := rfl

lemma Typ.freeze_arr {A B : Typ} {d Ts} : (A ⟶ B).freeze d Ts = A.freeze d Ts ⟶ B.freeze d Ts := rfl

lemma Typ.freeze_sig {A : Typ} {d Ts} : (Typ.sig A).freeze d Ts = Typ.sig (A.freeze d Ts) := rfl

lemma Typ.freeze_closed {C : Typ} {d Ts} (h : C.Closed) : C.freeze d Ts = C :=
  Typ.substAll_closed h _

lemma Typ.freeze_mu {A : Typ} {d : Nat} {Ts : List Typ} (hTs : ∀ T ∈ Ts, T.Closed) :
    (μ A).freeze d Ts = μ (A.freeze (d + 1) Ts) := by
  simp only [Typ.freeze, Typ.substAll]
  rw [List.map_append, ← List.cons_append, Typ.var0_cons_rangeVar_shift, Typ.map_shift_of_closed hTs]

/-- The body of a μ-type over closed types, with a closed type for its own variable. -/
lemma Typ.muBody_sub {F : Typ} {Cs : List Typ} (hF : F.Wf (Cs.length + 1))
    (hCs : ∀ C ∈ Cs, C.Closed) {X : Typ} :
    (F.muBody Cs).sub X = F.substAll (X :: Cs) := by
  simp only [Typ.muBody]
  rw [Typ.map_shift_of_closed hCs]
  have := Typ.substAll_subAt_comm (A := F) (k := 0) (pre := []) (L := Cs) (X := X)
    (by simpa using hF) rfl (fun i h => absurd h (Nat.not_lt_zero i)) hCs
  simpa using this

/-- The body of a μ-type over no types is the body itself. -/
lemma Typ.muBody_nil {F : Typ} : F.muBody [] = F := by
  simp only [Typ.muBody, List.map_nil, Typ.substAll_var0]

lemma Typ.freeze_var_lt {j d : Nat} {Ts : List Typ} (h : j < d) :
    (Typ.var j).freeze d Ts = Typ.var j := by
  simp [Typ.freeze, Typ.substAll, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (show j < ((List.range d).map Typ.var).length by simpa using h),
    List.getElem?_range h]

lemma Typ.freeze_var_ge {j d : Nat} {Ts : List Typ} (h : d ≤ j) :
    (Typ.var j).freeze d Ts = Ts.getD (j - d) (Typ.var j) := by
  simp [Typ.freeze, Typ.substAll, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (show ((List.range d).map Typ.var).length ≤ j by simpa using h)]

lemma Typ.freeze_wf {C : Typ} {d : Nat} {Ts : List Typ} (hC : C.Wf (d + Ts.length))
    (hTs : ∀ T ∈ Ts, T.Closed) : (C.freeze d Ts).Wf d :=
  Typ.substAll_Wf hC (fun i hi => by
    rcases Nat.lt_or_ge i d with h | h
    · refine ⟨Typ.var i, ?_, Typ.Wf.var h⟩
      rw [List.getElem?_append_left (by simpa using h), List.getElem?_map, List.getElem?_range h]
      rfl
    · refine ⟨Ts[i - d]'(by omega), ?_, (hTs _ (List.getElem_mem _)).mono (Nat.zero_le _)⟩
      rw [List.getElem?_append_right (by simpa using h), List.length_map, List.length_range,
        List.getElem?_eq_getElem])

/-- Substituting closed types for the variables of a frozen functor. -/
lemma Typ.freeze_substAll {C : Typ} {d : Nat} {Ts Cs : List Typ} (hC : C.Wf (d + Ts.length))
    (hTs : ∀ T ∈ Ts, T.Closed) (hd : d ≤ Cs.length) :
    (C.freeze d Ts).substAll Cs = C.substAll (Cs.take d ++ Ts) := by
  rw [Typ.freeze, Typ.substAll_substAll (by simpa using hC), List.map_append]
  congr 2
  · apply List.ext_getElem?
    intro i
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_take]
    split
    · rename_i h
      rw [List.getElem?_range h]
      simp only [Option.map_some, Typ.substAll, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (show i < Cs.length by omega), Option.getD_some]
    · rename_i h
      rw [List.getElem?_eq_none_iff.mpr (by simpa using h)]
      rfl
  · conv_rhs => rw [← List.map_id Ts]
    exact List.map_congr_left (fun T hT => Typ.substAll_closed (hTs T hT) _)

/-- The frozen functor with one mapped position is the body of the μ-type. -/
lemma Typ.freeze_one {A : Typ} {Cs : List Typ} (hCs : ∀ C ∈ Cs, C.Closed) :
    A.freeze 1 Cs = A.muBody Cs := by
  simp only [Typ.freeze, Typ.muBody, Typ.map_shift_of_closed hCs]
  rfl

/-- `A.Occurs k`: the type variable `var k` occurs free in `A`. -/
def Typ.Occurs : Typ → Nat → Prop
  | .unit, _ => False
  | .prod A B, k | .sum A B, k | .arr A B, k => A.Occurs k ∨ B.Occurs k
  | .var i, k => i = k
  | .delayA A, k | .delayE A, k | .chan A, k | .sig A, k => A.Occurs k
  | .mu A, k => A.Occurs (k + 1)

/-- `substAll` depends on `Cs` only at the variables that occur. -/
lemma Typ.substAll_congr_occurs : ∀ {A : Typ} {Cs Cs' : List Typ},
    (∀ k, A.Occurs k → Cs[k]? = Cs'[k]?) → A.substAll Cs = A.substAll Cs' := by
  intro A
  induction A with
  | unit => intros; rfl
  | prod A B ihA ihB | sum A B ihA ihB | arr A B ihA ihB =>
      intro Cs Cs' h
      simp only [Typ.substAll]
      rw [ihA fun k hk => h k (.inl hk), ihB fun k hk => h k (.inr hk)]
  | var i =>
      intro Cs Cs' h
      simp only [Typ.substAll, List.getD_eq_getElem?_getD, h i rfl]
  | delayA A ih | delayE A ih | chan A ih | sig A ih =>
      intro Cs Cs' h; simp only [Typ.substAll]; rw [ih h]
  | mu A ih =>
      intro Cs Cs' h
      simp only [Typ.substAll]
      congr 1
      apply ih
      intro k hk
      cases k with
      | zero => rfl
      | succ k => simp only [List.getElem?_cons_succ, List.getElem?_map, h k hk]

/-- An occurring variable replaced by `var j` keeps `var j` in scope of `A.substAll Es`. -/
lemma Typ.Occurs.lt_of_substAll_wf : ∀ {A : Typ} {Es : List Typ} {k j n : Nat}, A.Occurs k →
    (A.substAll Es).Wf n → Es[k]? = some (Typ.var j) → j < n := by
  intro A
  induction A with
  | unit => intro _ _ _ _ h; exact (h : False).elim
  | prod A B ihA ihB =>
      intro Es k j n h W hE
      simp only [Typ.substAll] at W
      cases W with
      | prod WA WB => exact h.elim (fun h => ihA h WA hE) (fun h => ihB h WB hE)
  | sum A B ihA ihB =>
      intro Es k j n h W hE
      simp only [Typ.substAll] at W
      cases W with
      | sum WA WB => exact h.elim (fun h => ihA h WA hE) (fun h => ihB h WB hE)
  | arr A B ihA ihB =>
      intro Es k j n h W hE
      simp only [Typ.substAll] at W
      cases W with
      | arr WA WB =>
          exact h.elim (fun h => absurd (ihA h WA hE) (Nat.not_lt_zero j)) (fun h => ihB h WB hE)
  | var i =>
      intro Es k j n h W hE
      cases h
      simp only [Typ.substAll, List.getD_eq_getElem?_getD, hE, Option.getD_some] at W
      cases W with | var h => exact h
  | delayA A ih | delayE A ih | chan A ih =>
      intro Es k j n h W hE
      simp only [Typ.substAll] at W
      cases W
      exact absurd (ih h ‹_› hE) (Nat.not_lt_zero j)
  | sig A ih =>
      intro Es k j n h W hE
      simp only [Typ.substAll] at W
      cases W with | sig W => exact ih h W hE
  | mu A ih =>
      intro Es k j n h W hE
      simp only [Typ.substAll] at W
      cases W with
      | mu W =>
          have := ih (Es := α₀ :: Es.map (Typ.shift 0)) (j := j + 1) h W
            (by simp [List.getElem?_map, hE, Typ.shift])
          omega

/-- A functor closed once its variables from `d` on are filled in does not mention
the variables below `d`. -/
lemma Typ.not_occurs_of_closed {A : Typ} {d : Nat} {Ts : List Typ}
    (h : (A.freeze d Ts).Closed) {k : Nat} (hk : k < d) :
    ¬ A.Occurs k := fun ho =>
  Nat.not_lt_zero k (ho.lt_of_substAll_wf h (by rw [Typ.getElem?_rangeVar_append, ite_eq_left hk]))

-----------------
-- Value types --
-----------------

/-- *Value types*: built from `𝟭` and type variables by products, sums and μ-types.
A value of a closed value type holds no channel, signal or code. Function types are
excluded even from data to data: a function holds what it captures. -/
def Typ.IsValueType : Typ → Prop
  | 𝟭 => True
  | A ⨂ B | A ⨁ B => A.IsValueType ∧ B.IsValueType
  | μ A => A.IsValueType
  | .var _ => True
  | _ => False

instance Typ.IsValueType.decidable : (A : Typ) → Decidable A.IsValueType
  | 𝟭 => isTrue trivial
  | A ⨂ B =>
      haveI := Typ.IsValueType.decidable A; haveI := Typ.IsValueType.decidable B
      decidable_of_iff (A.IsValueType ∧ B.IsValueType) Iff.rfl
  | A ⨁ B =>
      haveI := Typ.IsValueType.decidable A; haveI := Typ.IsValueType.decidable B
      decidable_of_iff (A.IsValueType ∧ B.IsValueType) Iff.rfl
  | μ A => haveI := Typ.IsValueType.decidable A; decidable_of_iff A.IsValueType Iff.rfl
  | .var _ => isTrue trivial
  | _ ⟶ _ | Ⓐ _ | Ⓔ _ | .sig _ | .chan _ => isFalse id

/-- Weakening a value type gives a value type. -/
lemma Typ.IsValueType.shift {A : Typ} (h : A.IsValueType) : ∀ {c}, (A.shift c).IsValueType := by
  induction A with
  | unit => intro c; trivial
  | var => intro c; simp only [Typ.shift]; split <;> trivial
  | prod A B ihA ihB | sum A B ihA ihB => intro c; exact ⟨ihA h.1, ihB h.2⟩
  | mu A ih => intro c; exact ih h
  | _ => exact absurd h id

/-- Substituting a value type in a value type gives a value type. -/
lemma Typ.IsValueType.subAt {A B : Typ} (hA : A.IsValueType) (hB : B.IsValueType) : ∀ {k}, (A.subAt k B).IsValueType := by
  induction A generalizing B with
  | unit => intro k; trivial
  | var i =>
      intro k
      simp only [Typ.subAt]
      split
      · exact hB
      · split <;> trivial
  | prod A A' ihA ihA' | sum A A' ihA ihA' => intro k; exact ⟨ihA hA.1 hB, ihA' hA.2 hB⟩
  | mu A ih => intro k; exact ih hA hB.shift
  | _ => exact absurd hA id

lemma Typ.IsValueType.sub {A B : Typ} (hA : A.IsValueType) (hB : B.IsValueType) : (A.sub B).IsValueType := hA.subAt hB
