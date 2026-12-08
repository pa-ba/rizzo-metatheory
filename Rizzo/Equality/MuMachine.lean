import Rizzo.Deterministic

/-!
The machine at μ-types, apart from the relation: how `smap`, the bodies of
`fmap` and the `recur` that `fmap` runs at a μ-type evaluate, and how they are
typed.
-/

open Typ Term

---------------------------
-- Mapping over signals  --
---------------------------

/-- The recursive function of `smap B F`:
`fix r. λ xs. F (head xs) :: (r ⊛ tail xs)`. -/
def Term.smapFix (B : Typ) (F : Term) : Term :=
  .fix (.lam (.sig B (F.app (Term.var 0).head) ((Term.var 1).appE (Term.var 0).tail)))

/-- …which unfolds to this function. -/
def Term.smapLam (B : Typ) (F : Term) : Term :=
  .lam (.sig B (F.app (Term.var 0).head) ((Term.delay (Term.smapFix B F)).appE (Term.var 0).tail))

lemma Eval.smapFix {B} {F : Term} (hF : F.Closed) {ε} :
    (Term.smapFix B F, ε) ⇓ (⟨Term.smapLam B F, IsMValue.lam⟩, ε) :=
  Eval.fix_lam (by simp [Term.sub, Term.subs, Term.smapFix, hF.subs])

lemma Term.smapLam_sub {B} {F : Term} (hF : F.Closed) {l} :
    (Term.sig B (F.app (Term.var 0).head) ((Term.delay (Term.smapFix B F)).appE (Term.var 0).tail)).sub
      (Term.loc l) =
    Term.sig B (F.app (Term.loc l).head) ((Term.delay (Term.smapFix B F)).appE (Term.loc l).tail) := by
  simp [Term.sub, Term.subs, Term.smapFix, hF.subs]

lemma HasType.smapFix {H Δ Γ} {A B : Typ} {F} : A.Closed → B.Closed → ⊢[Δ, H] F ⦂ A ⟶ B →
    Γ ⊢[Δ, H] Term.smapFix B F ⦂ A.sig ⟶ B.sig := by
  intro hA hB TF
  have TF' : ∀ Γ', Γ' ⊢[Δ, H] F ⦂ A ⟶ B := fun Γ' => by
    have := HasType.weaken (Γ' := Γ') TF
    simpa using this
  apply HasType.fix (Typ.Wf.arr (Typ.Wf.sig hA) (Typ.Wf.sig hB))
  apply HasType.lam (Typ.Wf.sig hA)
  apply HasType.sig
  · exact HasType.app (TF' _) (HasType.head (HasType.var rfl))
  · exact HasType.appE (HasType.var rfl) (HasType.tail (HasType.var rfl))

lemma HasType.smapLam {H Δ Γ} {A B : Typ} {F} : A.Closed → B.Closed → ⊢[Δ, H] F ⦂ A ⟶ B →
    Γ ⊢[Δ, H] Term.smapLam B F ⦂ A.sig ⟶ B.sig := by
  intro hA hB TF
  have TF' : ∀ Γ', Γ' ⊢[Δ, H] F ⦂ A ⟶ B := fun Γ' => by
    have := HasType.weaken (Γ' := Γ') TF
    simpa using this
  apply HasType.lam (Typ.Wf.sig hA)
  apply HasType.sig
  · exact HasType.app (TF' _) (HasType.head (HasType.var rfl))
  · exact HasType.appE (HasType.delay (HasType.smapFix hA hB TF)) (HasType.tail (HasType.var rfl))

-------------------------------------
-- What the machine does at `fmap` --
-------------------------------------

/-- Closed functions, reversed as `fmap`'s body takes them, are closed. -/
lemma MVal.closed_rev {fns : List MVal} : (∀ f ∈ fns, f.val.Closed) →
    ∀ g ∈ fns.reverse.map Subtype.val, g.Closed := by
  intro hf g hg
  simp only [List.mem_map, List.mem_reverse] at hg
  obtain ⟨f, hfm, rfl⟩ := hg
  exact hf f hfm

/-- `apps (fmap A Ss Cs) fns` evaluates to `fmap`'s inner λ with the
functions substituted. -/
lemma Eval.fmap_apps {A} {Ss Cs : List Typ} {fns : List MVal} {body : Term} {ε} :
    Term.fmap A Ss Cs = Term.nlam Cs.length (Term.lam body) → fns.length = Cs.length →
    (∀ fn ∈ fns, fn.val.Closed) →
    ((Term.fmap A Ss Cs).apps (fns.map Subtype.val), ε) ⇓
      (⟨Term.lam (body.subs (fns.reverse.map Subtype.val) 1), IsMValue.lam⟩, ε) :=
  fun hb hl hf => Eval.apps_nlam (fun fn hfn _ _ => (hf fn hfn).subs)
    (by rw [hb, hl]; exact .value IsMValue.nlam_lam)

/-- `fmap A Ss Cs`'s body, with a value and the function values substituted,
is typed at `A.substAll Cs`. -/
lemma HasType.fmap_body {H Δ} {A : Typ} {Ss Cs : List Typ} {fns : List MVal} {body v : Term} :
    A.Wf Cs.length → Ss.length = Cs.length → (∀ S ∈ Ss, S.Closed) → (∀ C ∈ Cs, C.Closed) →
    Term.fmap A Ss Cs = Term.nlam Cs.length (Term.lam body) → fns.length = Cs.length →
    (∀ i (hiS : i < Ss.length) (hiC : i < Cs.length) (hif : i < fns.length),
        (⊢[Δ, H] (fns[i]'hif).val ⦂ Ss[i]'hiS ⟶ Cs[i]'hiC)) →
    (⊢[Δ, H] v ⦂ A.substAll Ss) →
    ⊢[Δ, H] body.subs (v :: fns.reverse.map Subtype.val) 0 ⦂ A.substAll Cs := by
  intro hWf hSlen hSc hCc hbody hflen hfns Tv
  have T := HasType.fmap_value_typed hWf hSlen hSc hCc hbody hflen hfns
  cases T with | lam _ Tb =>
  have hcl := MVal.closed_rev fun fn hfn => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hfn
    exact (hfns k (by omega) (by omega) hk).closedAt
  have := HasType.sub Tv Tb
  rwa [Term.sub, Term.subs_subs_closed hcl] at this

/-- The typings `fmap` asks of its functions, with one more in front. -/
lemma HasType.fns_cons {H Δ} {S C : Typ} {Ss Cs : List Typ} {f : MVal} {fns : List MVal}
    (T : ⊢[Δ, H] f.val ⦂ S ⟶ C)
    (h : ∀ k (hS : k < Ss.length) (hC : k < Cs.length) (hf : k < fns.length),
      ⊢[Δ, H] (fns[k]'hf).val ⦂ Ss[k]'hS ⟶ Cs[k]'hC) :
    ∀ k (hS : k < (S :: Ss).length) (hC : k < (C :: Cs).length) (hf : k < (f :: fns).length),
      ⊢[Δ, H] ((f :: fns)[k]'hf).val ⦂ (S :: Ss)[k]'hS ⟶ (C :: Cs)[k]'hC
  | 0, _, _, _ => T
  | k + 1, hS, hC, hf =>
      h k (Nat.lt_of_succ_lt_succ hS) (Nat.lt_of_succ_lt_succ hC) (Nat.lt_of_succ_lt_succ hf)

/-- One function, typed as `fmap` asks of its functions. -/
lemma HasType.fns_single {H Δ S C} {f : MVal} : ⊢[Δ, H] f.val ⦂ S ⟶ C →
    ∀ k (hS : k < [S].length) (hC : k < [C].length) (hf : k < [f].length),
      ⊢[Δ, H] ([f][k]'hf).val ⦂ [S][k]'hS ⟶ [C][k]'hC :=
  fun T => HasType.fns_cons T fun _ hS => absurd hS (Nat.not_lt_zero _)

/-- `apps (fmap A Ss Cs) fns` applied to a term that evaluates to `y` runs
`fmap`'s body with `y` and the functions substituted. -/
lemma Eval.fmap_apps_app {A} {Ss Cs : List Typ} {fns : List MVal} {body t : Term} {y w : MVal}
    {ε ε' ε''} : Term.fmap A Ss Cs = Term.nlam Cs.length (Term.lam body) → fns.length = Cs.length →
    (∀ fn ∈ fns, fn.val.Closed) →
    (t, ε) ⇓ (y, ε') → (body.subs (y.val :: fns.reverse.map Subtype.val) 0, ε') ⇓ (w, ε'') →
    (((Term.fmap A Ss Cs).apps (fns.map Subtype.val)).app t, ε) ⇓ (w, ε'') :=
  fun hb hl hf Rt Rb => Eval.app (Eval.fmap_apps hb hl hf) Rt
    (by rwa [Term.sub, Term.subs_subs_closed (MVal.closed_rev hf)])

/-- `smap B` applied to a term that evaluates to a closed function. -/
lemma Eval.smap_app {B t} {F : MVal} {ε} : F.val.Closed → (t, ε) ⇓ (F, ε) →
    ((Term.smap B).app t, ε) ⇓ (⟨Term.smapLam B F.val, IsMValue.lam⟩, ε) := by
  intro hF Rt
  have e : (Term.fix (.lam (.sig B ((Term.var 2).app (Term.var 0).head)
      ((Term.var 1).appE (Term.var 0).tail)))).sub F.val = Term.smapFix B F.val := by
    simp [Term.sub, Term.subs, Term.smapFix]
  refine Eval.app (.value IsMValue.lam) Rt ?_
  show ((Term.fix (.lam (.sig B ((Term.var 2).app (Term.var 0).head)
      ((Term.var 1).appE (Term.var 0).tail)))).sub F.val, ε) ⇓ _
  rw [e]
  exact Eval.smapFix hF

/-- Inverting `apps (fmap A Ss Cs) fns` applied to a term: the term is
evaluated, and then `fmap`'s body with it and the functions substituted. -/
lemma Eval.fmap_apps_app_inv {A} {Ss Cs : List Typ} {fns : List MVal} {body t : Term} {w : MVal}
    {ε ε''} : Term.fmap A Ss Cs = Term.nlam Cs.length (Term.lam body) → fns.length = Cs.length →
    (∀ fn ∈ fns, fn.val.Closed) →
    (((Term.fmap A Ss Cs).apps (fns.map Subtype.val)).app t, ε) ⇓ (w, ε'') →
    ∃ (y : MVal) (ε' : Env), (t, ε) ⇓ (y, ε') ∧
      (body.subs (y.val :: fns.reverse.map Subtype.val) 0, ε') ⇓ (w, ε'') := by
  intro hbody hflen hfcl R
  cases R with
  | value V => cases V
  | app R₁ R₂ R₃ =>
      obtain ⟨e, rfl⟩ := Prod.mk.inj (Eval.determ R₁ (Eval.fmap_apps hbody hflen hfcl))
      simp only [MVal.lam, Subtype.mk.injEq, Term.lam.injEq] at e
      subst e
      refine ⟨_, _, R₂, ?_⟩
      rwa [Term.sub, Term.subs_subs_closed (MVal.closed_rev hfcl)] at R₃

namespace Equality

-------------------------------
-- `fmap` at a closed μ-type --
-------------------------------

/-- `fmap` applied to closed functions and to the variable, with a term
substituted for the variable. -/
lemma fmap_apps_sub {A} {Ss Cs : List Typ} {fns : List MVal} (hf : ∀ f ∈ fns, f.val.Closed) {a} :
    (((Term.fmap A Ss Cs).apps (fns.map Subtype.val)).app (Term.var 0)).sub a =
      ((Term.fmap A Ss Cs).apps (fns.map Subtype.val)).app a := by
  simp only [Term.sub]
  change Term.app (((Term.fmap A Ss Cs).apps (fns.map Subtype.val)).subs [a] 0)
    ((Term.var 0).subs [a] 0) = _
  rw [Term.subs_apps, Term.fmap_subs, Term.subs_var0, List.map_map]
  congr 2
  apply List.map_congr_left
  intro f hfm
  exact (hf f hfm).subs

/-- The second projection: what the `fmap` of a μ-type maps the pairs
`(x, recur x)` that its `recur` builds with. -/
def pr2Fn : MVal := ⟨Term.lam (Term.pr2 (Term.var 0)), IsMValue.lam⟩

lemma pr2Fn_typed {Δ H Γ} {S T : Typ} : S.Closed → T.Closed → Γ ⊢[Δ, H] pr2Fn.val ⦂ (S ⨂ T) ⟶ T :=
  fun hS hT => HasType.lam (Typ.Wf.prod hS hT) (HasType.pr2 (HasType.var rfl))

lemma pr2Fn_closed : pr2Fn.val.Closed :=
  (pr2Fn_typed (Γ := []) (Δ := ∅) (H := ∅) Typ.Wf.unit Typ.Wf.unit).closedAt

/-- `pr2` applied to a pair: its second component. -/
lemma _root_.Eval.pr2Fn_inv {a b y : MVal} {ε ε'} :
    (pr2Fn.val.app (MVal.pair a b).val, ε) ⇓ (y, ε') → b = y ∧ ε = ε' := by
  intro R
  obtain ⟨_, _, Ry, Rb⟩ := Eval.app_lam_inv R
  obtain ⟨rfl, rfl⟩ := Eval.value_inv (v := MVal.pair a b) Ry
  exact Eval.pr2_pair_inv Rb

/-- The step of the `recur` that `fmap` at a μ-type runs: `cons Ann` of the
`fmap` of the functor `Fun`, mapping the μ's own variable by `pr2` (the
`recur` pairs each recursive position with its result) and the others by
`fns`. -/
def rebStep (X Ann Fun : Typ) (Ss Cs : List Typ) (fns : List MVal) : Term :=
  Term.cons Ann (((Term.fmap Fun ((μ X ⨂ μ Ann) :: Ss) (μ Ann :: Cs)).apps
    (pr2Fn.val :: fns.map Subtype.val)).app (Term.var 0))

/-- What `fmap` at an open μ-type unfolds to, with a value and the functions
substituted: a `recur` with step `rebStep`. -/
lemma fmap_mu_subs {Fun : Typ} {Ss Cs : List Typ} (hSs : ∀ S ∈ Ss, S.Closed)
    (hCs : ∀ C ∈ Cs, C.Closed) (hopen : ¬ (μ Fun).Closed) {body : Term}
    (hb : Term.fmap (μ Fun) Ss Cs = Term.nlam Cs.length (Term.lam body)) {v} {fns : List MVal} :
    fns.length = Cs.length →
    body.subs (v :: fns.reverse.map Subtype.val) 0 =
      Term.recur (Fun.substAll (α₀ :: Ss)) (μ (Fun.substAll (α₀ :: Cs)))
        (rebStep (Fun.substAll (α₀ :: Ss)) (Fun.substAll (α₀ :: Cs)) Fun Ss Cs fns) v := by
  intro hl
  rw [Term.fmap_mu hopen] at hb
  simp only [Typ.muBody] at hb
  rw [Typ.map_shift_of_closed hSs, Typ.map_shift_of_closed hCs] at hb
  obtain rfl := (Term.nlam_lam_inj hb).symm
  have hpr : ∀ {σ : List Term}, (Term.lam (Term.pr2 (Term.var 0))).subs σ 1 =
      Term.lam (Term.pr2 (Term.var 0)) := by
    intro σ; simp [Term.subs]
  have hvar : ∀ {σ : List Term}, (Term.var 0).subs σ 1 = Term.var 0 := by
    intro σ; simp [Term.subs]
  change Term.recur _ _ (Term.cons _ (Term.app
    (((Term.fmap Fun _ _).apps _).subs _ 1) ((Term.var 0).subs _ 1))) ((Term.var 0).subs _ 0) = _
  rw [Term.subs_apps, Term.fmap_subs, Term.subs_var0, hvar, List.map_cons, hpr,
    Term.fmap_fns_subs1 hl]
  rfl

/-- The typing of the step: in the context of the machine's `recur`, at
the source μ-type `μ X`, the functor with the sources substituted is the
body of `X`, and with the targets the body of `Ann`. -/
lemma rebStep_typed {Δ H} {X Ann Fun : Typ} (hXc : (μ X).Closed) (hAnnc : (μ Ann).Closed)
    {Ss Cs : List Typ} (hFun : Fun.Wf (Cs.length + 1)) (hlen : Ss.length = Cs.length)
    (hSs : ∀ S ∈ Ss, S.Closed) (hCs : ∀ C ∈ Cs, C.Closed) {fns : List MVal} :
    fns.length = Cs.length →
    (∀ k (hS : k < Ss.length) (hC : k < Cs.length) (hf : k < fns.length),
      ⊢[Δ, H] (fns[k]'hf).val ⦂ Ss[k]'hS ⟶ Cs[k]'hC) →
    Fun.substAll ((μ X ⨂ μ Ann) :: Ss) = X.sub (μ X ⨂ μ Ann) →
    Fun.substAll (μ Ann :: Cs) = Ann.sub (μ Ann) →
    [X.sub (μ X ⨂ μ Ann)] ⊢[Δ, H] rebStep X Ann Fun Ss Cs fns ⦂ μ Ann := by
  intro hl hty hS hT
  have hmCs : ∀ C ∈ μ Ann :: Cs, C.Closed := by
    intro C hC; rcases List.mem_cons.mp hC with rfl | hC
    · exact hAnnc
    · exact hCs C hC
  have hFw : Fun.Wf (μ Ann :: Cs).length := by simpa using hFun
  have hSs' : ∀ S ∈ (μ X ⨂ μ Ann) :: Ss, S.Closed := by
    intro S hS; rcases List.mem_cons.mp hS with rfl | hS
    · exact Typ.Wf.prod hXc hAnnc
    · exact hSs S hS
  have hlen'' : ((μ X ⨂ μ Ann) :: Ss).length = (μ Ann :: Cs).length := by simp [hlen]
  refine HasType.cons hAnnc ?_
  rw [← hT]
  refine HasType.app' (HasType.var (by rw [← hS]; rfl)) ?_
  refine HasType.apps (Ss := (μ X ⨂ μ Ann) :: Ss) (Cs := μ Ann :: Cs)
    (HasType.fmap hFw hlen'' hSs' hmCs) hlen'' (by simp [hl]) ?_
  intro k hS' hC hf
  cases k with
  | zero => exact pr2Fn_typed hXc hAnnc
  | succ k =>
      have := HasType.weaken (Γ' := [X.sub (μ X ⨂ μ Ann)])
        (hty k (by simpa using hS') (by simpa using hC) (by simpa using hf))
      simpa using this

lemma pr2_cons_closed {fns : List MVal} : (∀ f ∈ fns, f.val.Closed) →
    ∀ f ∈ pr2Fn :: fns, f.val.Closed := by
  intro hf f hfm; rcases List.mem_cons.mp hfm with rfl | hfm
  · exact pr2Fn_closed
  · exact hf f hfm

lemma rebStep_sub {X Ann Fun} {Ss Cs : List Typ} {fns : List MVal} (hf : ∀ f ∈ fns, f.val.Closed)
    (w : Term) :
    (rebStep X Ann Fun Ss Cs fns).sub w =
      Term.cons Ann (((Term.fmap Fun ((μ X ⨂ μ Ann) :: Ss) (μ Ann :: Cs)).apps
        ((pr2Fn :: fns).map Subtype.val)).app w) := by
  show Term.cons Ann ((((Term.fmap Fun ((μ X ⨂ μ Ann) :: Ss) (μ Ann :: Cs)).apps
    ((pr2Fn :: fns).map Subtype.val)).app (Term.var 0)).sub w) = _
  rw [fmap_apps_sub (pr2_cons_closed hf)]

/-- The step at a value: `cons` of the `fmap` of the functor at it. -/
lemma _root_.Eval.rebStep {X Ann Fun} {Ss Cs : List Typ} {fns : List MVal} {body : Term}
    (hb : Term.fmap Fun ((μ X ⨂ μ Ann) :: Ss) (μ Ann :: Cs) =
      Term.nlam (Cs.length + 1) (Term.lam body)) (hl : fns.length = Cs.length)
    (hf : ∀ f ∈ fns, f.val.Closed) {w r : MVal} {ε ε'} :
    (body.subs (w.val :: (pr2Fn :: fns).reverse.map Subtype.val) 0, ε) ⇓ (r, ε') →
    ((rebStep X Ann Fun Ss Cs fns).sub w.val, ε) ⇓ (MVal.cons Ann r, ε') := by
  intro R
  rw [rebStep_sub hf]
  exact .cons (Eval.fmap_apps_app hb (by simp [hl]) (pr2_cons_closed hf) (.value w.2) R)

lemma _root_.Eval.rebStep_inv {X Ann Fun} {Ss Cs : List Typ} {fns : List MVal} {body : Term}
    (hb : Term.fmap Fun ((μ X ⨂ μ Ann) :: Ss) (μ Ann :: Cs) =
      Term.nlam (Cs.length + 1) (Term.lam body)) (hl : fns.length = Cs.length)
    (hf : ∀ f ∈ fns, f.val.Closed) {w z : MVal} {ε ε'} :
    ((rebStep X Ann Fun Ss Cs fns).sub w.val, ε) ⇓ (z, ε') →
    ∃ r : MVal, z = MVal.cons Ann r ∧
      (body.subs (w.val :: (pr2Fn :: fns).reverse.map Subtype.val) 0, ε) ⇓ (r, ε') := by
  intro R
  rw [rebStep_sub hf] at R
  obtain ⟨r, rfl, R'⟩ := Eval.cons_inv R
  obtain ⟨y, ε', Ry, Rb⟩ := Eval.fmap_apps_app_inv hb (by simp [hl]) (pr2_cons_closed hf) R'
  obtain ⟨rfl, rfl⟩ := Eval.value_inv Ry
  exact ⟨r, rfl, Rb⟩

/-- The function `recur` maps over the value: `λ x. (x, recur A B s x)`. -/
def recurFn (A B : Typ) (s : Term) : MVal :=
  ⟨Term.lam (Term.pair (Term.var 0) (Term.recur A B s (Term.var 0))), IsMValue.lam⟩

lemma _root_.HasType.recurFn {H Δ} {A B : Typ} {s} : (μ A).Closed → B.Closed →
    [A.sub (μ A ⨂ B)] ⊢[Δ, H] s ⦂ B → ⊢[Δ, H] (recurFn A B s).val ⦂ μ A ⟶ μ A ⨂ B := by
  intro hAc hB Ts
  refine HasType.lam hAc (HasType.pair (HasType.var rfl) (HasType.recur hAc hB ?_ (HasType.var rfl)))
  simpa using HasType.weaken (Γ' := [μ A]) Ts

lemma recurFn_closed {A B} {s : Term} : s.ClosedAt 1 → (recurFn A B s).val.Closed :=
  fun hs => ⟨Nat.zero_lt_one, hs.mono (by omega), Nat.zero_lt_one⟩

lemma recurFn_sub {A B} {s : Term} (hs : s.ClosedAt 1) (x : MVal) :
    (Term.pair (Term.var 0) (Term.recur A B s (Term.var 0))).sub x.val =
      Term.pair x.val (Term.recur A B s x.val) := by
  simp [Term.sub, Term.subs, hs.subs_eq (le_refl 1)]

/-- The body of `λ x. (x, recur A B s x)` at a value: the pair of the
value and the fold over it. -/
lemma _root_.Eval.recurFn_body {A B} {s : Term} (hs : s.ClosedAt 1) {x r : MVal} {ε ε'} :
    (Term.recur A B s x.val, ε) ⇓ (r, ε') →
    ((Term.pair (Term.var 0) (Term.recur A B s (Term.var 0))).sub x.val, ε) ⇓
      (MVal.pair x r, ε') := by
  intro R
  rw [recurFn_sub hs]; exact .pair (.value x.property) R

lemma _root_.Eval.recurFn_app {A B} {s : Term} (hs : s.ClosedAt 1) {x r : MVal} {ε ε'} :
    (Term.recur A B s x.val, ε) ⇓ (r, ε') →
    ((recurFn A B s).val.app x.val, ε) ⇓ (MVal.pair x r, ε') :=
  fun R => .app (.value IsMValue.lam) (.value x.property) (Eval.recurFn_body hs R)

/-- `λ x. (x, recur A B s x)` applied to a value: the pair of the value
and the fold over it. -/
lemma _root_.Eval.recurFn_inv {A B} {s : Term} (hs : s.ClosedAt 1) {y z : MVal} {ε ε'} :
    ((recurFn A B s).val.app y.val, ε) ⇓ (z, ε') →
    ∃ r : MVal, z = MVal.pair y r ∧ (Term.recur A B s y.val, ε) ⇓ (r, ε') := by
  intro R
  obtain ⟨_, _, Ry, Rb⟩ := Eval.app_lam_inv R
  obtain ⟨rfl, rfl⟩ := Eval.value_inv Ry
  rw [recurFn_sub hs] at Rb
  cases Rb with
  | value V => cases V with | pair _ V => cases V
  | pair Ra Rr =>
      obtain ⟨rfl, rfl⟩ := Eval.value_inv Ra
      exact ⟨_, rfl, Rr⟩

/-- `recur` at a `cons`: `fmap` with `λ x. (x, recur A B s x)`, then the
step. -/
lemma _root_.Eval.recur_cons {A B} {s body : Term} (hs : s.ClosedAt 1)
    (hbody : Term.fmap A [μ A] [μ A ⨂ B] = Term.nlam 1 (Term.lam body)) {u w r : MVal} {ε ε' ε''} :
    (body.subs (u.val :: [(recurFn A B s).val]) 0, ε) ⇓ (w, ε') → (s.sub w.val, ε') ⇓ (r, ε'') →
    (Term.recur A B s (MVal.cons A u).val, ε) ⇓ (r, ε'') :=
  fun R₁ R₂ =>
    .recur (.value (MVal.cons A u).property) (Eval.fmap₁_app hbody (recurFn_closed hs) R₁) R₂

lemma _root_.Eval.recur_cons_inv {A B} {s body : Term} (hs : s.ClosedAt 1)
    (hbody : Term.fmap A [μ A] [μ A ⨂ B] = Term.nlam 1 (Term.lam body)) {u r : MVal} {ε ε''} :
    (Term.recur A B s (MVal.cons A u).val, ε) ⇓ (r, ε'') →
    ∃ (w : MVal) (ε' : Env), (body.subs (u.val :: [(recurFn A B s).val]) 0, ε) ⇓ (w, ε') ∧
      (s.sub w.val, ε') ⇓ (r, ε'') := by
  intro R
  cases R with
  | value h => cases h
  | recur R₀ R₁ R₂ =>
  obtain ⟨h₀, rfl⟩ := Eval.value_inv (v := MVal.cons A u) R₀
  obtain rfl := MVal.cons_inj h₀
  obtain ⟨y, ε', Ry, Rb⟩ := Eval.fmap_apps_app_inv (fns := [recurFn A B s]) hbody rfl
    (by simpa using recurFn_closed hs) R₁
  obtain ⟨rfl, rfl⟩ := Eval.value_inv Ry
  exact ⟨_, _, Rb, R₂⟩

-------------------------------
-- The bodies of `fmap`      --
-------------------------------

/-- The substitution a body of `fmap` undergoes, on a sub-`fmap` applied
to the function variables. -/
lemma fmap_apps_subs {A} {Ss Cs : List Typ} {v} {fns : List MVal} : fns.length = Cs.length →
    ((Term.fmap A Ss Cs).apps ((List.range Cs.length).map (fun i => Term.var (Cs.length - i)))).subs
      (v :: fns.reverse.map Subtype.val) 0 = (Term.fmap A Ss Cs).apps (fns.map Subtype.val) := by
  intro hl
  rw [Term.subs_apps, Term.fmap_subs, Term.fmap_fns_subs0 hl]

lemma fmap_apps_subs1 {A} {Ss Cs : List Typ} {v} {fns : List MVal} :
    fns.length = Cs.length →
    ((Term.fmap A Ss Cs).apps ((List.range Cs.length).map (fun i => Term.var (Cs.length + 1 - i)))).subs
      (v :: fns.reverse.map Subtype.val) 1 = (Term.fmap A Ss Cs).apps (fns.map Subtype.val) := by
  intro hl
  rw [Term.subs_apps, Term.fmap_subs, Term.fmap_fns_subs1 hl]

/-- The body of `fmap` at a mapped variable, with a value and the
functions substituted: the function applied to the value. -/
lemma fmap_var_subs {Cs : List Typ} {n} {v f : MVal} {fns : List MVal} : fns.length = Cs.length →
    n < Cs.length → fns[n]? = some f →
    ((Term.var (Cs.length - n)).app (Term.var 0)).subs (v.val :: fns.reverse.map Subtype.val) 0 =
      f.val.app v.val := by
  intro hl hm hf
  change Term.app ((Term.var (Cs.length - n)).subs _ 0) ((Term.var 0).subs _ 0) = _
  rw [Term.subs_var_fns0 (i := n) hl hm, Term.subs_var0, (List.getElem?_eq_some_iff.mp hf).2]

/-- The body of `fmap` at a product, with a value and the functions
substituted: the pair of the `fmap`s of the components, applied to the
projections. -/
lemma fmap_prod_subs {A1 A2} {Ss Cs : List Typ} {v : MVal} {fns : List MVal} :
    fns.length = Cs.length →
    (Term.pair (((Term.fmap A1 Ss Cs).apps
        ((List.range Cs.length).map (fun i => Term.var (Cs.length - i)))).app (Term.var 0).pr1)
      (((Term.fmap A2 Ss Cs).apps
        ((List.range Cs.length).map (fun i => Term.var (Cs.length - i)))).app (Term.var 0).pr2)).subs
      (v.val :: fns.reverse.map Subtype.val) 0 =
    Term.pair (((Term.fmap A1 Ss Cs).apps (fns.map Subtype.val)).app v.val.pr1)
      (((Term.fmap A2 Ss Cs).apps (fns.map Subtype.val)).app v.val.pr2) := by
  intro hl
  change Term.pair
    (Term.app (((Term.fmap _ Ss Cs).apps _).subs _ 0) (Term.pr1 ((Term.var 0).subs _ 0)))
    (Term.app (((Term.fmap _ Ss Cs).apps _).subs _ 0) (Term.pr2 ((Term.var 0).subs _ 0))) = _
  rw [Term.subs_var0, fmap_apps_subs hl, fmap_apps_subs hl]

/-- That body at a pair: the pair of the `fmap`s of the components. -/
lemma _root_.Eval.fmap_pair {A1 A2} {Ss Cs : List Typ} {fns : List MVal} {body₁ body₂ : Term}
    (hb₁ : Term.fmap A1 Ss Cs = Term.nlam Cs.length (Term.lam body₁))
    (hb₂ : Term.fmap A2 Ss Cs = Term.nlam Cs.length (Term.lam body₂)) (hl : fns.length = Cs.length)
    (hf : ∀ f ∈ fns, f.val.Closed) {a b r q : MVal} {ε ε' ε''} :
    (body₁.subs (a.val :: fns.reverse.map Subtype.val) 0, ε) ⇓ (r, ε') →
    (body₂.subs (b.val :: fns.reverse.map Subtype.val) 0, ε') ⇓ (q, ε'') →
    (Term.pair (((Term.fmap A1 Ss Cs).apps (fns.map Subtype.val)).app (MVal.pair a b).val.pr1)
      (((Term.fmap A2 Ss Cs).apps (fns.map Subtype.val)).app (MVal.pair a b).val.pr2), ε) ⇓
      (MVal.pair r q, ε'') :=
  fun R₁ R₂ => .pair (Eval.fmap_apps_app hb₁ hl hf (.pr1 (.value (MVal.pair a b).2)) R₁)
    (Eval.fmap_apps_app hb₂ hl hf (.pr2 (.value (MVal.pair a b).2)) R₂)

lemma _root_.Eval.fmap_pair_inv {A1 A2} {Ss Cs : List Typ} {fns : List MVal} {body₁ body₂ : Term}
    (hb₁ : Term.fmap A1 Ss Cs = Term.nlam Cs.length (Term.lam body₁))
    (hb₂ : Term.fmap A2 Ss Cs = Term.nlam Cs.length (Term.lam body₂)) (hl : fns.length = Cs.length)
    (hf : ∀ f ∈ fns, f.val.Closed) {a b z : MVal} {ε ε''} :
    (Term.pair (((Term.fmap A1 Ss Cs).apps (fns.map Subtype.val)).app (MVal.pair a b).val.pr1)
      (((Term.fmap A2 Ss Cs).apps (fns.map Subtype.val)).app (MVal.pair a b).val.pr2), ε) ⇓
      (z, ε'') →
    ∃ (r q : MVal) (ε' : Env), z = MVal.pair r q ∧
      (body₁.subs (a.val :: fns.reverse.map Subtype.val) 0, ε) ⇓ (r, ε') ∧
      (body₂.subs (b.val :: fns.reverse.map Subtype.val) 0, ε') ⇓ (q, ε'') := by
  intro R
  cases R with
  | value h => cases h with | pair h _ => cases h
  | pair R₁ R₂ =>
  obtain ⟨y, ε', Ry, Rb₁⟩ := Eval.fmap_apps_app_inv hb₁ hl hf R₁
  obtain ⟨rfl, rfl⟩ := Eval.pr1_pair_inv Ry
  obtain ⟨y', ε'', Ry', Rb₂⟩ := Eval.fmap_apps_app_inv hb₂ hl hf R₂
  obtain ⟨rfl, rfl⟩ := Eval.pr2_pair_inv Ry'
  exact ⟨_, _, _, rfl, Rb₁, Rb₂⟩

/-- The body of `fmap` at a sum, with a value and the functions
substituted: a `case` of the value, with the `fmap`s of the summands in
the branches. -/
lemma fmap_sum_subs {A1 A2} {Ss Cs : List Typ} {v : MVal} {fns : List MVal} :
    fns.length = Cs.length →
    (Term.case (Term.var 0)
      (((Term.fmap A1 Ss Cs).apps
        ((List.range Cs.length).map (fun i => Term.var (Cs.length + 1 - i)))).app (Term.var 0)).in1
      (((Term.fmap A2 Ss Cs).apps
        ((List.range Cs.length).map (fun i => Term.var (Cs.length + 1 - i)))).app (Term.var 0)).in2).subs
      (v.val :: fns.reverse.map Subtype.val) 0 =
    Term.case v.val
      (((Term.fmap A1 Ss Cs).apps (fns.map Subtype.val)).app (Term.var 0)).in1
      (((Term.fmap A2 Ss Cs).apps (fns.map Subtype.val)).app (Term.var 0)).in2 := by
  intro hl
  have hvar : ∀ {σ : List Term}, (Term.var 0).subs σ 1 = Term.var 0 := by
    intro σ; simp [Term.subs]
  change Term.case ((Term.var 0).subs _ 0)
    (Term.in1 (Term.app (((Term.fmap _ Ss Cs).apps _).subs _ 1) ((Term.var 0).subs _ 1)))
    (Term.in2 (Term.app (((Term.fmap _ Ss Cs).apps _).subs _ 1) ((Term.var 0).subs _ 1))) = _
  rw [Term.subs_var0, hvar, fmap_apps_subs1 hl, fmap_apps_subs1 hl]

/-- The `case` of `fmap` at a sum, at a value in the left summand: the
injection of the `fmap` of that summand. -/
lemma _root_.Eval.fmap_case_in1 {A1 A2} {Ss Cs : List Typ} {fns : List MVal} {body₁ : Term}
    (hb₁ : Term.fmap A1 Ss Cs = Term.nlam Cs.length (Term.lam body₁)) (hl : fns.length = Cs.length)
    (hf : ∀ f ∈ fns, f.val.Closed) {a r : MVal} {ε ε'} :
    (body₁.subs (a.val :: fns.reverse.map Subtype.val) 0, ε) ⇓ (r, ε') →
    (Term.case (MVal.in1 a).val
      (((Term.fmap A1 Ss Cs).apps (fns.map Subtype.val)).app (Term.var 0)).in1
      (((Term.fmap A2 Ss Cs).apps (fns.map Subtype.val)).app (Term.var 0)).in2, ε) ⇓
      (MVal.in1 r, ε') := by
  intro R
  refine .case1 (.value (MVal.in1 a).2) ?_
  rw [show (Term.in1 (((Term.fmap A1 Ss Cs).apps (fns.map Subtype.val)).app (Term.var 0))).sub a.val =
      Term.in1 ((((Term.fmap A1 Ss Cs).apps (fns.map Subtype.val)).app (Term.var 0)).sub a.val) from rfl,
    fmap_apps_sub hf]
  exact .in1 (Eval.fmap_apps_app hb₁ hl hf (.value a.2) R)

/-- …and in the right summand. -/
lemma _root_.Eval.fmap_case_in2 {A1 A2} {Ss Cs : List Typ} {fns : List MVal} {body₂ : Term}
    (hb₂ : Term.fmap A2 Ss Cs = Term.nlam Cs.length (Term.lam body₂)) (hl : fns.length = Cs.length)
    (hf : ∀ f ∈ fns, f.val.Closed) {b r : MVal} {ε ε'} :
    (body₂.subs (b.val :: fns.reverse.map Subtype.val) 0, ε) ⇓ (r, ε') →
    (Term.case (MVal.in2 b).val
      (((Term.fmap A1 Ss Cs).apps (fns.map Subtype.val)).app (Term.var 0)).in1
      (((Term.fmap A2 Ss Cs).apps (fns.map Subtype.val)).app (Term.var 0)).in2, ε) ⇓
      (MVal.in2 r, ε') := by
  intro R
  refine .case2 (.value (MVal.in2 b).2) ?_
  rw [show (Term.in2 (((Term.fmap A2 Ss Cs).apps (fns.map Subtype.val)).app (Term.var 0))).sub b.val =
      Term.in2 ((((Term.fmap A2 Ss Cs).apps (fns.map Subtype.val)).app (Term.var 0)).sub b.val) from rfl,
    fmap_apps_sub hf]
  exact .in2 (Eval.fmap_apps_app hb₂ hl hf (.value b.2) R)

/-- The converse of `Eval.fmap_case_in1`. -/
lemma _root_.Eval.fmap_case_in1_inv {A1 A2} {Ss Cs : List Typ} {fns : List MVal} {body₁ : Term}
    (hb₁ : Term.fmap A1 Ss Cs = Term.nlam Cs.length (Term.lam body₁)) (hl : fns.length = Cs.length)
    (hf : ∀ f ∈ fns, f.val.Closed) {a z : MVal} {ε ε'} :
    (Term.case (MVal.in1 a).val
      (((Term.fmap A1 Ss Cs).apps (fns.map Subtype.val)).app (Term.var 0)).in1
      (((Term.fmap A2 Ss Cs).apps (fns.map Subtype.val)).app (Term.var 0)).in2, ε) ⇓ (z, ε') →
    ∃ r : MVal, z = MVal.in1 r ∧ (body₁.subs (a.val :: fns.reverse.map Subtype.val) 0, ε) ⇓ (r, ε') := by
  intro R
  cases R with
  | value h => cases h
  | case2 Rs _ =>
      obtain ⟨h, -⟩ := Eval.value_inv (v := MVal.in1 a) Rs
      cases congrArg Subtype.val h
  | case1 Rs Rb =>
  obtain ⟨h, rfl⟩ := Eval.value_inv (v := MVal.in1 a) Rs
  obtain rfl := MVal.in1_inj h
  rw [show (Term.in1 (((Term.fmap A1 Ss Cs).apps (fns.map Subtype.val)).app (Term.var 0))).sub a.val =
      Term.in1 ((((Term.fmap A1 Ss Cs).apps (fns.map Subtype.val)).app (Term.var 0)).sub a.val) from rfl,
    fmap_apps_sub hf] at Rb
  obtain ⟨r, rfl, Rb'⟩ := Eval.in1_inv Rb
  obtain ⟨y, ε', Ry, Rb₁⟩ := Eval.fmap_apps_app_inv hb₁ hl hf Rb'
  obtain ⟨rfl, rfl⟩ := Eval.value_inv Ry
  exact ⟨r, rfl, Rb₁⟩

/-- The converse of `Eval.fmap_case_in2`. -/
lemma _root_.Eval.fmap_case_in2_inv {A1 A2} {Ss Cs : List Typ} {fns : List MVal} {body₂ : Term}
    (hb₂ : Term.fmap A2 Ss Cs = Term.nlam Cs.length (Term.lam body₂)) (hl : fns.length = Cs.length)
    (hf : ∀ f ∈ fns, f.val.Closed) {b z : MVal} {ε ε'} :
    (Term.case (MVal.in2 b).val
      (((Term.fmap A1 Ss Cs).apps (fns.map Subtype.val)).app (Term.var 0)).in1
      (((Term.fmap A2 Ss Cs).apps (fns.map Subtype.val)).app (Term.var 0)).in2, ε) ⇓ (z, ε') →
    ∃ r : MVal, z = MVal.in2 r ∧ (body₂.subs (b.val :: fns.reverse.map Subtype.val) 0, ε) ⇓ (r, ε') := by
  intro R
  cases R with
  | value h => cases h
  | case1 Rs _ =>
      obtain ⟨h, -⟩ := Eval.value_inv (v := MVal.in2 b) Rs
      cases congrArg Subtype.val h
  | case2 Rs Rb =>
  obtain ⟨h, rfl⟩ := Eval.value_inv (v := MVal.in2 b) Rs
  obtain rfl := MVal.in2_inj h
  rw [show (Term.in2 (((Term.fmap A2 Ss Cs).apps (fns.map Subtype.val)).app (Term.var 0))).sub b.val =
      Term.in2 ((((Term.fmap A2 Ss Cs).apps (fns.map Subtype.val)).app (Term.var 0)).sub b.val) from rfl,
    fmap_apps_sub hf] at Rb
  obtain ⟨r, rfl, Rb'⟩ := Eval.in2_inv Rb
  obtain ⟨y, ε', Ry, Rb₂⟩ := Eval.fmap_apps_app_inv hb₂ hl hf Rb'
  obtain ⟨rfl, rfl⟩ := Eval.value_inv Ry
  exact ⟨r, rfl, Rb₂⟩

end Equality
