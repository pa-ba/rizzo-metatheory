import Rizzo.TypeSubstitution

open Typ

abbrev Chan := Nat
abbrev Loc := Nat

-------------------------------
-- The syntax of Rizzo terms --
-- (s, t in Fig. 1)          --
-------------------------------


inductive Term : Type where
  | unit : Term
  | pair : Term → Term → Term
  | in1 : Term → Term
  | in2 : Term → Term
  | lam : Term → Term
  | app : Term → Term → Term
  | case : Term → Term → Term → Term
  | pr1 : Term → Term
  | pr2 : Term → Term
  | var : Nat → Term
  | delay : Term → Term
  | never : Term
  | wait : Term → Term
  | newchan : Typ → Term
  | chan : Chan → Term
  | select : Term → Term → Term
  | appE : Term → Term → Term
  | appA : Term → Term → Term
  | head : Term → Term
  | tail : Term → Term
  | sig : Typ → Term → Term → Term
  | cons : Typ → Term → Term
  | recur : Typ → Typ → Term → Term → Term
  | loc : Loc → Term
  | watch : Term → Term
  | fix : Term → Term
deriving DecidableEq

abbrev Subs := List Term


abbrev Term.x₀ : Term := var 0
abbrev Term.x₁ : Term := var 1
abbrev Term.x₂ : Term := var 2

open Term


/-- `let x = e in b`, encoded as `(λx. b) e`. -/
def Term.letIn (e b : Term) : Term := (lam b).app e

def Term.smap (B : Typ) : Term :=
  lam (fix (lam ((x₂.app x₀.head).sig B (x₁.appE x₀.tail))))

-- `nlam n t` wraps `t` in `n` lambdas
def Term.nlam : Nat → Term → Term
  | 0, t => t
  | n+1, t => lam (Term.nlam n t)

def Term.apps (f : Term) : List Term → Term
  | [] => f
  | a :: as => Term.apps (f.app a) as

theorem Term.apps_concat {f : Term} {as a} : f.apps (as ++ [a]) = (f.apps as).app a := by
  induction as generalizing f with
  | nil => rfl
  | cons _ _ ih => exact ih

------------------------------------------------------------------
-- Machine values, i.e. values produced by evaluation semantics --
-- (p, q in the grammar in sect. 4)                           --
------------------------------------------------------------------

inductive IsMValue : Term → Prop
| unit : IsMValue .unit
| loc : IsMValue (loc l)
| chan : IsMValue (chan κ)
| lam : IsMValue (lam t)
| in1 : IsMValue t → IsMValue (in1 t)
| in2 : IsMValue t → IsMValue (in2 t)
| pair : IsMValue s → IsMValue t → IsMValue (pair s t)
| wait : IsMValue (wait (chan κ))
| appE : IsMValue s → IsMValue t → IsMValue (appE s t)
| delay : IsMValue (delay t)
| never : IsMValue never
| tail : IsMValue (tail (loc l))
| select : IsMValue s → IsMValue t → IsMValue (select s t)
| cons : IsMValue t → IsMValue (cons A t)
| watch : IsMValue (watch (loc l))

/-- The parts of a machine value are machine values. -/
theorem IsMValue.pair_fst {a b} : IsMValue (Term.pair a b) → IsMValue a := by
  intro h; cases h; assumption
theorem IsMValue.pair_snd {a b} : IsMValue (Term.pair a b) → IsMValue b := by
  intro h; cases h; assumption
theorem IsMValue.in1_inv {a} : IsMValue (Term.in1 a) → IsMValue a := by
  intro h; cases h; assumption
theorem IsMValue.in2_inv {a} : IsMValue (Term.in2 a) → IsMValue a := by
  intro h; cases h; assumption
theorem IsMValue.cons_inv {A a} : IsMValue (Term.cons A a) → IsMValue a := by
  intro h; cases h; assumption
theorem IsMValue.appE_snd {a b} : IsMValue (Term.appE a b) → IsMValue b := by
  intro h; cases h; assumption
theorem IsMValue.tail_inv {a} : IsMValue (Term.tail a) → IsMValue a := by
  intro h; cases h; exact IsMValue.loc
theorem IsMValue.tail_loc {a} : IsMValue (Term.tail a) → ∃ l, a = Term.loc l := by
  intro h; cases h; exact ⟨_, rfl⟩
theorem IsMValue.select_fst {a b} : IsMValue (Term.select a b) → IsMValue a := by
  intro h; cases h; assumption
theorem IsMValue.select_snd {a b} : IsMValue (Term.select a b) → IsMValue b := by
  intro h; cases h; assumption

lemma IsMValue.nlam_lam : IsMValue (Term.nlam n (Term.lam t)) := by
  cases n <;> simp [Term.nlam] <;> exact IsMValue.lam

@[simp]
lemma IsMValue.smap : IsMValue (smap B) := by
  simp[Term.smap]; constructor

abbrev MVal := {t : Term // IsMValue t}

namespace MVal

def pair (u v : MVal) : MVal := ⟨ Term.pair (u.val) (v.val) , IsMValue.pair u.property v.property⟩
def unit : MVal := ⟨ Term.unit, IsMValue.unit ⟩
def loc (l : Loc) : MVal := ⟨ Term.loc l, IsMValue.loc ⟩
def chan (κ : Chan) : MVal := ⟨ Term.chan κ, IsMValue.chan⟩
def lam (t : Term) : MVal := ⟨ Term.lam t, IsMValue.lam ⟩
def in1 (v : MVal) : MVal := ⟨ Term.in1 v.val, IsMValue.in1 v.property ⟩
def in2 (v : MVal) : MVal := ⟨ Term.in2 v.val, IsMValue.in2 v.property ⟩
def wait (κ : Chan) : MVal := ⟨ Term.wait (Term.chan κ), IsMValue.wait ⟩
def appE (u v : MVal) : MVal := ⟨ Term.appE (u.val) (v.val) , IsMValue.appE u.property v.property⟩
def delay (t : Term) : MVal := ⟨ Term.delay t, IsMValue.delay ⟩
def never : MVal := ⟨ Term.never, IsMValue.never ⟩
def tail (l : Loc) : MVal := ⟨ Term.tail (Term.loc l), IsMValue.tail ⟩
def select (u v : MVal) : MVal := ⟨ Term.select (u.val) (v.val) , IsMValue.select u.property v.property⟩
def cons (A : Typ) (v : MVal) : MVal := ⟨ Term.cons A v.val, IsMValue.cons v.property ⟩
def watch (l : Loc) : MVal := ⟨Term.watch (Term.loc l), IsMValue.watch⟩

end MVal

------------------------
-- Definition of fmap --
-- (bottom of Fig. 7) --
------------------------

-- `fmap A Ss Cs`: the action of `A` on one function per free variable `i`, from `Ss[i]`
-- to `Cs[i]`; the identity at closed `A` (tested by `Typ.wfB`, cheap for the kernel).
-- `Ss` annotates the `recur` at a nested μ.
def Term.fmap (A : Typ) (Ss Cs : List Typ) : Term :=
  let m := Cs.length
  let fns : List Term := (List.range m).map (fun i => var (m - i))
  let fns1 : List Term := (List.range m).map (fun i => var (m + 1 - i))
  let fns2 : List Term := lam (x₀.pr2) :: fns1
  nlam m (lam (if A.wfB 0 then x₀ else match A with
    | Typ.var i => if i < m then (var (m - i)).app x₀ else x₀
    | 𝟭 => x₀
    | A1 ⨂ A2 =>
        (((fmap A1 Ss Cs).apps fns).app x₀.pr1).pair
        (((fmap A2 Ss Cs).apps fns).app x₀.pr2)
    | A1 ⨁ A2 =>
        x₀.case
          (((fmap A1 Ss Cs).apps fns1).app x₀).in1
          (((fmap A2 Ss Cs).apps fns1).app x₀).in2
    | _ ⟶ A2 =>
        lam (((fmap A2 Ss Cs).apps fns1).app (x₁.app x₀))
    | Ⓐ _ => x₀
    | Ⓔ _ => x₀
    | Typ.sig A' =>
        ((smap (A'.substAll Cs)).app ((fmap A' Ss Cs).apps fns)).app x₀
    | μ A' =>
        let F := A'.muBody Ss
        let A'' := A'.muBody Cs
        recur F (μ A'')
          (cons A'' (((fmap A' ((μ F ⨂ μ A'') :: Ss.map (Typ.shift 0))
            (μ A'' :: Cs.map (Typ.shift 0))).apps fns2).app x₀)) x₀
    | _ => x₀
  ))

-- `fmap₁ A B C : (B ⟶ C) ⟶ A[0 := B] ⟶ A[0 := C]`
def Term.fmap₁ (A B C : Typ) : Term := Term.fmap A [B] [C]

/-! The equations of `fmap` -/

lemma Term.fmap_closed {A : Typ} (h : A.Closed) (Ss Cs : List Typ) :
    fmap A Ss Cs = nlam Cs.length (lam x₀) := by
  rw [Term.fmap.eq_def]; simp only [Typ.wfB_iff.mpr h, ite_true]

private lemma Typ.wfB_open {A : Typ} (h : ¬ A.Closed) : A.wfB 0 = false :=
  Typ.wfB_eq_false_iff.mpr h

lemma Term.fmap_unit (Ss Cs : List Typ) : fmap 𝟭 Ss Cs = nlam Cs.length (lam x₀) :=
  Term.fmap_closed .unit Ss Cs

lemma Term.fmap_var {i : Nat} (Ss Cs : List Typ) :
    fmap (Typ.var i) Ss Cs =
      nlam Cs.length (lam (if i < Cs.length then (var (Cs.length - i)).app x₀ else x₀)) := by
  rw [Term.fmap.eq_def]
  simp only [Typ.wfB, Nat.not_lt_zero, decide_false, Bool.false_eq_true, ite_false]

lemma Term.fmap_prod {A1 A2 : Typ} (h : ¬ (A1 ⨂ A2).Closed) (Ss Cs : List Typ) :
    fmap (A1 ⨂ A2) Ss Cs = nlam Cs.length (lam
      ((((fmap A1 Ss Cs).apps ((List.range Cs.length).map (fun i => var (Cs.length - i)))).app
          x₀.pr1).pair
        (((fmap A2 Ss Cs).apps ((List.range Cs.length).map (fun i => var (Cs.length - i)))).app
          x₀.pr2))) := by
  rw [Term.fmap.eq_def]; simp only [Typ.wfB_open h, Bool.false_eq_true, ite_false]

lemma Term.fmap_sum {A1 A2 : Typ} (h : ¬ (A1 ⨁ A2).Closed) (Ss Cs : List Typ) :
    fmap (A1 ⨁ A2) Ss Cs = nlam Cs.length (lam
      (x₀.case
        (((fmap A1 Ss Cs).apps ((List.range Cs.length).map (fun i => var (Cs.length + 1 - i)))).app
          x₀).in1
        (((fmap A2 Ss Cs).apps ((List.range Cs.length).map (fun i => var (Cs.length + 1 - i)))).app
          x₀).in2)) := by
  rw [Term.fmap.eq_def]; simp only [Typ.wfB_open h, Bool.false_eq_true, ite_false]

lemma Term.fmap_arr {A1 A2 : Typ} (h : ¬ (A1 ⟶ A2).Closed) (Ss Cs : List Typ) :
    fmap (A1 ⟶ A2) Ss Cs = nlam Cs.length (lam (lam
      (((fmap A2 Ss Cs).apps ((List.range Cs.length).map (fun i => var (Cs.length + 1 - i)))).app
        (x₁.app x₀)))) := by
  rw [Term.fmap.eq_def]; simp only [Typ.wfB_open h, Bool.false_eq_true, ite_false]

lemma Term.fmap_delayA {A : Typ} (Ss Cs : List Typ) :
    fmap (Ⓐ A) Ss Cs = nlam Cs.length (lam x₀) := by
  rw [Term.fmap.eq_def]; split <;> rfl

lemma Term.fmap_delayE {A : Typ} (Ss Cs : List Typ) :
    fmap (Ⓔ A) Ss Cs = nlam Cs.length (lam x₀) := by
  rw [Term.fmap.eq_def]; split <;> rfl

lemma Term.fmap_chan {A : Typ} (Ss Cs : List Typ) :
    fmap (Typ.chan A) Ss Cs = nlam Cs.length (lam x₀) := by
  rw [Term.fmap.eq_def]; split <;> rfl

lemma Term.fmap_sig {A' : Typ} (h : ¬ (Typ.sig A').Closed) (Ss Cs : List Typ) :
    fmap (Typ.sig A') Ss Cs = nlam Cs.length (lam
      (((smap (A'.substAll Cs)).app
        ((fmap A' Ss Cs).apps ((List.range Cs.length).map (fun i => var (Cs.length - i))))).app
        x₀)) := by
  rw [Term.fmap.eq_def]; simp only [Typ.wfB_open h, Bool.false_eq_true, ite_false]

lemma Term.fmap_mu {A' : Typ} (h : ¬ (μ A').Closed) (Ss Cs : List Typ) :
    fmap (μ A') Ss Cs = nlam Cs.length (lam
      (recur (A'.muBody Ss) (μ (A'.muBody Cs))
        (cons (A'.muBody Cs)
          (((fmap A' ((μ (A'.muBody Ss) ⨂ μ (A'.muBody Cs)) :: Ss.map (Typ.shift 0))
              (μ (A'.muBody Cs) :: Cs.map (Typ.shift 0))).apps
            (lam (x₀.pr2) ::
              (List.range Cs.length).map (fun i => var (Cs.length + 1 - i)))).app x₀))
        x₀)) := by
  rw [Term.fmap.eq_def]; simp only [Typ.wfB_open h, Bool.false_eq_true, ite_false]

@[simp]
lemma IsMValue.fmap : IsMValue (fmap A Ss Cs) := by
  unfold Term.fmap; exact IsMValue.nlam_lam
@[simp]
lemma IsMValue.fmap₁ : IsMValue (fmap₁ A B C) := by
  simp only [Term.fmap₁]; exact IsMValue.fmap

def MVal.fmap₁ (A B C : Typ) : MVal := ⟨Term.fmap₁ A B C, IsMValue.fmap₁⟩

----------------------------------------------------------------------
-- Values, i.e values produced by the reactive evaluation semantics --
-- (v, w in Fig. 1)
----------------------------------------------------------------------

inductive IsValue : Term → Prop
| unit : IsValue .unit
| chan : IsValue (chan κ)
| lam : IsValue (lam t)
| in1 : IsValue t → IsValue (in1 t)
| in2 : IsValue t → IsValue (in2 t)
| pair : IsValue s → IsValue t → IsValue (pair s t)
| wait : IsValue (wait (chan κ))
| appE : IsValue s → IsValue t → IsValue (appE s t)
| delay : IsValue (delay t)
| never : IsValue never
| select : IsValue s → IsValue t → IsValue (select s t)
| cons : IsValue t → IsValue (cons A t)
| watch : IsValue t → IsValue (watch t)
| sig : IsValue v → IsValue w → IsValue (sig A v w)
