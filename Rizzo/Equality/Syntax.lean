import Rizzo.Equality.Shift
import Rizzo.Equality.Usage

/-!
The syntactic side conditions of the theory's rules: the usage of a
variable in a term, the duplicability of a term, and strengthening.
-/

open Term

-------------------------
-- Polynomial functors --
-------------------------

/-- `A.PolyAt strong`: every `Sig` in `A` lies within a closed type, and
if `strong` so does the codomain of every function type. -/
def Typ.PolyAt (strong : Bool) : Typ → Prop
  | .sig A => A.Closed
  | _ ⟶ B => bif strong then B.Closed else True
  | μ A => (μ A).Closed ∨ A.PolyAt strong
  | A ⨂ B | A ⨁ B => A.PolyAt strong ∧ B.PolyAt strong
  | _ => True

def Typ.PolyAt.decidable (strong : Bool) : (A : Typ) → Decidable (A.PolyAt strong)
  | .sig A => decidable_of_iff (A.wfB 0 = true) Typ.wfB_iff
  | _ ⟶ B =>
      match strong with
      | true => decidable_of_iff (B.wfB 0 = true) Typ.wfB_iff
      | false => isTrue trivial
  | μ A =>
      haveI := Typ.PolyAt.decidable strong A
      decidable_of_iff ((μ A).wfB 0 = true ∨ A.PolyAt strong) (by rw [Typ.wfB_iff]; rfl)
  | A ⨂ B | A ⨁ B =>
      haveI := Typ.PolyAt.decidable strong A; haveI := Typ.PolyAt.decidable strong B
      decidable_of_iff (A.PolyAt strong ∧ B.PolyAt strong) Iff.rfl
  | 𝟭 | .var _ | Ⓐ _ | Ⓔ _ | .chan _ => isTrue trivial

/-- A polynomial type: every `Sig` lies within a closed type or a function
type, so `fmap` at it allocates no signal (it copies signals by `smap`
only at an open `Sig`). E.g. `𝟭 ⨁ (Sig Nat ⨂ α)` and `𝟭 ⨁ (Nat ⟶ α)`
are polynomial, `𝟭 ⨁ Sig α` is not. -/
abbrev Typ.Polynomial : Typ → Prop := Typ.PolyAt false

/-- A strongly polynomial type: every `Sig` and every function type lies
within a closed type, so `fmap` at it applies its functions only now and
`recur` over it runs its step at no later tick. E.g. `𝟭 ⨁ ((Nat ⟶ Nat) ⨂ α)`
is strongly polynomial, `𝟭 ⨁ (Nat ⟶ α)` is not. -/
abbrev Typ.StronglyPolynomial : Typ → Prop := Typ.PolyAt true

instance Typ.Polynomial.decidable (A : Typ) : Decidable A.Polynomial :=
  Typ.PolyAt.decidable false A

instance Typ.StronglyPolynomial.decidable (A : Typ) : Decidable A.StronglyPolynomial :=
  Typ.PolyAt.decidable true A

/-- `Ⓔ`-free: no `Ⓔ` occurs; there owned equality is equality. -/
def Typ.DelayEFree : Typ → Prop
  | Ⓔ _ => False
  | A ⨂ B | A ⨁ B | A ⟶ B => A.DelayEFree ∧ B.DelayEFree
  | Ⓐ A | .sig A | μ A | .chan A => A.DelayEFree
  | 𝟭 | .var _ => True

instance Typ.DelayEFree.decidable : (A : Typ) → Decidable A.DelayEFree
  | Ⓔ _ => isFalse fun h => h
  | A ⨂ B | A ⨁ B | A ⟶ B =>
      haveI := Typ.DelayEFree.decidable A; haveI := Typ.DelayEFree.decidable B
      decidable_of_iff (A.DelayEFree ∧ B.DelayEFree) Iff.rfl
  | Ⓐ A | .sig A | μ A | .chan A =>
      haveI := Typ.DelayEFree.decidable A
      decidable_of_iff A.DelayEFree Iff.rfl
  | 𝟭 | .var _ => isTrue trivial

lemma Typ.DelayEFree.shift {A : Typ} : A.DelayEFree → ∀ {c}, (A.shift c).DelayEFree := by
  intro h
  induction A with
  | var i => intro c; simp only [Typ.shift]; split <;> trivial
  | delayE => exact h.elim
  | prod A B ihA ihB | sum A B ihA ihB | arr A B ihA ihB => intro c; exact ⟨ihA h.1, ihB h.2⟩
  | delayA A ih | sig A ih | mu A ih | chan A ih => intro c; exact ih h
  | unit => intro c; trivial

/-- Substituting an `Ⓔ`-free type keeps a type `Ⓔ`-free. -/
lemma Typ.DelayEFree.subAt {A B : Typ} : A.DelayEFree → B.DelayEFree →
    ∀ {k}, (A.subAt k B).DelayEFree := by
  intro h hB
  induction A generalizing B with
  | var i => intro k; simp only [Typ.subAt]; split; exacts [hB, by split <;> trivial]
  | delayE => exact h.elim
  | prod A C ihA ihC | sum A C ihA ihC | arr A C ihA ihC => intro k; exact ⟨ihA h.1 hB, ihC h.2 hB⟩
  | delayA A ih | sig A ih | chan A ih => intro k; exact ih h hB
  | mu A ih => intro k; exact ih h hB.shift
  | unit => intro k; trivial

/-- The unfolding of an `Ⓔ`-free μ-type is `Ⓔ`-free. -/
lemma Typ.DelayEFree.mu_sub {F : Typ} : (μ F).DelayEFree → (F.sub (μ F)).DelayEFree :=
  fun h => Typ.DelayEFree.subAt (A := F) h h

/-- A closed type is (strongly) polynomial. -/
lemma Typ.PolyAt.of_closed {strong} {A : Typ} : A.Closed → A.PolyAt strong := by
  intro h
  induction A with
  | sig A _ => cases h with | sig h => exact h
  | arr A B _ _ => cases h with | arr _ hB => cases strong <;> [trivial; exact hB]
  | mu A _ => exact .inl h
  | prod A B ihA ihB => cases h with | prod hA hB => exact ⟨ihA hA, ihB hB⟩
  | sum A B ihA ihB => cases h with | sum hA hB => exact ⟨ihA hA, ihB hB⟩
  | _ => trivial

/-- Substituting closed types and variables keeps a type (strongly) polynomial. -/
lemma Typ.PolyAt.substAll {strong} {A : Typ} : A.PolyAt strong →
    ∀ {L : List Typ}, (∀ T ∈ L, T.Closed ∨ ∃ n, T = .var n) → (A.substAll L).PolyAt strong := by
  intro h
  induction A with
  | var i =>
      intro L hL
      simp only [Typ.substAll, List.getD_eq_getElem?_getD]
      cases e : L[i]? with
      | none => trivial
      | some T =>
          rcases hL T (List.mem_of_getElem? e) with hT | ⟨n, rfl⟩
          · exact Typ.PolyAt.of_closed hT
          · trivial
  | sig A _ =>
      intro L _
      show (A.substAll L).Closed
      rw [Typ.substAll_closed h L]; exact h
  | arr A B _ _ =>
      intro L _
      cases strong
      · trivial
      · show (B.substAll L).Closed
        rw [Typ.substAll_closed h L]; exact h
  | mu A ih =>
      intro L hL
      rcases h with h | h
      · exact .inl (by show ((μ A).substAll L).Closed; rw [Typ.substAll_closed h L]; exact h)
      · refine .inr (ih h ?_)
        intro T hT
        rcases List.mem_cons.mp hT with rfl | hT
        · exact .inr ⟨0, rfl⟩
        · obtain ⟨T', hT', rfl⟩ := List.mem_map.mp hT
          rcases hL T' hT' with hc | ⟨n, rfl⟩
          · exact .inl (by rw [hc.shift_ge (Nat.zero_le _)]; exact hc)
          · exact .inr ⟨n + 1, by simp [Typ.shift]⟩
  | prod A B ihA ihB | sum A B ihA ihB => intro L hL; exact ⟨ihA h.1 hL, ihB h.2 hL⟩
  | _ => intro L _; trivial

------------------
-- Stable terms --
------------------

/-- `t.Stable n`: `t` is *stable* as the function of an application to `n`
arguments, i.e. of dup `Ω` (`Term.dup_eq_thunk_iff`). It reads no
signal and allocates nothing but signals `s :: never`; by β and unfolding
fixed points it reduces to a `Term.StableVal` (`Term.Stable.reduce`). -/
inductive Term.Stable : Nat → Term → Prop
  | var : Stable 0 (var x)
  | unit : Stable 0 unit
  | chan : Stable 0 (chan κ)
  | never : Stable 0 never
  | delay : Stable 0 (delay t)
  | lam0 : Stable 0 (lam t)
  | lam : Stable n b → Stable (n + 1) (lam b)
  | app : Stable (n + 1) s → Stable 0 t → Stable n (app s t)
  | fix : Stable n b → Stable n (fix b)
  | case : Stable 0 t → Stable n b₁ → Stable n b₂ → Stable n (case t b₁ b₂)
  | in1 : Stable 0 t → Stable 0 (in1 t)
  | in2 : Stable 0 t → Stable 0 (in2 t)
  | cons : Stable 0 t → Stable 0 (cons A t)
  | pair : Stable 0 s → Stable 0 t → Stable 0 (pair s t)
  | select : Stable 0 s → Stable 0 t → Stable 0 (select s t)
  | appE : Stable 0 s → Stable 0 t → Stable 0 (appE s t)
  | wait : Stable 0 t → Stable 0 (wait t)
  | tail : Stable 0 t → Stable 0 (tail t)
  | watch : Stable 0 t → Stable 0 (watch t)
  | pr1 : Stable 0 t → Stable 0 (pr1 t)
  | pr2 : Stable 0 t → Stable 0 (pr2 t)
  | appA : Stable 0 s → Stable 0 t → Stable 0 (appA s t)
  -- a signal that is never updated: a copy allocated later holds the same
  | sig : Stable 0 s → Stable 0 (sig A s never)
  | recur : F.Polynomial → Stable 0 s → Stable 0 t → Stable 0 (recur F B s t)

/-- A stable function of `n + 1` arguments is one of `n` arguments. -/
lemma Term.Stable.pred {t : Term} {n} : t.Stable (n + 1) → t.Stable n := by
  intro S
  generalize hm : n + 1 = m at S
  induction S generalizing n with
  | lam _ ih =>
      cases n with
      | zero => exact .lam0
      | succ k => exact .lam (ih (by omega))
  | app _ S₂ ih₁ _ => exact .app (ih₁ (by omega)) S₂
  | fix _ ih => exact .fix (ih hm)
  | case S₀ _ _ _ ih₁ ih₂ => exact .case S₀ (ih₁ hm) (ih₂ hm)
  | _ => omega

/-- A *stable value*: a stable term that applies no function and unfolds
no fixed point. No context tells it from a copy evaluated later, or from
several, so β at it holds however its variable is used. -/
inductive Term.StableVal : Term → Prop
  | var : StableVal (var x)
  | unit : StableVal unit
  | chan : StableVal (chan κ)
  | lam : StableVal (lam t)
  | never : StableVal never
  | delay : StableVal (delay t)
  | in1 : StableVal t → StableVal (in1 t)
  | in2 : StableVal t → StableVal (in2 t)
  | pair : StableVal s → StableVal t → StableVal (pair s t)
  | select : StableVal s → StableVal t → StableVal (select s t)
  | appE : StableVal s → StableVal t → StableVal (appE s t)
  | cons : StableVal t → StableVal (cons A t)
  | wait : StableVal t → StableVal (wait t)
  | tail : StableVal t → StableVal (tail t)
  | watch : StableVal t → StableVal (watch t)
  | pr1 : StableVal t → StableVal (pr1 t)
  | pr2 : StableVal t → StableVal (pr2 t)
  | appA : StableVal s → StableVal t → StableVal (appA s t)
  | case : StableVal t → StableVal b₁ → StableVal b₂ → StableVal (case t b₁ b₂)
  | sig : StableVal s → StableVal (sig A s never)
  | recur : F.Polynomial → StableVal s → StableVal t → StableVal (recur F B s t)

/-- Weakening a stable value gives a stable value. -/
lemma Term.StableVal.shift {t : Term} : t.StableVal → ∀ {c}, (t.shift c).StableVal := by
  intro S
  induction S <;> intro c <;> simp only [Term.shift]
  all_goals first
    | (constructor <;> apply_assumption)
    | (split <;> constructor)

/-- Substituting a stable value into a stable value gives a stable value. -/
lemma Term.StableVal.inst {t u : Term} : t.StableVal → u.StableVal →
    ∀ {k}, (t.inst k u).StableVal := by
  intro S U
  induction S generalizing u <;> intro k <;> simp only [Term.inst]
  case var x =>
    split
    · constructor
    · split
      · exact U
      · constructor
  case case ih ih₁ ih₂ => exact .case (ih U) (ih₁ U.shift) (ih₂ U.shift)
  case recur hF _ _ ihs iht => exact .recur hF (ihs U.shift) (iht U)
  all_goals constructor <;> apply_assumption <;> exact U

/-- A stable value as the function of an application to `n` arguments:
`λ`s and `case`s of stable values around a stable value. -/
inductive Term.StableValAt : Nat → Term → Prop
  | val : StableVal t → StableValAt 0 t
  | lam : StableValAt n b → StableValAt (n + 1) (lam b)
  | case : StableVal s → StableValAt (n + 1) b₁ → StableValAt (n + 1) b₂ →
      StableValAt (n + 1) (case s b₁ b₂)

/-- A stable value as the function of no arguments is a stable value. -/
lemma Term.StableValAt.stableVal {t : Term} : t.StableValAt 0 → t.StableVal
  | .val S => S

/-- A `case` of a stable value with branches in `StableValAt n` is in it, at any `n`. -/
lemma Term.StableValAt.case' {s b₁ b₂ : Term} {n} : s.StableVal →
    b₁.StableValAt n → b₂.StableValAt n → (Term.case s b₁ b₂).StableValAt n :=
  fun S => match n with
  | 0 => fun S₁ S₂ => .val (.case S S₁.stableVal S₂.stableVal)
  | _ + 1 => fun S₁ S₂ => .case S S₁ S₂

/-- Substituting a stable value keeps `StableValAt n`. -/
lemma Term.StableValAt.inst {u : Term} (U : u.StableVal) {n} {t : Term} {k} :
    t.StableValAt n → (t.inst k u).StableValAt n := by
  intro S
  induction S generalizing u k with
  | val S => exact .val (S.inst U)
  | lam _ ih => exact .lam (ih U.shift)
  | case Ss _ _ ih₁ ih₂ => exact .case (Ss.inst U) (ih₁ U.shift) (ih₂ U.shift)

/-- Induction on terms in which a `let` `(λ x . b) t` is a former of its
own, with parts `b` and `t`, as `Term.usage` sees it. -/
@[elab_as_elim]
theorem Term.letInduction {motive : Term → Prop}
    (var : ∀ x, motive (Term.var x)) (unit : motive Term.unit) (never : motive Term.never)
    (newchan : ∀ A, motive (Term.newchan A)) (chan : ∀ κ, motive (Term.chan κ))
    (loc : ∀ l, motive (Term.loc l))
    (in1 : ∀ t, motive t → motive (Term.in1 t)) (in2 : ∀ t, motive t → motive (Term.in2 t))
    (pr1 : ∀ t, motive t → motive (Term.pr1 t)) (pr2 : ∀ t, motive t → motive (Term.pr2 t))
    (wait : ∀ t, motive t → motive (Term.wait t))
    (watch : ∀ t, motive t → motive (Term.watch t))
    (head : ∀ t, motive t → motive (Term.head t)) (tail : ∀ t, motive t → motive (Term.tail t))
    (cons : ∀ A t, motive t → motive (Term.cons A t))
    (letIn : ∀ b t, motive b → motive t → motive (Term.app (Term.lam b) t))
    (app : ∀ s t, (∀ b, s ≠ Term.lam b) → motive s → motive t → motive (Term.app s t))
    (pair : ∀ s t, motive s → motive t → motive (Term.pair s t))
    (select : ∀ s t, motive s → motive t → motive (Term.select s t))
    (appE : ∀ s t, motive s → motive t → motive (Term.appE s t))
    (appA : ∀ s t, motive s → motive t → motive (Term.appA s t))
    (sig : ∀ A s t, motive s → motive t → motive (Term.sig A s t))
    (case : ∀ t b₁ b₂, motive t → motive b₁ → motive b₂ → motive (Term.case t b₁ b₂))
    (recur : ∀ F B s t, motive s → motive t → motive (Term.recur F B s t))
    (delay : ∀ t, motive t → motive (Term.delay t))
    (lam : ∀ b, motive b → motive (Term.lam b)) (fix : ∀ b, motive b → motive (Term.fix b))
    (t : Term) : motive t := by
  -- a `λ` also gives its body, for the `let` it may be the function of
  suffices h : motive t ∧ ∀ b, t = Term.lam b → motive b from h.1
  induction t with
  | lam b ih => exact ⟨lam b ih.1, fun _ e => by cases e; exact ih.1⟩
  | app s t ihs iht =>
      refine ⟨?_, fun _ e => by cases e⟩
      cases s with
      | lam b => exact letIn b t (ihs.2 b rfl) iht.1
      | _ => exact app _ t (fun _ e => by cases e) ihs.1 iht.1
  | var x => exact ⟨var x, fun _ e => by cases e⟩
  | unit => exact ⟨unit, fun _ e => by cases e⟩
  | never => exact ⟨never, fun _ e => by cases e⟩
  | newchan A => exact ⟨newchan A, fun _ e => by cases e⟩
  | chan κ => exact ⟨chan κ, fun _ e => by cases e⟩
  | loc l => exact ⟨loc l, fun _ e => by cases e⟩
  | in1 t ih => exact ⟨in1 t ih.1, fun _ e => by cases e⟩
  | in2 t ih => exact ⟨in2 t ih.1, fun _ e => by cases e⟩
  | pr1 t ih => exact ⟨pr1 t ih.1, fun _ e => by cases e⟩
  | pr2 t ih => exact ⟨pr2 t ih.1, fun _ e => by cases e⟩
  | wait t ih => exact ⟨wait t ih.1, fun _ e => by cases e⟩
  | watch t ih => exact ⟨watch t ih.1, fun _ e => by cases e⟩
  | head t ih => exact ⟨head t ih.1, fun _ e => by cases e⟩
  | tail t ih => exact ⟨tail t ih.1, fun _ e => by cases e⟩
  | cons A t ih => exact ⟨cons A t ih.1, fun _ e => by cases e⟩
  | pair s t ihs iht => exact ⟨pair s t ihs.1 iht.1, fun _ e => by cases e⟩
  | select s t ihs iht => exact ⟨select s t ihs.1 iht.1, fun _ e => by cases e⟩
  | appE s t ihs iht => exact ⟨appE s t ihs.1 iht.1, fun _ e => by cases e⟩
  | appA s t ihs iht => exact ⟨appA s t ihs.1 iht.1, fun _ e => by cases e⟩
  | sig A s t ihs iht => exact ⟨sig A s t ihs.1 iht.1, fun _ e => by cases e⟩
  | case t b₁ b₂ ih ih₁ ih₂ => exact ⟨case t b₁ b₂ ih.1 ih₁.1 ih₂.1, fun _ e => by cases e⟩
  | recur F B s t ihs iht => exact ⟨recur F B s t ihs.1 iht.1, fun _ e => by cases e⟩
  | delay t ih => exact ⟨delay t ih.1, fun _ e => by cases e⟩
  | fix b ih => exact ⟨fix b ih.1, fun _ e => by cases e⟩

/-- The *usage* of the variable `k` in `t` (`use_x(t)` in the paper);
`t.usage k true` is its usage where `t` is the function of an
application, so the body of a `let` `(λ x . b) u` counts as used now. -/
def Term.usage : Nat → Bool → Term → Usage
  | k, _, var x => if x = k then .one else .zero
  | _, _, unit | _, _, never | _, _, newchan _ | _, _, chan _ | _, _, loc _ => .zero
  | k, _, in1 t | k, _, in2 t | k, _, pr1 t | k, _, pr2 t | k, _, wait t | k, _, watch t
  | k, _, head t | k, _, tail t | k, _, cons _ t => t.usage k false
  | k, _, app s t => s.usage k true + t.usage k false
  | k, _, pair s t | k, _, select s t | k, _, appE s t | k, _, appA s t | k, _, sig _ s t =>
    s.usage k false + t.usage k false
  | k, _, case t t₁ t₂ => t.usage k false + max (t₁.usage (k + 1) false) (t₂.usage (k + 1) false)
  | k, _, recur F _ s t => (s.usage (k + 1) false).steps F.StronglyPolynomial + t.usage k false
  | k, _, delay t => (t.usage k false).later
  | k, true, lam t => t.usage (k + 1) false
  | k, false, lam t => (t.usage (k + 1) false).later
  | k, _, fix t => (t.usage (k + 1) false).later

/-- `t.NoVar k`: the variable `k` does not occur free in `t` (usage `0`). -/
def Term.NoVar (k : Nat) (t : Term) : Prop := t.usage k false ≤ .zero

/-- `t.NowOnly k`: the variable `k` is used only in the current step, any
number of times (usage at most `ω`). -/
def Term.NowOnly (k : Nat) (t : Term) : Prop := t.usage k false ≤ .many

/-- `t.Affine k`: the variable `k` is used at most once on every
evaluation path of `t`, and only now (usage at most `1`). -/
def Term.Affine (k : Nat) (t : Term) : Prop := t.usage k false ≤ .one

instance Term.NoVar.decidable {k : Nat} {t : Term} : Decidable (t.NoVar k) :=
  inferInstanceAs (Decidable (t.usage k false ≤ .zero))

instance Term.Affine.decidable {k : Nat} {t : Term} : Decidable (t.Affine k) :=
  inferInstanceAs (Decidable (t.usage k false ≤ .one))

lemma Term.noVar_var {x k} : (var x).NoVar k ↔ x ≠ k := by
  simp [Term.NoVar, Term.usage]

/-- Only a `λ` uses a variable otherwise when it is applied on the spot. -/
lemma Term.usage_true_of_ne_lam {s : Term} (hs : ∀ b, s ≠ lam b) {k} :
    s.usage k true = s.usage k false := by
  cases s with
  | lam b => exact absurd rfl (hs b)
  | _ => rfl

@[simp] lemma Term.usage_true_le_zero {s : Term} {k} :
    s.usage k true ≤ .zero ↔ s.usage k false ≤ .zero := by
  cases s <;> simp [Term.usage]

/-- `NowOnly` at an application whose function is no `λ`. -/
lemma Term.nowOnly_app {s t : Term} (hs : ∀ b, s ≠ lam b) {k} :
    (app s t).NowOnly k ↔ s.NowOnly k ∧ t.NowOnly k := by
  show s.usage k true + t.usage k false ≤ .many ↔ _
  rw [Term.usage_true_of_ne_lam hs, Usage.add_le_many]; rfl

/-- `Affine` at an application whose function is no `λ`. -/
lemma Term.affine_app {s t : Term} (hs : ∀ b, s ≠ lam b) {k} :
    (app s t).Affine k ↔ (s.Affine k ∧ t.NoVar k) ∨ (s.NoVar k ∧ t.Affine k) := by
  show s.usage k true + t.usage k false ≤ .one ↔ _
  rw [Term.usage_true_of_ne_lam hs, Usage.add_le_one]; rfl

/-- Unfold `NoVar` at the former of a term. -/
syntax "simp_noVar" (Lean.Parser.Tactic.location)? : tactic

macro_rules
  | `(tactic| simp_noVar $[$loc]?) =>
    `(tactic| simp only [Term.NoVar, Term.usage, Usage.add_le_zero, Usage.max_le_zero,
        Usage.later_le_zero, Usage.steps_le_zero, Term.usage_true_le_zero,
        Usage.ite_one_zero_le_zero] $[$loc]?)

------------------------------------------------
-- The usage under weakening and substitution --
------------------------------------------------

/-- A term weakened at `k` does not use `k`. -/
theorem Term.usage_shift_self {t : Term} : ∀ {k fn}, (t.shift k).usage k fn = .zero := by
  induction t <;> intro k fn <;>
    simp_all [Term.shift, Term.usage, Usage.add_eq_zero, Usage.later_eq_zero, Usage.steps_eq_zero]
  case var x => split <;> simp [Term.usage] <;> omega
  case lam ih => cases fn <;> simp [Term.usage, Usage.later_eq_zero, ih]

/-- Weakening above `k` keeps the usage of `k`. -/
theorem Term.usage_shift_gt {t : Term} :
    ∀ {k j fn}, k < j → (t.shift j).usage k fn = t.usage k fn := by
  induction t <;> intro k j fn hj <;> simp only [Term.shift, Term.usage]
  case var x =>
    by_cases h : x < j
    · simp [h, Term.usage]
    · simp only [h, ite_false, Term.usage]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  case lam ih => cases fn <;> simp only [Term.usage, ih (by omega : k + 1 < j + 1)]
  all_goals simp (disch := omega) only [*]

/-- Weakening at or below `k` moves the usage of `k` up by one. -/
theorem Term.usage_shift_le {t : Term} :
    ∀ {k j fn}, j ≤ k → (t.shift j).usage (k + 1) fn = t.usage k fn := by
  induction t <;> intro k j fn hj <;> simp only [Term.shift, Term.usage]
  case var x => split <;> simp only [Term.usage] <;> split_ifs <;> first | rfl | omega
  case lam ih => cases fn <;> simp only [Term.usage, ih (by omega : j + 1 ≤ k + 1)]
  all_goals simp (disch := omega) only [*]

theorem Term.noVar_shift {t : Term} {k} : (t.shift k).NoVar k :=
  Usage.le_of_eq_of_le Term.usage_shift_self (Usage.le_refl _)

/-- Substituting `unit` at or below `k` moves the usage of `k + 1` down to `k`. -/
theorem Term.usage_inst_unit_le {t : Term} :
    ∀ {k j fn}, j ≤ k → (t.inst j unit).usage k fn = t.usage (k + 1) fn := by
  induction t <;> intro k j fn hj <;> simp only [Term.inst, Term.shift, Term.usage]
  case var x =>
    split_ifs <;> simp only [Term.usage] <;> (try split_ifs) <;> first | rfl | omega
  case lam ih => cases fn <;> simp only [Term.usage, ih (by omega : j + 1 ≤ k + 1)]
  all_goals simp (disch := omega) only [*]

/-- The variable case of the substitution lemmas below. Splits the `if`s one at a time:
splitting all at once would split the nested `if`s of every branch. -/
macro "subst_var" : tactic => `(tactic|
  ((simp -failIfUnchanged (disch := omega) only [Term.inst, Term.shift, Term.var.injEq, ne_eq,
      ite_eq_left, ite_eq_right]) <;>
    (repeat' (split <;> simp -failIfUnchanged (disch := omega) only [Term.inst, Term.shift,
      Term.var.injEq, ne_eq, ite_eq_left, ite_eq_right])) <;>
    (first | rfl | trivial | omega | (exfalso; omega))))

/-- Removing an unmentioned variable and making room for it again is the identity. -/
theorem Term.NoVar.shift_inst_unit {t : Term} : ∀ {k : Nat}, t.NoVar k →
    (t.inst k unit).shift k = t := by
  induction t <;> intro k N <;> simp_noVar at N <;> (try casesm* _ ∧ _) <;>
    simp only [Term.inst, Term.shift]
  case var x => subst_var
  all_goals (congr 1; all_goals (apply_assumption; all_goals assumption))

/-- What is substituted for an unmentioned variable is irrelevant. -/
theorem Term.NoVar.inst_irrel {t : Term} {k u u'} : t.NoVar k → t.inst k u = t.inst k u' := by
  intro N
  rw [← N.shift_inst_unit, Term.inst_shift, Term.inst_shift]

/-- Making room above an unmentioned variable and substituting for it is the identity. -/
theorem Term.NoVar.inst_shift_succ {t : Term} {c u} : t.NoVar c →
    (t.shift (c + 1)).inst c u = t := by
  intro N
  have N' : (t.shift (c + 1)).NoVar c :=
    Usage.le_of_eq_of_le (Term.usage_shift_gt (Nat.lt_succ_self c)) N
  rw [N'.inst_irrel (u' := var c), Term.shift_inst_var]

/-- Substituting above an unmentioned variable commutes with making room for it. -/
theorem Term.NoVar.shift_inst_succ {t : Term} : ∀ {c k : Nat} {u : Term}, c ≤ k → t.NoVar k →
    (t.shift c).inst (k + 1) u = (t.inst k u).shift c := by
  induction t <;> intro c k u hc N <;> simp_noVar at N <;> (try casesm* _ ∧ _) <;>
    simp only [Term.inst, Term.shift]
  case var x => subst_var
  all_goals (congr 1; all_goals (apply_assumption; all_goals first | assumption | omega))

/-- Weakening `n` times leaves no variable below `n`. -/
theorem Term.shiftN_noVar {t : Term} : ∀ {n k : Nat}, k < n → (t.shiftN n).NoVar k := by
  intro n
  induction n with
  | zero => intro k h; omega
  | succ n ih =>
      intro k h
      rw [Term.shiftN_succ]
      cases k with
      | zero => exact Term.noVar_shift
      | succ k => exact Usage.le_of_eq_of_le (Term.usage_shift_le (Nat.zero_le _)) (ih (by omega))

/-- Substituting for a variable that `n + 1` weakenings made room for undoes one. -/
theorem Term.inst_shiftN_le {t : Term} : ∀ {n k : Nat} {u : Term}, k ≤ n →
    (t.shiftN (n + 1)).inst k u = t.shiftN n := by
  intro n
  induction n with
  | zero =>
      intro k u h
      obtain rfl : k = 0 := by omega
      rw [Term.shiftN_succ, Term.shiftN_zero, Term.inst_shift]
  | succ n ih =>
      intro k u h
      cases k with
      | zero => rw [Term.shiftN_succ, Term.inst_shift]
      | succ k =>
          rw [Term.shiftN_succ, Term.NoVar.shift_inst_succ (Nat.zero_le _)
            (Term.shiftN_noVar (by omega)), ih (by omega)]
          rfl

/-- The folding direction of `Term.shiftN_succ`. -/
theorem Term.shift_shiftN {t : Term} {n} : (t.shiftN n).shift 0 = t.shiftN (n + 1) := rfl

/-- An unmentioned variable above the one removed is one place lower after the removal. -/
theorem Term.NoVar.inst_unit_le {t : Term} {j k} : j ≤ k →
    t.NoVar (k + 1) → (t.inst j unit).NoVar k := fun h => fun N =>
  Usage.le_of_eq_of_le (Term.usage_inst_unit_le h) N

/-- Substituting for either of two unmentioned variables gives the same term. -/
theorem Term.NoVar.inst_succ {t : Term} {k u u'} : t.NoVar k → t.NoVar (k + 1) →
    t.inst k u = t.inst (k + 1) u' := by
  intro N₁ N₂
  have N : (t.inst k unit).NoVar k := N₂.inst_unit_le le_rfl
  conv_rhs => rw [← N₁.shift_inst_unit]
  rw [N.shift_inst_succ le_rfl, N.inst_irrel (u' := unit), N.shift_inst_unit,
    N₁.inst_irrel (u' := unit)]

/-- `(t.shift (c + 2)).inst c (var (c + 1))` swaps the variables `c` and
`c + 1`; the usage of `c` after is that of `c + 1` before. -/
theorem Term.usage_swap {t : Term} :
    ∀ {c fn}, ((t.shift (c + 2)).inst c (var (c + 1))).usage c fn = t.usage (c + 1) fn := by
  induction t <;> intro c fn <;> simp only [Term.inst, Term.shift, Term.usage]
  case var x =>
    by_cases h : x < c + 2 <;> simp only [h, ite_true, ite_false, Term.inst] <;>
      (repeat' split_ifs) <;> simp only [Term.usage] <;> (try split_ifs) <;> first | rfl | omega
  case lam ih =>
    cases fn <;> simp only [Term.usage, Nat.not_lt_zero, ite_false, Nat.add_right_comm _ 2 1, ih]
  all_goals simp only [Nat.not_lt_zero, ite_false, Nat.add_right_comm _ 2 1, *]

/-- A term closed at `n` uses no variable from `n` on. -/
theorem Term.usage_closedAt {t : Term} : ∀ {n k fn}, t.ClosedAt n → n ≤ k →
    t.usage k fn = .zero := by
  induction t <;> intro n k fn C h <;> simp only [Term.ClosedAt] at C
  case var x => simp only [Term.usage]; split_ifs <;> first | rfl | omega
  case lam ih =>
    cases fn <;> simp only [Term.usage, Usage.later_eq_zero] <;> exact ih C (by omega)
  all_goals (simp only [Term.usage, Usage.add_eq_zero, Usage.max_eq_zero, Usage.later_eq_zero,
      Usage.steps_eq_zero]
    <;> (try casesm* _ ∧ _) <;> (repeat' constructor) <;>
    apply_assumption <;> first | assumption | omega)

/-- A closed term uses no variable. -/
lemma Term.Closed.usage {t : Term} {k fn} : t.Closed → t.usage k fn = .zero :=
  fun C => Term.usage_closedAt C (Nat.zero_le _)

----------------------------------
-- The duplicability of a term --
----------------------------------

/-- `t.dup n`: the duplicability of `t` as the function of an application to `n` arguments
(`dup(t)` in the paper at `n = 0`; the count makes the paper's recursion on the head of
`h t₁ … tₙ` structural): `Ω` for a stable term, `ω` or more for a repeatable one, `1`
otherwise. No catch-all clause, so every generated equation is unconditional. -/
def Term.dup : Nat → Term → Usage
  | n, var _ | n, unit | n, chan _ | n, never | n, delay _ =>
      match n with | 0 => .thunk | _ + 1 => .one
  | n, lam b => match n with | 0 => .thunk | n + 1 => b.dup n
  | n, in1 t | n, in2 t | n, cons _ t | n, wait t | n, watch t | n, tail t
  | n, pr1 t | n, pr2 t => match n with | 0 => t.dup 0 | _ + 1 => .one
  | n, pair s t | n, select s t | n, appE s t | n, appA s t =>
      match n with | 0 => min (s.dup 0) (t.dup 0) | _ + 1 => .one
  | n, head t => match n with | 0 => min .many (t.dup 0) | _ + 1 => .one
  | n, app s t => min (s.dup (n + 1)) (t.dup 0)
  | n, case t t₁ t₂ => min (t.dup 0) (min (t₁.dup n) (t₂.dup n))
  | n, fix t => t.dup n
  -- no context tells a never-updated signal from a copy allocated later
  | n, sig _ s t => match n with | 0 => if t = never then s.dup 0 else .one | _ + 1 => .one
  -- a fold over a non-polynomial functor allocates the signals `fmap` copies
  | n, recur F _ s t => match n with
      | 0 => if F.Polynomial then min (s.dup 0) (t.dup 0) else .one
      | _ + 1 => .one
  | _, newchan _ | _, loc _ => .one

/-- The duplicability of the type `A` (`dup(A)` in the paper): `ω` at a value type,
whose values reach nothing a term allocated, and `1` otherwise. -/
def Typ.dup (A : Typ) : Usage := if A.IsValueType then .many else .one

/-- The duplicability of `u ⦂ A` (`dup(u : A)` in the paper): the greater of the
duplicabilities of `u` and `A`. -/
def Term.dupAt (A : Typ) (u : Term) : Usage := max (u.dup 0) A.dup

/-- A signal that is never updated has the duplicability of its head. -/
theorem Term.dup_sig_never {A} {s : Term} : (sig A s never).dup 0 = s.dup 0 := rfl

/-- A fold over a polynomial functor has the lesser duplicability of its parts. -/
theorem Term.dup_recur {F B : Typ} {s t : Term} : F.Polynomial →
    (recur F B s t).dup 0 = min (s.dup 0) (t.dup 0) := by
  intro h
  rw [Term.dup, ite_eq_left h]

/-- Weakening gives `never` from `never` only. -/
theorem Term.shift_eq_never {t : Term} {c} : t.shift c = never ↔ t = never := by
  cases t <;> simp only [Term.shift, reduceCtorEq]
  split <;> simp only [reduceCtorEq]

/-- Weakening keeps the duplicability. -/
theorem Term.dup_shift {t : Term} : ∀ {c n}, (t.shift c).dup n = t.dup n := by
  induction t <;> intro c n <;> cases n <;>
    simp only [Term.shift, Term.dup, Term.shift_eq_never, *]
  all_goals split <;> rfl

/-- A duplicability is `1` at least. -/
theorem Term.one_le_dup {t : Term} : ∀ {n}, .one ≤ t.dup n := by
  induction t <;> intro n <;> cases n <;>
    simp only [Term.dup, le_min_iff, Usage.le_refl, and_true, *] <;> try decide
  all_goals split <;> simp only [le_min_iff, Usage.le_refl, and_true, *]

/-- A term of dup `Ω` is stable. -/
lemma Term.Stable.of_dup {t : Term} : ∀ {n}, t.dup n = .thunk → t.Stable n := by
  induction t with
  | var | unit | chan | never | delay =>
      intro n h; cases n
      · constructor
      · simp only [Term.dup, reduceCtorEq] at h
  | newchan | loc =>
      intro n h; cases n <;> simp only [Term.dup, reduceCtorEq] at h
  | recur F B s t ihs iht =>
      intro n h; cases n
      · simp only [Term.dup] at h
        split at h
        · rename_i hF
          simp only [Usage.min_eq_thunk] at h
          exact .recur hF (ihs h.1) (iht h.2)
        · cases h
      · simp only [Term.dup, reduceCtorEq] at h
  | sig A s t ih =>
      intro n h; cases n
      · simp only [Term.dup] at h
        split at h
        · subst_vars; exact .sig (ih h)
        · cases h
      · simp only [Term.dup, reduceCtorEq] at h
  | lam b ih =>
      intro n h; cases n
      · exact .lam0
      · exact .lam (ih h)
  | in1 t ih | in2 t ih | wait t ih | watch t ih | tail t ih | cons A t ih | pr1 t ih
  | pr2 t ih =>
      intro n h; cases n
      · simp only [Term.dup] at h; constructor; exact ih h
      · simp only [Term.dup, reduceCtorEq] at h
  | pair s t ihs iht | select s t ihs iht | appE s t ihs iht | appA s t ihs iht =>
      intro n h; cases n
      · simp only [Term.dup, Usage.min_eq_thunk] at h
        constructor; exacts [ihs h.1, iht h.2]
      · simp only [Term.dup, reduceCtorEq] at h
  | head =>
      intro n h; cases n <;>
        simp only [Term.dup, Usage.min_eq_thunk, reduceCtorEq, false_and] at h
  | app s t ihs iht =>
      intro n h
      simp only [Term.dup, Usage.min_eq_thunk] at h
      exact .app (ihs h.1) (iht h.2)
  | case t b₁ b₂ ih ih₁ ih₂ =>
      intro n h
      simp only [Term.dup, Usage.min_eq_thunk] at h
      exact .case (ih h.1) (ih₁ h.2.1) (ih₂ h.2.2)
  | fix b ih =>
      intro n h
      simp only [Term.dup] at h
      exact .fix (ih h)

/-- The terms of dup `Ω` are the stable terms. -/
theorem Term.dup_eq_thunk_iff {t : Term} {n} : t.dup n = .thunk ↔ t.Stable n := by
  refine ⟨Term.Stable.of_dup, fun S => ?_⟩
  induction S <;> simp only [Term.dup, Usage.min_eq_thunk, *, and_self, ↓reduceIte]

/-- `Term.Stable.of_dup` from a lower bound, the form the engine proves. -/
lemma Term.Stable.of_thunk_le {t : Term} {n} : .thunk ≤ t.dup n → t.Stable n :=
  fun h => Term.Stable.of_dup (Usage.thunk_le_iff.mp h)

/-- The duplicability at a type is the duplicability at least. -/
theorem Term.dup_le_dupAt {u : Term} {A} : u.dup 0 ≤ u.dupAt A :=
  le_max_left _ _

@[simp] theorem Term.one_le_dupAt {u : Term} {A} : .one ≤ u.dupAt A :=
  Usage.le_trans Term.one_le_dup Term.dup_le_dupAt

/-- A term of a value type has dup `ω` at least. -/
theorem Term.many_le_dupAt {u : Term} {A : Typ} : A.IsValueType → .many ≤ u.dupAt A := by
  intro hD
  rw [Term.dupAt, Typ.dup, ite_eq_left hD]; exact le_max_right _ _

/-- At a type that is no value type, the duplicability at the type is the duplicability. -/
theorem Term.dupAt_of_not_value {u : Term} {A : Typ} : ¬ A.IsValueType → u.dupAt A = u.dup 0 := by
  intro hD
  rw [Term.dupAt, Typ.dup, ite_eq_right hD]
  exact max_eq_left Term.one_le_dup

/-- The duplicability at a type is `Ω` only where the duplicability is. -/
theorem Term.dupAt_eq_thunk {u : Term} {A} : u.dupAt A = .thunk ↔ u.dup 0 = .thunk := by
  rw [Term.dupAt, Usage.max_eq_thunk, or_iff_left]
  unfold Typ.dup; split <;> decide

/-- A stable term has dup `Ω` at every type. -/
theorem Term.Stable.dupAt {u : Term} {A} : u.Stable 0 → u.dupAt A = .thunk :=
  fun S => Term.dupAt_eq_thunk.mpr (Term.dup_eq_thunk_iff.mpr S)

/-- Weakening keeps the duplicability at a type. -/
theorem Term.dupAt_shift {u : Term} {A c} : (u.shift c).dupAt A = u.dupAt A := by
  simp only [Term.dupAt, Term.dup_shift]

/-- Prove `NoVar`, `NowOnly`, `Affine`, or β's `b.usage 0 false ≤ u.dupAt A`,
by computing usages and duplicabilities. -/
macro "usage_tac" : tactic =>
  `(tactic| first
    | (simp [Term.NoVar, Term.NowOnly, Term.Affine, Term.usage, Term.usage_shift_self] <;>
        decide)
    | (refine Usage.le_trans (v := .one) ?_ Term.one_le_dupAt
       simp [Term.usage, Term.usage_shift_self] <;> decide)
    | (refine Usage.le_trans ?_ Term.dup_le_dupAt
       simp [Term.usage, Term.usage_shift_self, Term.dup, Term.dup_shift] <;> decide))

------------------------------
-- Repeatable terms         --
------------------------------

/-- `t.Repeatable n`: `t` is *repeatable* as the function of an application
to `n` arguments, i.e. of dup `ω` or more:
it allocates no channel and no signal but `s :: never`, and gives the
same value each time within one step. -/
inductive Term.Repeatable : Nat → Term → Prop
  | var : Repeatable 0 (var x)
  | unit : Repeatable 0 unit
  | chan : Repeatable 0 (chan κ)
  | never : Repeatable 0 never
  | delay : Repeatable 0 (delay t)
  | lam0 : Repeatable 0 (lam t)
  | lam : Repeatable n b → Repeatable (n + 1) (lam b)
  | app : Repeatable (n + 1) s → Repeatable 0 t → Repeatable n (app s t)
  | in1 : Repeatable 0 t → Repeatable 0 (in1 t)
  | in2 : Repeatable 0 t → Repeatable 0 (in2 t)
  | cons : Repeatable 0 t → Repeatable 0 (cons A t)
  | pair : Repeatable 0 s → Repeatable 0 t → Repeatable 0 (pair s t)
  | select : Repeatable 0 s → Repeatable 0 t → Repeatable 0 (select s t)
  | appE : Repeatable 0 s → Repeatable 0 t → Repeatable 0 (appE s t)
  | appA : Repeatable 0 s → Repeatable 0 t → Repeatable 0 (appA s t)
  | wait : Repeatable 0 t → Repeatable 0 (wait t)
  | tail : Repeatable 0 t → Repeatable 0 (tail t)
  | watch : Repeatable 0 t → Repeatable 0 (watch t)
  | head : Repeatable 0 t → Repeatable 0 (head t)
  | pr1 : Repeatable 0 t → Repeatable 0 (pr1 t)
  | pr2 : Repeatable 0 t → Repeatable 0 (pr2 t)
  | case : Repeatable 0 t → Repeatable n b₁ → Repeatable n b₂ → Repeatable n (case t b₁ b₂)
  | fix : Repeatable n b → Repeatable n (fix b)
  | sig : Repeatable 0 s → Repeatable 0 (sig A s never)
  | recur : F.Polynomial → Repeatable 0 s → Repeatable 0 t → Repeatable 0 (recur F B s t)

/-- A term of dup `ω` or more is repeatable. -/
lemma Term.Repeatable.of_dup {t : Term} : ∀ {n}, .many ≤ t.dup n → t.Repeatable n := by
  induction t with
  | var | unit | chan | never | delay =>
      intro n h; cases n
      · constructor
      · simp only [Term.dup] at h; exact absurd h (by decide)
  | newchan | loc =>
      intro n h; cases n <;> simp only [Term.dup] at h <;> exact absurd h (by decide)
  | recur F B s t ihs iht =>
      intro n h; cases n
      · simp only [Term.dup] at h
        split at h
        · rename_i hF
          simp only [le_min_iff] at h
          exact .recur hF (ihs h.1) (iht h.2)
        · exact absurd h (by decide)
      · simp only [Term.dup] at h; exact absurd h (by decide)
  | sig A s t ih =>
      intro n h; cases n
      · simp only [Term.dup] at h
        split at h
        · subst_vars; exact .sig (ih h)
        · exact absurd h (by decide)
      · simp only [Term.dup] at h; exact absurd h (by decide)
  | lam b ih =>
      intro n h; cases n
      · exact .lam0
      · exact .lam (ih h)
  | in1 t ih | in2 t ih | wait t ih | watch t ih | tail t ih | cons A t ih | head t ih
  | pr1 t ih | pr2 t ih =>
      intro n h; cases n
      · simp only [Term.dup, le_min_iff, Usage.le_refl, true_and] at h
        constructor; exact ih h
      · simp only [Term.dup] at h; exact absurd h (by decide)
  | pair s t ihs iht | select s t ihs iht | appE s t ihs iht | appA s t ihs iht =>
      intro n h; cases n
      · simp only [Term.dup, le_min_iff] at h
        constructor; exacts [ihs h.1, iht h.2]
      · simp only [Term.dup] at h; exact absurd h (by decide)
  | app s t ihs iht =>
      intro n h
      simp only [Term.dup, le_min_iff] at h
      exact .app (ihs h.1) (iht h.2)
  | case t b₁ b₂ ih ih₁ ih₂ =>
      intro n h
      simp only [Term.dup, le_min_iff] at h
      exact .case (ih h.1) (ih₁ h.2.1) (ih₂ h.2.2)
  | fix b ih =>
      intro n h
      simp only [Term.dup] at h
      exact .fix (ih h)

------------------
-- Strengthening --
------------------

/-- The value substituted for a variable that does not occur is
irrelevant. -/
theorem Term.NoVar.subs_cons {t : Term} {w w'} {γ : List Term} :
    ∀ {k}, t.NoVar k → t.subs (w :: γ) k = t.subs (w' :: γ) k := by
  induction t <;> intro k N <;> simp_all [Term.NoVar, Term.usage, Term.subs]
  case var x =>
    by_cases h : x < k
    · simp [h]
    · obtain ⟨n, rfl⟩ : ∃ n, x = k + n + 1 := ⟨x - k - 1, by omega⟩
      simp [show ¬ (k + n + 1 < k) by omega, show k + n + 1 - k = n + 1 by omega]

/-- *Strengthening*: a term that does not mention the variable `|Γ₁|` is
typed without it (`Term.inst` moves the variables above down, whatever it
substitutes). -/
lemma HasType.strengthen {u} :
    ∀ {Γ₁ : Ctx} {t B},
    (Γ₁ ++ A :: Γ₂) ⊢[Δ, H] t ⦂ B → t.NoVar Γ₁.length →
    (Γ₁ ++ Γ₂) ⊢[Δ, H] t.inst Γ₁.length u ⦂ B := by
  intro Γ₁ t
  induction t generalizing Γ₁ u <;> intro B T N <;> simp only [Term.inst] <;> simp_noVar at N
  case lam ih =>
    cases T with | lam W T' => exact HasType.lam W (ih (Γ₁ := _ :: Γ₁) T' N)
  case fix ih =>
    cases T with | fix W T' => exact HasType.fix W (ih (Γ₁ := _ :: Γ₁) T' N)
  case case ih ih₁ ih₂ =>
    cases T with | case W₁ W₂ T₀ T₁ T₂ =>
    exact HasType.case W₁ W₂ (ih T₀ N.1)
      (ih₁ (Γ₁ := _ :: Γ₁) T₁ N.2.1) (ih₂ (Γ₁ := _ :: Γ₁) T₂ N.2.2)
  case recur ih₁ ih₂ =>
    cases T with | recur W₁ W₂ T₁ T₂ =>
    exact HasType.recur W₁ W₂ (ih₁ (Γ₁ := _ :: Γ₁) T₁ N.1) (ih₂ T₂ N.2)
  case var x =>
    cases T with | var L =>
    by_cases h : x < Γ₁.length
    · rw [ite_eq_left h]
      rw [List.getElem?_append_left h] at L
      exact HasType.var (by rw [List.getElem?_append_left h]; exact L)
    · rw [ite_eq_right h, ite_eq_right N]
      rw [List.getElem?_append_right (by omega),
        show x - Γ₁.length = (x - Γ₁.length - 1) + 1 by omega, List.getElem?_cons_succ] at L
      exact HasType.var (by
        rw [List.getElem?_append_right (by omega),
          show x - 1 - Γ₁.length = x - Γ₁.length - 1 by omega]
        exact L)
  all_goals (cases T; (try cases N); constructor <;>
    first | assumption | (apply_assumption <;> assumption))

/-- Closing a term that does not mention the variable `j + |δ|` is closing
the strengthened term without that entry. -/
theorem Term.NoVar.subs_strengthen_at {t w : Term} {δ η : List Term} {j} : (∀ v ∈ η, v.Closed) →
    w.Closed → t.ClosedAt (j + δ.length + η.length + 1) → t.NoVar (j + δ.length) →
    t.subs (δ ++ w :: η) j = (t.inst (j + δ.length) Term.unit).subs (δ ++ η) j := by
  intro hη hw C N
  have hwη : ∀ v ∈ w :: η, v.Closed :=
    List.forall_mem_cons.2 ⟨hw, hη⟩
  rw [← Term.subs_append_closed hwη (j := j), ← Term.subs_append_closed hη (j := j),
    Term.inst_subs hη (u' := Term.unit) trivial C rfl, N.subs_cons]

/-- `Term.NoVar.subs_strengthen_at` at `j = 0`. -/
theorem Term.NoVar.subs_strengthen {t w : Term} {δ η : List Term} : (∀ v ∈ η, v.Closed) → w.Closed →
    t.ClosedAt (δ.length + η.length + 1) → t.NoVar δ.length →
    t.subs (δ ++ w :: η) 0 = (t.inst δ.length Term.unit).subs (δ ++ η) 0 := by
  intro hη hw C N
  simpa using Term.NoVar.subs_strengthen_at (j := 0) hη hw (by simpa using C) (by simpa using N)

namespace Equality

/-- Both sides of an equation are well typed. -/
structure Typed₂ (Δ : ChanCtx) (Γ : Ctx) (s₁ s₂ : Term) (A : Typ) : Prop where
  left : Γ ⊢[Δ] s₁ ⦂ A
  right : Γ ⊢[Δ] s₂ ⦂ A

lemma Typed₂.refl {Δ Γ t A} : (Γ ⊢[Δ] t ⦂ A) → Typed₂ Δ Γ t t A :=
  fun T => ⟨T, T⟩

lemma Typed₂.symm {Δ Γ s t A} : Typed₂ Δ Γ s t A → Typed₂ Δ Γ t s A :=
  fun h => ⟨h.right, h.left⟩

end Equality
