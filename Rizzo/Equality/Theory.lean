import Rizzo.Equality.Syntax
import Rizzo.Util.Combinators

/-!
The equational theory: one judgement `EqJ` with two modes, equations `s = t ⦂ A`
and owned equations `s ≗ t ⦂ A`. Equations about recursive definitions are proved by
uniqueness of guarded fixed points (`fix_unique`). There is no rule `tail (s :: t) = t` (it
holds under ownership, `tail_sig`) and no function extensionality (only
`EqJ.funext_stable`).
-/

open Term RizzoNotation

/-- `λ x. (x, recur F B s x)`, which `recur` on a `cons` maps over the payload. -/
def Term.recurStep (F B : Typ) (s : Term) : Term :=
  .lam (.pair (.var 0) (.recur F B (s.shift 1) (.var 0)))

lemma HasType.recurStep {H Δ Γ} {A B : Typ} {s} : (μ A).Closed → B.Closed →
    (A.sub (μ A ⨂ B) :: Γ) ⊢[Δ, H] s ⦂ B → Γ ⊢[Δ, H] Term.recurStep A B s ⦂ μ A ⟶ μ A ⨂ B :=
  fun hA hB Ts =>
    .lam hA (.pair (.var rfl) (.recur hA hB (HasType.shift (Γ₁ := [_]) Ts) (.var rfl)))

/-- `(λ s) (fmap (recurStep s) u)`, what `recur` on a `cons` takes a step to. -/
lemma HasType.recurCons {H Δ Γ} {A B : Typ} {s u} : (μ A).Closed → B.Closed →
    (A.sub (μ A ⨂ B) :: Γ) ⊢[Δ, H] s ⦂ B → Γ ⊢[Δ, H] u ⦂ A.sub (μ A) →
    Γ ⊢[Δ, H] .app (.lam s)
      (.app (.app (Term.fmap₁ A (μ A) (μ A ⨂ B)) (Term.recurStep A B s)) u) ⦂ B := by
  intro hA hB Ts Tu
  have hA1 : A.Wf 1 := hA.mu_body
  exact .app (.lam (Typ.Wf.sub (hA1.mono (by omega)) (Typ.Wf.prod hA hB)) Ts)
    (.app (.app (HasType.fmap₁ hA1 hA (Typ.Wf.prod hA hB)) (HasType.recurStep hA hB Ts)) Tu)

/-- The paper's `sel g h`:
`λ y . case y of left a . left (g a) | right b . right (h b) | both a b . both (g a) (h b)`. -/
def Term.selMap (g h : Term) : Term :=
  lam (case x₀
    (in1 (case x₀ (in1 (app (((g.shift 0).shift 0).shift 0) x₀))
      (in2 (app (((h.shift 0).shift 0).shift 0) x₀))))
    (in2 (pair (app ((g.shift 0).shift 0) (pr1 x₀)) (app ((h.shift 0).shift 0) (pr2 x₀)))))

lemma HasType.selMap {H Δ Γ A B A' B' g h} : A.Closed → B.Closed → A'.Closed → B'.Closed →
    Γ ⊢[Δ, H] g ⦂ A ⟶ A' → Γ ⊢[Δ, H] h ⦂ B ⟶ B' →
    Γ ⊢[Δ, H] Term.selMap g h ⦂ ((A ⨁ B) ⨁ (A ⨂ B)) ⟶ ((A' ⨁ B') ⨁ (A' ⨂ B')) :=
  fun hA hB hA' hB' Tg Th => .lam (.sum (.sum hA hB) (.prod hA hB))
    (.case (.sum hA hB) (.prod hA hB) (.var rfl)
      (.in1 (.prod hA' hB') (.case hA hB (.var rfl)
        (.in1 hB' (.app Tg.shift0.shift0.shift0 (.var rfl)))
        (.in2 hA' (.app Th.shift0.shift0.shift0 (.var rfl)))))
      (.in2 (.sum hA' hB') (.pair (.app Tg.shift0.shift0 (.pr1 (.var rfl)))
        (.app Th.shift0.shift0 (.pr2 (.var rfl))))))

/-- The paper's `first f g`: `λ y . case y of in1 e . f e | in2 p . g (pr1 p)`. -/
def Term.selFst (f g : Term) : Term :=
  lam (case x₀ (app ((f.shift 0).shift 0) x₀) (app ((g.shift 0).shift 0) (pr1 x₀)))

lemma HasType.selFst {H Δ Γ A C f g} : A.Closed → Γ ⊢[Δ, H] f ⦂ (A ⨁ A) ⟶ C → Γ ⊢[Δ, H] g ⦂ A ⟶ C →
    Γ ⊢[Δ, H] Term.selFst f g ⦂ ((A ⨁ A) ⨁ (A ⨂ A)) ⟶ C :=
  fun hA Tf Tg => .lam (.sum (.sum hA hA) (.prod hA hA))
    (.case (.sum hA hA) (.prod hA hA) (.var rfl) (.app Tf.shift0.shift0 (.var rfl))
      (.app Tg.shift0.shift0 (.pr1 (.var rfl))))

/-! `select` returns `left a = in1 (in1 a)`, `right b = in1 (in2 b)` or
`both a b = in2 (a, b)`. -/

/-- What `select (tail v) (tail v)` returns when `v` is updated to `x`. -/
termdef Term.selDiag : Term := λ x . both x x

/-- Exchanges `left` and `right`, and the components of `both`. -/
termdef Term.swap : Term :=
  λ y . case y of
      in1 e . in1 (case e of in1 a . in2 a | in2 b . in1 b)
    | in2 p . both (pr2 p) (pr1 p)

/-- Regroups the cases of `select a (select b c)` as those of `select (select a b) c`. -/
termdef Term.reassoc : Term :=
  λ y . case y of
      left a . left (left a)
    | right s . (case s of
          left b . left (right b) | right c . right c | both b c . both (right b) c)
    | both a s . (case s of
          left b . left (both a b) | right c . both (left a) c | both b c . both (both a b) c)

/-- Maps the payload of `left` and keeps `right` and `both`: `mapLeft s (left a) = left (s a)`.
A function of `s`, so that `mapLeft s ▹ d` evaluates `mapLeft s` now. -/
termdef Term.mapLeft : Term :=
  λ s w . case w of in1 v . (case v of in1 a . left (s a) | in2 b . right b) | in2 p . in2 p

lemma HasType.mapLeft {H Δ Γ A B C} : A.Closed → B.Closed → C.Closed →
    Γ ⊢[Δ, H] Term.mapLeft ⦂ (A ⟶ C) ⟶ ((A ⨁ B) ⨁ (A ⨂ B)) ⟶ ((C ⨁ B) ⨁ (A ⨂ B)) := by
  intro hA hB hC
  type_check [Term.mapLeft]

lemma HasType.swap {H Δ Γ A B} : A.Closed → B.Closed →
    Γ ⊢[Δ, H] Term.swap ⦂ ((B ⨁ A) ⨁ (B ⨂ A)) ⟶ ((A ⨁ B) ⨁ (A ⨂ B)) := by
  intro hA hB
  type_check [Term.swap]

lemma HasType.reassoc {H Δ Γ A B C} : A.Closed → B.Closed → C.Closed →
    Γ ⊢[Δ, H] Term.reassoc ⦂
      ((A ⨁ ((B ⨁ C) ⨁ (B ⨂ C))) ⨁ (A ⨂ ((B ⨁ C) ⨁ (B ⨂ C)))) ⟶
        ((((A ⨁ B) ⨁ (A ⨂ B)) ⨁ C) ⨁ (((A ⨁ B) ⨁ (A ⨂ B)) ⨂ C)) := by
  intro hA hB hC
  type_check [Term.reassoc]

/-- Substituting `in1 x₀` for a sum variable and then `j x₀` for the new one is substituting
`in1 (j x₀)`. -/
theorem Term.inst_in1_inst {j : Term → Term} (hj : ∀ {c s}, (j s).shift c = j (s.shift c))
    {t : Term} : ∀ {k : Nat},
    (((((t.shift (k + 1)).shift (k + 1)).inst k (in1 (var k))).shift (k + 1)).shift (k + 1)).inst k
        (j (var k)) =
      (((t.shift (k + 1)).shift (k + 1)).shift (k + 1)).inst k (in1 (j (var k))) := by
  induction t <;> intro k
  case var x =>
    simp only [Term.shift]
    repeat' (split <;> simp -failIfUnchanged (disch := omega) only [Term.inst, Term.shift,
      Term.var.injEq, Term.in1.injEq, ite_eq_left, ite_eq_right])
    all_goals first | rfl | omega | simp_all
  all_goals simp_all [Term.shift, Term.inst]

namespace Equality

-----------------------------------
-- The terms of `keepS`          --
-----------------------------------

/-- The left-hand side of `keepS`:
`let y = x :: z in mapLeft (λ a . f a y) ▹ select u (tail y)`. -/
def keepSL (A : Typ) (f u : Term) (x z : Nat) : Term :=
  app (lam (app (app fmapE (app mapLeft (lam (app (app ((f.shift 0).shift 0) x₀) (var 1)))))
    (select (u.shift 0) (tail x₀)))) (sig A (var x) (var z))

/-- The right-hand side of `keepS`: `mapLeft (λ a . f a (x :: z)) ▹ select u z`. -/
def keepSR (A : Typ) (f u : Term) (x z : Nat) : Term :=
  app (app fmapE (app mapLeft
      (lam (app (app (f.shift 0) x₀) (sig A (var (x + 1)) (var (z + 1)))))))
    (select u (var z))

-------------------
-- The judgement --
-------------------

/-- What a derivation relates: two terms as equal (`eq`), or as equal under
ownership (`own`). -/
inductive Mode where
  | eq
  | own

/-- The equational theory. `EqJ Δ .eq Γ s t A` is `Γ ⊢[Δ] s = t ⦂ A`; `EqJ Δ .own Γ s t A`
is `Γ ⊢[Δ] s ≗ t ⦂ A`: `s` and `t` are equal as a value that is used once, now, and stored
as the tail of one signal. The heap typing is `∅`: source terms have no `loc`. -/
inductive EqJ (Δ : ChanCtx) : Mode → Ctx → Term → Term → Typ → Prop where
  -- structural
  | refl : (Γ ⊢[Δ] t ⦂ A) → EqJ Δ .eq Γ t t A
  | sym : EqJ Δ m Γ s t A → EqJ Δ m Γ t s A
  | trans : EqJ Δ m Γ s t A → EqJ Δ m Γ t u A → EqJ Δ m Γ s u A
  -- congruence
  | pair : EqJ Δ .eq Γ s₁ s₂ A → EqJ Δ .eq Γ t₁ t₂ B →
      EqJ Δ .eq Γ (pair s₁ t₁) (pair s₂ t₂) (A ⨂ B)
  | in1 : B.Closed → EqJ Δ .eq Γ s t A → EqJ Δ .eq Γ (in1 s) (in1 t) (A ⨁ B)
  | in2 : A.Closed → EqJ Δ .eq Γ s t B → EqJ Δ .eq Γ (in2 s) (in2 t) (A ⨁ B)
  | lam : A.Closed → EqJ Δ .eq (A :: Γ) s t B → EqJ Δ .eq Γ (lam s) (lam t) (A ⟶ B)
  | app : EqJ Δ .eq Γ s₁ s₂ (A ⟶ B) → EqJ Δ .eq Γ t₁ t₂ A →
      EqJ Δ .eq Γ (app s₁ t₁) (app s₂ t₂) B
  | case : A₁.Closed → A₂.Closed → EqJ Δ .eq Γ t₁ t₂ (A₁ ⨁ A₂) →
      EqJ Δ .eq (A₁ :: Γ) b₁ b₁' B → EqJ Δ .eq (A₂ :: Γ) b₂ b₂' B →
      EqJ Δ .eq Γ (Term.case t₁ b₁ b₂) (Term.case t₂ b₁' b₂') B
  | pr1 : EqJ Δ .eq Γ s t (A ⨂ B) → EqJ Δ .eq Γ (pr1 s) (pr1 t) A
  | pr2 : EqJ Δ .eq Γ s t (A ⨂ B) → EqJ Δ .eq Γ (pr2 s) (pr2 t) B
  | wait : EqJ Δ .eq Γ s t (.chan A) → EqJ Δ .eq Γ (wait s) (wait t) (Ⓔ A)
  | select : A.Closed → B.Closed → EqJ Δ .eq Γ s₁ s₂ (Ⓔ A) → EqJ Δ .eq Γ t₁ t₂ (Ⓔ B) →
      EqJ Δ .eq Γ (select s₁ t₁) (select s₂ t₂) (Ⓔ ((A ⨁ B) ⨁ (A ⨂ B)))
  | appE : EqJ Δ .eq Γ s₁ s₂ (Ⓐ (A ⟶ B)) → EqJ Δ .eq Γ t₁ t₂ (Ⓔ A) →
      EqJ Δ .eq Γ (appE s₁ t₁) (appE s₂ t₂) (Ⓔ B)
  | appA : EqJ Δ .eq Γ s₁ s₂ (Ⓐ (A ⟶ B)) → EqJ Δ .eq Γ t₁ t₂ (Ⓐ A) →
      EqJ Δ .eq Γ (appA s₁ t₁) (appA s₂ t₂) (Ⓐ B)
  | head : EqJ Δ .eq Γ s t (.sig A) → EqJ Δ .eq Γ (head s) (head t) A
  | tail : EqJ Δ .eq Γ s t (.sig A) → EqJ Δ .eq Γ (tail s) (tail t) (Ⓔ (.sig A))
  /-- The `::`-congruence: the tails need only be equal under ownership, as
  `::` stores its tail. -/
  | sig : EqJ Δ .eq Γ s₁ s₂ A → EqJ Δ .own Γ t₁ t₂ (Ⓔ (.sig A)) →
      EqJ Δ .eq Γ (Term.sig A s₁ t₁) (Term.sig A s₂ t₂) (.sig A)
  | watch : EqJ Δ .eq Γ s t (.sig (A ⨁ 𝟭)) → EqJ Δ .eq Γ (watch s) (watch t) (Ⓔ A)
  | recur : (μ A).Closed → B.Closed → EqJ Δ .eq (A.sub ((μ A) ⨂ B) :: Γ) s₁ s₂ B →
      EqJ Δ .eq Γ t₁ t₂ (μ A) → EqJ Δ .eq Γ (recur A B s₁ t₁) (recur A B s₂ t₂) B
  | cons : (μ A).Closed → EqJ Δ .eq Γ s t (A.sub (μ A)) →
      EqJ Δ .eq Γ (cons A s) (cons A t) (μ A)
  /-- `recur` on a `cons` of any `u`: `fmap` the step over the payload, then take the
  step. -/
  | recur_cons : (μ A).Closed → B.Closed → ((A.sub (μ A ⨂ B) :: Γ) ⊢[Δ] s ⦂ B) →
      (Γ ⊢[Δ] u ⦂ A.sub (μ A)) → EqJ Δ .eq Γ (recur A B s (cons A u))
        (app (lam s) (app (app (Term.fmap₁ A (μ A) (μ A ⨂ B)) (Term.recurStep A B s)) u)) B
  | fix : A.Closed → EqJ Δ .eq (Ⓐ A :: Γ) s t A → EqJ Δ .eq Γ (fix s) (fix t) A
  | delay : EqJ Δ .eq Γ s t A → EqJ Δ .eq Γ (delay s) (delay t) (Ⓐ A)
  /-- **Uniqueness of guarded fixed points**: a solution `u` of `x = t[delay x/x]` is
  `fix x . t`. -/
  | fix_unique : A.Closed → ((Ⓐ A :: Γ) ⊢[Δ] t ⦂ A) → (Γ ⊢[Δ] u ⦂ A) →
      EqJ Δ .eq Γ u (t.inst 0 (delay u)) A → EqJ Δ .eq Γ u (fix t) A
  -- computation
  /-- **β** `(λ x . b) u = b[u/x]`, where the usage of `x` in `b` is at most
  the duplicability of `u ⦂ A` (`Term.dupAt`). -/
  | beta : A.Closed → ((A :: Γ) ⊢[Δ] b ⦂ B) → (Γ ⊢[Δ] u ⦂ A) → b.usage 0 false ≤ u.dupAt A →
      EqJ Δ .eq Γ (app (lam b) u) (b.inst 0 u) B
  /-- A test `t` of a value type may compute its input again:
  `let x = u in let z = t in b = let x = u in let z = (let x = u in t) in b`. -/
  | let_value : A.Closed → D.Closed → D.IsValueType → ((A :: Γ) ⊢[Δ] t ⦂ D) →
      ((D :: A :: Γ) ⊢[Δ] b ⦂ B) → (Γ ⊢[Δ] u ⦂ A) →
      EqJ Δ .eq Γ (app (lam (app (lam b) t)) u)
        (app (lam (app (lam b) (app (lam (t.shift 1)) (u.shift 0)))) u) B
  /-- `pr1 (s, t) = s`, for any `s`, `t`. -/
  | pr1_beta : (Γ ⊢[Δ] s ⦂ A) → (Γ ⊢[Δ] t ⦂ B) →
      EqJ Δ .eq Γ (pr1 (pair s t)) s A
  | pr2_beta : (Γ ⊢[Δ] s ⦂ A) → (Γ ⊢[Δ] t ⦂ B) →
      EqJ Δ .eq Γ (pr2 (pair s t)) t B
  /-- `case` of an injection of any `u` is a `let` of `u`. -/
  | case_in1 : A₁.Closed → A₂.Closed → (Γ ⊢[Δ] u ⦂ A₁) → ((A₁ :: Γ) ⊢[Δ] b₁ ⦂ B) →
      ((A₂ :: Γ) ⊢[Δ] b₂ ⦂ B) →
      EqJ Δ .eq Γ (Term.case (in1 u) b₁ b₂) (app (lam b₁) u) B
  /-- … and likewise for `in2`. -/
  | case_in2 : A₁.Closed → A₂.Closed → (Γ ⊢[Δ] u ⦂ A₂) → ((A₁ :: Γ) ⊢[Δ] b₁ ⦂ B) →
      ((A₂ :: Γ) ⊢[Δ] b₂ ⦂ B) →
      EqJ Δ .eq Γ (Term.case (in2 u) b₁ b₂) (app (lam b₂) u) B
  /-- The head of a signal allocated now is what was put there, for a variable `x` and any
  `t`: `let xs = x :: t in let z = head xs in c = let xs = x :: t in let z = x in c`. -/
  | head_let : A.Closed → ((A :: .sig A :: Γ) ⊢[Δ] c ⦂ B) → (Γ ⊢[Δ] var x ⦂ A) →
      (Γ ⊢[Δ] t ⦂ Ⓔ (.sig A)) →
      EqJ Δ .eq Γ (app (lam (app (lam c) (head x₀))) (sig A (var x) t))
        (app (lam (app (lam c) (var (x + 1)))) (sig A (var x) t)) B
  | fix_unfold : A.Closed → ((Ⓐ A :: Γ) ⊢[Δ] t ⦂ A) →
      EqJ Δ .eq Γ (fix t) (t.inst 0 (delay (fix t))) A
  /-- `delay s ⊛ delay t = delay (s t)`, for any `s`, `t`: both sides evaluate them later. -/
  | appA_delay : (Γ ⊢[Δ] s ⦂ A ⟶ B) → (Γ ⊢[Δ] t ⦂ A) →
      EqJ Δ .eq Γ (appA (delay s) (delay t)) (delay (app s t)) (Ⓐ B)
  /-- `delay (λ x . x) ⊛ a = a`, for any `a`. With `appA_delay`, `appA_comp` and
  `appA_interchange`, `Ⓐ` is an applicative functor. -/
  | appA_id : A.Closed → (Γ ⊢[Δ] a ⦂ Ⓐ A) →
      EqJ Δ .eq Γ (appA (delay (lam x₀)) a) a (Ⓐ A)
  /-- `delay (λ f g x . f (g x)) ⊛ u ⊛ v ⊛ w = u ⊛ (v ⊛ w)`, for any `u`, `v`, `w`. -/
  | appA_comp : A.Closed → B.Closed → C.Closed → (Γ ⊢[Δ] u ⦂ Ⓐ (B ⟶ C)) →
      (Γ ⊢[Δ] v ⦂ Ⓐ (A ⟶ B)) → (Γ ⊢[Δ] w ⦂ Ⓐ A) →
      EqJ Δ .eq Γ (appA (appA (appA (delay (lam (lam (lam (app (var 2) (app (var 1) x₀))))))
        u) v) w) (appA u (appA v w)) (Ⓐ C)
  /-- `u ⊛ delay t = delay (λ f . f t) ⊛ u`, for any `u`, `t`. -/
  | appA_interchange : A.Closed → B.Closed → (Γ ⊢[Δ] u ⦂ Ⓐ (A ⟶ B)) →
      (Γ ⊢[Δ] t ⦂ A) → EqJ Δ .eq Γ (appA u (delay t))
        (appA (delay (lam (app x₀ (t.shift 0)))) u) (Ⓐ B)
  /-- `delay (λ _ . t) ⊛ a = delay t`, for any `a`, `t`: what `a` computes later is not
  observed. -/
  | appA_const : A.Closed → (Γ ⊢[Δ] a ⦂ Ⓐ A) → (Γ ⊢[Δ] t ⦂ B) →
      EqJ Δ .eq Γ (appA (delay (lam (t.shift 0))) a) (delay t) (Ⓐ B)
  /-- `delay (λ x y . (x, y)) ⊛ a ⊛ b = delay (λ y x . (x, y)) ⊛ b ⊛ a`, for any `a`, `b`:
  `Ⓐ` is commutative. -/
  | appA_swap : A.Closed → B.Closed → (Γ ⊢[Δ] a ⦂ Ⓐ A) → (Γ ⊢[Δ] b ⦂ Ⓐ B) →
      EqJ Δ .eq Γ (appA (appA (delay (lam (lam (pair (var 1) x₀)))) a) b)
        (appA (appA (delay (lam (lam (pair x₀ (var 1))))) b) a) (Ⓐ (A ⨂ B))
  /-- η for signals, at a variable. -/
  | sig_eta : (Γ ⊢[Δ] var x ⦂ .sig A) →
      EqJ Δ .eq Γ (var x) (Term.sig A (head (var x)) (tail (var x))) (.sig A)
  /-- η for products, at a variable. -/
  | prod_eta : (Γ ⊢[Δ] var x ⦂ A ⨂ B) →
      EqJ Δ .eq Γ (var x) (pair (pr1 (var x)) (pr2 (var x))) (A ⨂ B)
  /-- η for `𝟭`, at any term: `𝟭` is a value type. -/
  | unit_eta : (Γ ⊢[Δ] s ⦂ 𝟭) → EqJ Δ .eq Γ s unit 𝟭
  /-- `(λ x . x) ▹ d = d`, for any `d`. The algebraic rules of `Ⓔ` and `select` are
  stated with `f ▹ d` in its form `delay f ⧁ d`. -/
  | appE_id : A.Closed → (Γ ⊢[Δ] d ⦂ Ⓔ A) →
      EqJ Δ .eq Γ (appE (delay (lam x₀)) d) d (Ⓔ A)
  /-- `s ▹ (t ▹ d) = (λ x . s (t x)) ▹ d`, for any `s`, `t`, `d`. -/
  | appE_comp : A.Closed → B.Closed → (Γ ⊢[Δ] s ⦂ B ⟶ C) → (Γ ⊢[Δ] t ⦂ A ⟶ B) →
      (Γ ⊢[Δ] d ⦂ Ⓔ A) → EqJ Δ .eq Γ (appE (delay s) (appE (delay t) d))
        (appE (delay (lam (app (s.shift 0) (app (t.shift 0) x₀)))) d) (Ⓔ C)
  /-- `d ⧁ never = never`, for any `d`. -/
  | appE_never : A.Closed → B.Closed → (Γ ⊢[Δ] d ⦂ Ⓐ (A ⟶ B)) →
      EqJ Δ .eq Γ (appE d never) never (Ⓔ B)
  /-- `select a never = left ▹ a`, for any `a`. -/
  | select_neverR : A.Closed → B.Closed → (Γ ⊢[Δ] a ⦂ Ⓔ A) →
      EqJ Δ .eq Γ (select a never) (appE (delay (lam (in1 (in1 x₀)))) a)
        (Ⓔ ((A ⨁ B) ⨁ (A ⨂ B)))
  /-- η for functions, at a variable. -/
  | eta : A.Closed → (Γ ⊢[Δ] var x ⦂ A ⟶ B) →
      EqJ Δ .eq Γ (var x) (lam (app (var (x + 1)) x₀)) (A ⟶ B)
  /-- η for sums: `t` may first case-analyse its variable `x₀` and then use
  `in1 y` or `in2 y` in its place. -/
  | sum_eta : A₁.Closed → A₂.Closed → ((A₁ ⨁ A₂ :: Γ) ⊢[Δ] t ⦂ B) →
      EqJ Δ .eq (A₁ ⨁ A₂ :: Γ) t (Term.case x₀ (((t.shift 1).shift 1).inst 0 (in1 x₀))
        (((t.shift 1).shift 1).inst 0 (in2 x₀))) B
  /-- `select` is natural in both arguments, for any `s`, `t`, `a`, `b`:
  `select (s ▹ a) (t ▹ b) = sel s t ▹ select a b`. -/
  | select_appE : A.Closed → B.Closed → A'.Closed → B'.Closed →
      (Γ ⊢[Δ] s ⦂ A ⟶ A') → (Γ ⊢[Δ] t ⦂ B ⟶ B') → (Γ ⊢[Δ] a ⦂ Ⓔ A) →
      (Γ ⊢[Δ] b ⦂ Ⓔ B) →
      EqJ Δ .eq Γ (select (appE (delay s) a) (appE (delay t) b))
        (appE (delay (Term.selMap s t)) (select a b))
        (Ⓔ ((A' ⨁ B') ⨁ (A' ⨂ B')))
  /-- `select d d` under a continuation that reads only the first component
  of `both` (`Term.selFst`) is `g` mapped over `d`. Only for a variable `d`:
  two evaluations of a term may give different `Ⓔ`-values (`wait (newchan A)`). -/
  | select_diag_fst : A.Closed → (Γ ⊢[Δ] f ⦂ (A ⨁ A) ⟶ C) → (Γ ⊢[Δ] g ⦂ A ⟶ C) →
      (Γ ⊢[Δ] var x ⦂ Ⓔ A) →
      EqJ Δ .eq Γ (appE (delay (Term.selFst f g)) (select (var x) (var x)))
        (appE (delay g) (var x)) (Ⓔ C)
  /-- `select` is commutative, up to `Term.swap`, for any `a`, `b`. -/
  | select_comm : A.Closed → B.Closed → (Γ ⊢[Δ] a ⦂ Ⓔ A) → (Γ ⊢[Δ] b ⦂ Ⓔ B) →
      EqJ Δ .eq Γ (select a b) (appE (delay Term.swap) (select b a))
        (Ⓔ ((A ⨁ B) ⨁ (A ⨂ B)))
  /-- `select` is associative, up to `Term.reassoc`, for any `a`, `b`, `c`. -/
  | select_assoc : A.Closed → B.Closed → C.Closed → (Γ ⊢[Δ] a ⦂ Ⓔ A) →
      (Γ ⊢[Δ] b ⦂ Ⓔ B) → (Γ ⊢[Δ] c ⦂ Ⓔ C) →
      EqJ Δ .eq Γ (select (select a b) c)
        (appE (delay Term.reassoc) (select a (select b c)))
        (Ⓔ ((((A ⨁ B) ⨁ (A ⨂ B)) ⨁ C) ⨁ (((A ⨁ B) ⨁ (A ⨂ B)) ⨂ C)))
  /-- `tail v` fires with `v` itself, for a variable `v` (updated in place). -/
  | tail_self : A.Closed → (Γ ⊢[Δ] var x ⦂ .sig A) →
      EqJ Δ .eq Γ (tail (var x)) (appE (delay (lam (var (x + 1)))) (tail (var x)))
        (Ⓔ (.sig A))
  /-- **Naturality of `watch`** for a function to a value type, for any `f`, `xs`:
  `f ▹ watch xs = watch (map (fmap f) xs)`, with `fmap` on `Maybe` (`Term.fmapMaybe`). Each
  call of `f` returns the same value, and what it allocates is garbage. -/
  | watch_map_value : A.Closed → B.Closed → B.IsValueType → (Γ ⊢[Δ] f ⦂ A ⟶ B) →
      (Γ ⊢[Δ] xs ⦂ .sig (A ⨁ 𝟭)) →
      EqJ Δ .eq Γ (app (app fmapE f) (watch xs))
        (watch (app (app (Term.map (B ⨁ 𝟭)) (app Term.fmapMaybe f)) xs)) (Ⓔ B)
  /-- `watch` twice is `watch` of the signal flattened by `joinMb`, for any `xs`:
  `watch (nothing :: mkSig (watch xs)) = watch (map joinMb xs)`. -/
  | watch_join : B.Closed → (Γ ⊢[Δ] xs ⦂ .sig ((B ⨁ 𝟭) ⨁ 𝟭)) →
      EqJ Δ .eq Γ (watch (sig (B ⨁ 𝟭) (in2 unit) (app (Term.mkSig (B ⨁ 𝟭)) (watch xs))))
        (watch (app (app (Term.map (B ⨁ 𝟭)) Term.joinMb) xs)) (Ⓔ B)
  /-- `watch` ignores the head its signal is allocated with, for any `s`, `s'`, `t`:
  `watch (s :: t) = watch (s' :: t)`. It fires only at an update with a `just` head. -/
  | watch_head : A.Closed → (Γ ⊢[Δ] s ⦂ A ⨁ 𝟭) → (Γ ⊢[Δ] s' ⦂ A ⨁ 𝟭) →
      (Γ ⊢[Δ] t ⦂ Ⓔ (.sig (A ⨁ 𝟭))) →
      EqJ Δ .eq Γ (watch (sig (A ⨁ 𝟭) s t)) (watch (sig (A ⨁ 𝟭) s' t)) (Ⓔ A)
  /-- `watch` of a signal mapped by `just` fires at every update of the signal, with its
  new head, for any `xs`: `watch (map just xs) = head ▹ tail xs`. -/
  | watch_just : A.Closed → (Γ ⊢[Δ] xs ⦂ .sig A) →
      EqJ Δ .eq Γ (watch (app (app (Term.map (A ⨁ 𝟭)) (lam (in1 (var 0)))) xs))
        (app (app fmapE (lam (head (var 0)))) (tail xs)) (Ⓔ A)
  /-- `watch` of a signal mapped by `λ _ . nothing` never fires, for any `s`, `d`:
  `watch (s :: (map (λ _ . nothing) ▹ d)) = never`. -/
  | watch_nothing : A.Closed → B.Closed → (Γ ⊢[Δ] s ⦂ A ⨁ 𝟭) →
      (Γ ⊢[Δ] d ⦂ Ⓔ (.sig B)) →
      EqJ Δ .eq Γ (watch (sig (A ⨁ 𝟭) s
          (app (app fmapE (app (Term.map (A ⨁ 𝟭)) (lam (in2 unit)))) d)))
        never (Ⓔ A)
  /-- `watch` of a signal that is never updated never fires, for any `s`. -/
  | watch_never : A.Closed → (Γ ⊢[Δ] s ⦂ A ⨁ 𝟭) →
      EqJ Δ .eq Γ (watch (sig (A ⨁ 𝟭) s never)) never (Ⓔ A)
  /-- … nor does its `tail`, as an equation, not only under ownership. -/
  | tail_never : A.Closed → (Γ ⊢[Δ] s ⦂ A) →
      EqJ Δ .eq Γ (tail (sig A s never)) never (Ⓔ (.sig A))
  /-- Reading a renewed signal is reading its signal, for a variable `x` and any `d`:
  `(λ w . λ u . head w) (renew x d) = λ u . head x`. Only the head is read:
  `renew x d` is updated more often than `x`. -/
  | renew_head : A.Closed → B.Closed → C.Closed → (Γ ⊢[Δ] var x ⦂ .sig A) →
      (Γ ⊢[Δ] d ⦂ Ⓔ B) →
      EqJ Δ .eq Γ (app (lam (lam (head (var 1)))) (app (app (Term.renew A) (var x)) d))
        (lam (head (var (x + 1)))) (C ⟶ A)
  /-- Reading a kept `zip` is reading both signals, for variables `x`, `y`:
  `(λ w . λ u . head w) (zip x y) = λ u . (head x, head y)`. `zip x y` is updated
  whenever `x` or `y` is, and then holds their heads again. -/
  | zip_head : A.Closed → B.Closed → C.Closed → (Γ ⊢[Δ] var x ⦂ .sig A) →
      (Γ ⊢[Δ] var y ⦂ .sig B) →
      EqJ Δ .eq Γ (app (lam (lam (head (var 1)))) (app (app (Term.zip A B) (var x)) (var y)))
        (lam (pair (head (var (x + 1))) (head (var (y + 1))))) (C ⟶ A ⨂ B)
  -- owned equality
  /-- Equal terms are equal under ownership. -/
  | own_eq : EqJ Δ .eq Γ s t A → EqJ Δ .own Γ s t A
  /-- At an `Ⓔ`-free type, owned equality is equality. -/
  | eq_of_own : A.DelayEFree → EqJ Δ .own Γ s t A → EqJ Δ .eq Γ s t A
  -- the congruences of `=` whose premise is a result position: not a binding position
  -- (the argument of an application or of `⊛`, the scrutinee of `case`, the bound term of a
  -- `let`, the body of `fix`, the step and argument of `recur`) or the function of `⧁`
  | own_lam : A.Closed → EqJ Δ .own (A :: Γ) s t B → EqJ Δ .own Γ (lam s) (lam t) (A ⟶ B)
  | own_app : EqJ Δ .own Γ f₁ f₂ (A ⟶ B) → (Γ ⊢[Δ] u ⦂ A) →
      EqJ Δ .own Γ (app f₁ u) (app f₂ u) B
  | own_pair : EqJ Δ .own Γ s₁ s₂ A → EqJ Δ .own Γ t₁ t₂ B →
      EqJ Δ .own Γ (pair s₁ t₁) (pair s₂ t₂) (A ⨂ B)
  | own_sig : EqJ Δ .own Γ s₁ s₂ A → EqJ Δ .own Γ t₁ t₂ (Ⓔ (.sig A)) →
      EqJ Δ .own Γ (Term.sig A s₁ t₁) (Term.sig A s₂ t₂) (.sig A)
  | own_in1 : B.Closed → EqJ Δ .own Γ s t A → EqJ Δ .own Γ (in1 s) (in1 t) (A ⨁ B)
  | own_in2 : A.Closed → EqJ Δ .own Γ s t B → EqJ Δ .own Γ (in2 s) (in2 t) (A ⨁ B)
  /-- Only one branch runs, so both may differ. -/
  | own_case : A₁.Closed → A₂.Closed → (Γ ⊢[Δ] u ⦂ A₁ ⨁ A₂) →
      EqJ Δ .own (A₁ :: Γ) b₁ b₁' B → EqJ Δ .own (A₂ :: Γ) b₂ b₂' B →
      EqJ Δ .own Γ (Term.case u b₁ b₂) (Term.case u b₁' b₂') B
  | own_pr1 : EqJ Δ .own Γ s t (A ⨂ B) → EqJ Δ .own Γ (pr1 s) (pr1 t) A
  | own_pr2 : EqJ Δ .own Γ s t (A ⨂ B) → EqJ Δ .own Γ (pr2 s) (pr2 t) B
  | own_wait : EqJ Δ .own Γ s t (.chan A) → EqJ Δ .own Γ (wait s) (wait t) (Ⓔ A)
  | own_appE : (Γ ⊢[Δ] d ⦂ Ⓐ (A ⟶ B)) → EqJ Δ .own Γ t₁ t₂ (Ⓔ A) →
      EqJ Δ .own Γ (appE d t₁) (appE d t₂) (Ⓔ B)
  | own_appA : EqJ Δ .own Γ s₁ s₂ (Ⓐ (A ⟶ B)) → (Γ ⊢[Δ] u ⦂ Ⓐ A) →
      EqJ Δ .own Γ (appA s₁ u) (appA s₂ u) (Ⓐ B)
  /-- Neither argument of `select` is consulted after the first tick. -/
  | own_selectL : A.Closed → B.Closed → EqJ Δ .own Γ t₁ t₂ (Ⓔ A) → (Γ ⊢[Δ] u ⦂ Ⓔ B) →
      EqJ Δ .own Γ (select t₁ u) (select t₂ u) (Ⓔ ((A ⨁ B) ⨁ (A ⨂ B)))
  | own_head : EqJ Δ .own Γ s t (.sig A) → EqJ Δ .own Γ (head s) (head t) A
  | own_tail : EqJ Δ .own Γ s t (.sig A) →
      EqJ Δ .own Γ (tail s) (tail t) (Ⓔ (.sig A))
  | own_watch : EqJ Δ .own Γ s t (.sig (A ⨁ 𝟭)) →
      EqJ Δ .own Γ (watch s) (watch t) (Ⓔ A)
  | own_cons : (μ A).Closed → EqJ Δ .own Γ s t (A.sub (μ A)) →
      EqJ Δ .own Γ (cons A s) (cons A t) (μ A)
  /-- A delayed computation is run afresh at every tick, as a function is at every call. -/
  | own_delay : EqJ Δ .own Γ s t A → EqJ Δ .own Γ (delay s) (delay t) (Ⓐ A)
  /-- `tail (s :: t) ≗ t`, for any `s`, `t`. As an equation it fails: after `t` ticks,
  the signal's tail is what `t` advanced to (`Examples/Machine/TailSig.lean`). -/
  | tail_sig : (Γ ⊢[Δ] s ⦂ A) → (Γ ⊢[Δ] t ⦂ Ⓔ (.sig A)) →
      EqJ Δ .own Γ (tail (sig A s t)) t (Ⓔ (.sig A))
  /-- **Keep for a signal**, for any `f`, `u` and variables `x z`:
  `let y = x :: z in mapLeft (λ a . f a y) ▹ select u (tail y) ≗ mapLeft (λ a . f a (x :: z)) ▹ select u z`.
  Where only `u` fires, `y` has not been updated, so a new `x :: z` may stand for it. -/
  | keepS : A.Closed → B.Closed → C.Closed →
      (Γ ⊢[Δ] f ⦂ B ⟶ .sig A ⟶ C) → (Γ ⊢[Δ] u ⦂ Ⓔ B) →
      (Γ ⊢[Δ] var x ⦂ A) → (Γ ⊢[Δ] var z ⦂ Ⓔ (.sig A)) →
      EqJ Δ .own Γ (keepSL A f u x z) (keepSR A f u x z) (Ⓔ ((C ⨁ .sig A) ⨁ (B ⨂ .sig A)))
  /-- **Naturality of `watch`** under `mkSig`, under ownership, for any `f`, `xs`:
  `mkSig (f ▹ watch xs) ≗ mkSig (watch (map (fmap f) xs))`. As an equation it fails:
  every signal holding the left `Ⓔ`-value calls `f`, which may allocate. -/
  | watch_map_mkSig : A.Closed → B.Closed → (Γ ⊢[Δ] f ⦂ A ⟶ B) →
      (Γ ⊢[Δ] xs ⦂ .sig (A ⨁ 𝟭)) →
      EqJ Δ .own Γ (app (Term.mkSig B) (app (app fmapE f) (watch xs)))
        (app (Term.mkSig B) (watch (app (app (Term.map (B ⨁ 𝟭))
          (app Term.fmapMaybe f)) xs)))
        (Ⓔ (.sig B))

notation:50 (name := eqJ_notation)
  Γ:60 " ⊢[" Δ "] " s:60 " = " t:60 " ⦂ " A:60 => EqJ Δ Mode.eq Γ s t A

notation:50 (name := ownJ_notation)
  Γ:60 " ⊢[" Δ "] " s:60 " ≗ " t:60 " ⦂ " A:60 => EqJ Δ Mode.own Γ s t A

-- the closed-context forms, as `HasType`'s
notation:50 (name := eqJ_cl_notation)
  "⊢[" Δ "] " s:60 " = " t:60 " ⦂ " A:60 => EqJ Δ Mode.eq [] s t A

notation:50 (name := ownJ_cl_notation)
  "⊢[" Δ "] " s:60 " ≗ " t:60 " ⦂ " A:60 => EqJ Δ Mode.own [] s t A

open Lean PrettyPrinter in
/-- `EqJ` is shown as the judgement of its mode. -/
@[app_unexpander EqJ] def EqJ.unexpand : Unexpander
  | `($_ $Δ $m:ident $Γ $s $t $A) =>
      let closed := match Γ with
        | `([]) => true
        | _ => false
      if (`Mode.eq).isSuffixOf m.getId then
        if closed then `(⊢[$Δ] $s = $t ⦂ $A) else `($Γ ⊢[$Δ] $s = $t ⦂ $A)
      else if (`Mode.own).isSuffixOf m.getId then
        if closed then `(⊢[$Δ] $s ≗ $t ⦂ $A) else `($Γ ⊢[$Δ] $s ≗ $t ⦂ $A)
      else throw ()
  | _ => throw ()

--------------------
-- Presupposition --
--------------------

/-- Both sides of a judgement are well typed. -/
theorem EqJ.presupposition {Δ m Γ s t A} : EqJ Δ m Γ s t A → Typed₂ Δ Γ s t A := by
  intro E
  induction E with
  | refl T => exact ⟨T, T⟩
  | sym _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.left, ih₂.right⟩
  | pair _ _ ih₁ ih₂ => exact ⟨.pair ih₁.left ih₂.left, .pair ih₁.right ih₂.right⟩
  | in1 hB _ ih => exact ⟨.in1 hB ih.left, .in1 hB ih.right⟩
  | in2 hA _ ih => exact ⟨.in2 hA ih.left, .in2 hA ih.right⟩
  | lam hA _ ih => exact ⟨.lam hA ih.left, .lam hA ih.right⟩
  | app _ _ ih₁ ih₂ => exact ⟨.app ih₁.left ih₂.left, .app ih₁.right ih₂.right⟩
  | case hA₁ hA₂ _ _ _ ih ih₁ ih₂ =>
      exact ⟨.case hA₁ hA₂ ih.left ih₁.left ih₂.left, .case hA₁ hA₂ ih.right ih₁.right ih₂.right⟩
  | pr1 _ ih => exact ⟨.pr1 ih.left, .pr1 ih.right⟩
  | pr2 _ ih => exact ⟨.pr2 ih.left, .pr2 ih.right⟩
  | wait _ ih => exact ⟨.wait ih.left, .wait ih.right⟩
  | select hA hB _ _ ih₁ ih₂ =>
      exact ⟨.select hA hB ih₁.left ih₂.left, .select hA hB ih₁.right ih₂.right⟩
  | appE _ _ ih₁ ih₂ => exact ⟨.appE ih₁.left ih₂.left, .appE ih₁.right ih₂.right⟩
  | appA _ _ ih₁ ih₂ => exact ⟨.appA ih₁.left ih₂.left, .appA ih₁.right ih₂.right⟩
  | head _ ih => exact ⟨.head ih.left, .head ih.right⟩
  | tail _ ih => exact ⟨.tail ih.left, .tail ih.right⟩
  | sig _ _ ih₁ ih₂ => exact ⟨.sig ih₁.left ih₂.left, .sig ih₁.right ih₂.right⟩
  | watch _ ih => exact ⟨.watch ih.left, .watch ih.right⟩
  | recur hμ hB _ _ ih₁ ih₂ =>
      exact ⟨.recur hμ hB ih₁.left ih₂.left, .recur hμ hB ih₁.right ih₂.right⟩
  | cons hA _ ih => exact ⟨.cons hA ih.left, .cons hA ih.right⟩
  | recur_cons hA hB Ts Tu => exact ⟨.recur hA hB Ts (.cons hA Tu), .recurCons hA hB Ts Tu⟩
  | fix hA _ ih => exact ⟨.fix hA ih.left, .fix hA ih.right⟩
  | delay _ ih => exact ⟨.delay ih.left, .delay ih.right⟩
  | fix_unique hA Tt Tu _ _ => exact ⟨Tu, .fix hA Tt⟩
  | beta hA Tb Ta _ => exact ⟨.app (.lam hA Tb) Ta, HasType.inst (Γ₁ := []) Tb Ta⟩
  | let_value hA hD _ Tt Tb Tu =>
      exact ⟨.app (.lam hA (.app (.lam hD Tb) Tt)) Tu,
        .app (.lam hA (.app (.lam hD Tb)
          (.app (.lam hA (HasType.shift (Γ₁ := [_]) Tt)) Tu.shift0))) Tu⟩
  | pr1_beta Ts Tt => exact ⟨.pr1 (.pair Ts Tt), Ts⟩
  | pr2_beta Ts Tt => exact ⟨.pr2 (.pair Ts Tt), Tt⟩
  | case_in1 hA₁ hA₂ Tu Tb₁ Tb₂ =>
      exact ⟨.case hA₁ hA₂ (.in1 hA₂ Tu) Tb₁ Tb₂, .app (.lam hA₁ Tb₁) Tu⟩
  | case_in2 hA₁ hA₂ Tu Tb₁ Tb₂ =>
      exact ⟨.case hA₁ hA₂ (.in2 hA₁ Tu) Tb₁ Tb₂, .app (.lam hA₂ Tb₂) Tu⟩
  | head_let hA Tc Ta Td =>
      exact ⟨.app (.lam (.sig hA) (.app (.lam hA Tc) (.head (.var rfl)))) (.sig Ta Td),
        .app (.lam (.sig hA) (.app (.lam hA Tc) Ta.shift0)) (.sig Ta Td)⟩
  | fix_unfold hA Tt => exact ⟨.fix hA Tt, HasType.inst (Γ₁ := []) Tt (.delay (.fix hA Tt))⟩
  | appA_delay Ts Tt => exact ⟨.appA (.delay Ts) (.delay Tt), .delay (.app Ts Tt)⟩
  | appA_id hA Ta => exact ⟨.appA (.delay (.lam hA (.var rfl))) Ta, Ta⟩
  | appA_comp hA hB hC Tu Tv Tw =>
      exact ⟨.appA (.appA (.appA (.delay (.lam (Typ.Wf.arr hB hC) (.lam (Typ.Wf.arr hA hB)
        (.lam hA (.app (.var rfl) (.app (.var rfl) (.var rfl))))))) Tu) Tv) Tw,
        .appA Tu (.appA Tv Tw)⟩
  | appA_interchange hA hB Tu Ty =>
      exact ⟨.appA Tu (.delay Ty), .appA (.delay (.lam (Typ.Wf.arr hA hB) (.app (.var rfl) Ty.shift0))) Tu⟩
  | appA_const hA Ta Ty => exact ⟨.appA (.delay (.lam hA Ty.shift0)) Ta, .delay Ty⟩
  | appA_swap hA hB Ta Tb =>
      exact ⟨.appA (.appA (.delay (.lam hA (.lam hB (.pair (.var rfl) (.var rfl))))) Ta) Tb,
        .appA (.appA (.delay (.lam hB (.lam hA (.pair (.var rfl) (.var rfl))))) Tb) Ta⟩
  | sig_eta Tv => exact ⟨Tv, .sig (.head Tv) (.tail Tv)⟩
  | prod_eta Tv => exact ⟨Tv, .pair (.pr1 Tv) (.pr2 Tv)⟩
  | unit_eta Tv => exact ⟨Tv, .unit⟩
  | appE_id hA Td => exact ⟨.appE (.delay (.lam hA (.var rfl))) Td, Td⟩
  | appE_comp hA hB Tf Tg Td =>
      exact ⟨.appE (.delay Tf) (.appE (.delay Tg) Td),
        .appE (.delay (.lam hA (.app Tf.shift0 (.app Tg.shift0 (.var rfl))))) Td⟩
  | appE_never hA hB Td => exact ⟨.appE Td (.never hA), .never hB⟩
  | select_neverR hA hB Tt =>
      exact ⟨.select hA hB Tt (.never hB),
        .appE (.delay (.lam hA (.in1 (.prod hA hB) (.in1 hB (.var rfl))))) Tt⟩
  | eta hA Tv => exact ⟨Tv, .lam hA (.app Tv.shift0 (.var rfl))⟩
  | sum_eta hA₁ hA₂ Tt =>
      exact ⟨Tt, .case hA₁ hA₂ (.var rfl)
        (HasType.inst (Γ₁ := [])
          (HasType.shift (Γ₁ := [_]) (HasType.shift (Γ₁ := [_]) Tt)) (.in1 hA₂ (.var rfl)))
        (HasType.inst (Γ₁ := [])
          (HasType.shift (Γ₁ := [_]) (HasType.shift (Γ₁ := [_]) Tt)) (.in2 hA₁ (.var rfl)))⟩
  | select_appE hA hB hA' hB' Tg Th Ta Tb =>
      exact ⟨.select hA' hB' (.appE (.delay Tg) Ta) (.appE (.delay Th) Tb),
        .appE (.delay (HasType.selMap hA hB hA' hB' Tg Th)) (.select hA hB Ta Tb)⟩
  | select_diag_fst hA Tf Tg Td =>
      exact ⟨.appE (.delay (HasType.selFst hA Tf Tg)) (.select hA hA Td Td), .appE (.delay Tg) Td⟩
  | select_comm hA hB Ta Tb =>
      exact ⟨.select hA hB Ta Tb, .appE (.delay (HasType.swap hA hB)) (.select hB hA Tb Ta)⟩
  | select_assoc hA hB hC Ta Tb Tc =>
      exact ⟨.select (.sum (.sum hA hB) (.prod hA hB)) hC (.select hA hB Ta Tb) Tc,
        .appE (.delay (HasType.reassoc hA hB hC))
          (.select hA (.sum (.sum hB hC) (.prod hB hC)) Ta (.select hB hC Tb Tc))⟩
  | tail_self hA Tv =>
      exact ⟨.tail Tv, .appE (.delay (.lam (.sig hA) Tv.shift0)) (.tail Tv)⟩
  | watch_map_value hA hB _ Tf Tv =>
      exact ⟨.app (.app (HasType.fmapE hA hB) Tf) (.watch Tv),
        .watch (.app (.app (HasType.map (.sum hA .unit) (.sum hB .unit))
          (.app (HasType.fmapMaybe hA hB) Tf)) Tv)⟩
  | watch_join hB Tv =>
      exact ⟨.watch (.sig (.in2 hB .unit) (.app (HasType.mkSig (.sum hB .unit)) (.watch Tv))),
        .watch (.app (.app (HasType.map (.sum (.sum hB .unit) .unit) (.sum hB .unit))
          (HasType.joinMb hB)) Tv)⟩
  | watch_head _ Tm Tm' Tt => exact ⟨.watch (.sig Tm Tt), .watch (.sig Tm' Tt)⟩
  | watch_just hA Tv =>
      exact ⟨.watch (.app (.app (HasType.map hA (.sum hA .unit)) (.lam hA (.in1 .unit (.var rfl))))
          Tv),
        .app (.app (HasType.fmapE (.sig hA) hA) (.lam (.sig hA) (.head (.var rfl)))) (.tail Tv)⟩
  | watch_nothing hA hB Tm Td =>
      exact ⟨.watch (.sig Tm (.app (.app (HasType.fmapE (.sig hB) (.sig (.sum hA .unit)))
          (.app (HasType.map hB (.sum hA .unit)) (.lam hB (.in2 hA .unit)))) Td)), .never hA⟩
  | watch_never hA Ts =>
      exact ⟨.watch (.sig Ts (.never (.sig (.sum hA .unit)))), .never hA⟩
  | tail_never hA Ts => exact ⟨.tail (.sig Ts (.never (.sig hA))), .never (.sig hA)⟩
  | renew_head hA hB hC Tx Td =>
      exact ⟨.app (.lam (.sig hA) (.lam hC (.head (.var rfl))))
        (.app (.app (HasType.renew hA hB) Tx) Td), .lam hC (.head Tx.shift0)⟩
  | zip_head hA hB hC Tx Ty =>
      exact ⟨.app (.lam (.sig (.prod hA hB)) (.lam hC (.head (.var rfl))))
        (.app (.app (HasType.zip hA hB) Tx) Ty), .lam hC (.pair (.head Tx.shift0) (.head Ty.shift0))⟩
  | own_eq _ ih => exact ih
  | eq_of_own _ _ ih => exact ih
  | own_lam hA _ ih => exact ⟨.lam hA ih.left, .lam hA ih.right⟩
  | own_app _ Tu ih => exact ⟨.app ih.left Tu, .app ih.right Tu⟩
  | own_pair _ _ ih₁ ih₂ => exact ⟨.pair ih₁.left ih₂.left, .pair ih₁.right ih₂.right⟩
  | own_sig _ _ ih₁ ih₂ => exact ⟨.sig ih₁.left ih₂.left, .sig ih₁.right ih₂.right⟩
  | own_in1 hB _ ih => exact ⟨.in1 hB ih.left, .in1 hB ih.right⟩
  | own_in2 hA _ ih => exact ⟨.in2 hA ih.left, .in2 hA ih.right⟩
  | own_case hA₁ hA₂ Tu _ _ ih₁ ih₂ =>
      exact ⟨.case hA₁ hA₂ Tu ih₁.left ih₂.left, .case hA₁ hA₂ Tu ih₁.right ih₂.right⟩
  | own_pr1 _ ih => exact ⟨.pr1 ih.left, .pr1 ih.right⟩
  | own_pr2 _ ih => exact ⟨.pr2 ih.left, .pr2 ih.right⟩
  | own_wait _ ih => exact ⟨.wait ih.left, .wait ih.right⟩
  | own_appE Td _ ih => exact ⟨.appE Td ih.left, .appE Td ih.right⟩
  | own_appA _ Tu ih => exact ⟨.appA ih.left Tu, .appA ih.right Tu⟩
  | own_selectL hA hB _ Tu ih => exact ⟨.select hA hB ih.left Tu, .select hA hB ih.right Tu⟩
  | own_head _ ih => exact ⟨.head ih.left, .head ih.right⟩
  | own_tail _ ih => exact ⟨.tail ih.left, .tail ih.right⟩
  | own_watch _ ih => exact ⟨.watch ih.left, .watch ih.right⟩
  | own_cons hA _ ih => exact ⟨.cons hA ih.left, .cons hA ih.right⟩
  | own_delay _ ih => exact ⟨.delay ih.left, .delay ih.right⟩
  | tail_sig Ts Tt => exact ⟨.tail (.sig Ts Tt), Tt⟩
  | keepS hA hB hC Tf Tu Tx Tz =>
      have hS : (Typ.sig _).Closed := .sig hA
      exact ⟨.app (.lam hS (.app (.app (HasType.fmapE (.sum (.sum hB hS) (.prod hB hS))
          (.sum (.sum hC hS) (.prod hB hS))) (.app (HasType.mapLeft hB hS hC)
          (.lam hB (.app (.app Tf.shift0.shift0 (.var rfl)) (.var rfl)))))
          (.select hB hS Tu.shift0 (.tail (.var rfl))))) (.sig Tx Tz),
        .app (.app (HasType.fmapE (.sum (.sum hB hS) (.prod hB hS)) (.sum (.sum hC hS) (.prod hB hS)))
          (.app (HasType.mapLeft hB hS hC)
            (.lam hB (.app (.app Tf.shift0 (.var rfl)) (.sig Tx.shift0 Tz.shift0)))))
          (.select hB hS Tu Tz)⟩
  | watch_map_mkSig hA hB Tf Tv =>
      exact ⟨.app (HasType.mkSig hB) (.app (.app (HasType.fmapE hA hB) Tf) (.watch Tv)),
        .app (HasType.mkSig hB) (.watch (.app (.app (HasType.map (.sum hA .unit) (.sum hB .unit))
          (.app (HasType.fmapMaybe hA hB) Tf)) Tv))⟩

/-- A term is owned-equal to itself. -/
theorem EqJ.own_refl {Δ Γ t A} : (Γ ⊢[Δ] t ⦂ A) → Γ ⊢[Δ] t ≗ t ⦂ A :=
  fun T => .own_eq (.refl T)

/-- The `::`-congruence with equal tails. -/
theorem EqJ.sig_eq {Δ Γ A s₁ s₂ t₁ t₂} : EqJ Δ .eq Γ s₁ s₂ A →
    EqJ Δ .eq Γ t₁ t₂ (Ⓔ (.sig A)) →
    EqJ Δ .eq Γ (Term.sig A s₁ t₁) (Term.sig A s₂ t₂) (.sig A) :=
  fun hs ht => .sig hs (.own_eq ht)

---------------
-- Weakening --
---------------

section SameRule

open Lean Meta Elab Tactic

/-- Closes a goal by a hypothesis (an induction hypothesis) applied to assumptions. -/
private def closeByHyp (g : MVarId) : MetaM Bool := g.withContext do
  for h in ← getLCtx do
    if h.isImplementationDetail then continue
    let ok ← commitWhen do
      -- an induction hypothesis is the motive applied: `headBeta` shows the `∀`
      let (xs, _, ty) ← forallMetaTelescope (← instantiateMVars h.type).headBeta
      unless ← isDefEq ty (← g.getType) do return false
      for x in xs do
        if ← x.mvarId!.isAssigned then continue
        unless ← x.mvarId!.assumptionCore do return false
      g.assign (mkAppN h.toExpr xs)
      return true
    if ok then return true
  return false

/-- Closes a typing goal by a typing hypothesis or its weakening
(`HasType.weaken`). -/
private def closeByWeakening (g : MVarId) : MetaM Bool := g.withContext do
  if ← g.assumptionCore then return true
  for h in ← getLCtx do
    if h.isImplementationDetail || !(← instantiateMVars h.type).isAppOf ``HasType then continue
    let ok ← commitWhen do
      let c ← mkConstWithFreshMVarLevels ``HasType.weaken
      let (xs, _, ty) ← forallMetaTelescope (← inferType c)
      unless ← isDefEq (← inferType xs.back!) h.type do return false
      unless ← isDefEq ty (← g.getType) do return false
      g.assign (mkAppN c (xs.pop.push h.toExpr))
      return true
    if ok then return true
  return false

/-- In a case of an induction over `EqJ`, applies the rule the case is
named after and closes its premises: judgements first (they fix the types),
also later ones, by hypotheses; then typings, by a hypothesis or its weakening; then side
conditions. -/
elab "eqj_same_rule" : tactic => do
  let g ← getMainGoal
  let gs ← g.apply (← mkConstWithFreshMVarLevels (``EqJ ++ (← g.getTag).eraseMacroScopes))
  let isApp (n : Name) (g : MVarId) : MetaM Bool :=
    return (← instantiateMVars (← g.getType)).getForallBody.isAppOf n
  let phases : List ((MVarId → MetaM Bool) × (MVarId → MetaM Bool)) :=
    [(isApp ``EqJ, closeByHyp), (isApp ``HasType, closeByWeakening),
     (fun _ => pure true, fun g => g.assumptionCore)]
  for (isPhase, close) in phases do
    for g in gs do
      if (← g.isAssigned) || !(← isPhase g) then continue
      unless ← close g do throwError "eqj_same_rule: cannot close{indentExpr (← g.getType)}"
  replaceMainGoal []

end SameRule

/-- Weakening at the end of the context. -/
theorem EqJ.weaken {Δ m Γ s t A Γ'} : EqJ Δ m Γ s t A → EqJ Δ m (Γ ++ Γ') s t A := by
  intro E
  induction E <;> eqj_same_rule

-------------------
-- Derived rules --
-------------------

/-- β for a stable argument: the variable may occur anywhere. -/
theorem EqJ.beta_stable {Δ Γ A B} {b u : Term} : A.Closed → ((A :: Γ) ⊢[Δ] b ⦂ B) →
    (Γ ⊢[Δ] u ⦂ A) → u.Stable 0 → Γ ⊢[Δ] Term.app (Term.lam b) u = b.inst 0 u ⦂ B :=
  fun hA Tb Tu hS => .beta hA Tb Tu (by rw [hS.dupAt]; exact Usage.le_thunk _)

/-- β for an argument of a value type: the variable may be used any number
of times, now. -/
theorem EqJ.beta_value {Δ Γ A B} {b u : Term} : A.Closed → ((A :: Γ) ⊢[Δ] b ⦂ B) →
    (Γ ⊢[Δ] u ⦂ A) → A.IsValueType → b.NowOnly 0 →
    Γ ⊢[Δ] Term.app (Term.lam b) u = b.inst 0 u ⦂ B :=
  fun hA Tb Tu hD hN => .beta hA Tb Tu (Usage.le_trans hN (Term.many_le_dupAt hD))

/-- β for any argument: the variable must be used at most once, and now. -/
theorem EqJ.beta_affine {Δ Γ A B} {b u : Term} : A.Closed → ((A :: Γ) ⊢[Δ] b ⦂ B) →
    (Γ ⊢[Δ] u ⦂ A) → b.Affine 0 → Γ ⊢[Δ] Term.app (Term.lam b) u = b.inst 0 u ⦂ B :=
  fun hA Tb Tu hN => .beta hA Tb Tu (Usage.le_trans hN Term.one_le_dupAt)

/-- An equation is a judgement of either mode. -/
theorem EqJ.ofEq {Δ m Γ A s t} : (Γ ⊢[Δ] s = t ⦂ A) → EqJ Δ m Γ s t A := by
  cases m with
  | eq => exact id
  | own => exact .own_eq

/-- The `λ`-congruence in either mode. -/
theorem EqJ.lamM {Δ m Γ A B s t} : A.Closed → EqJ Δ m (A :: Γ) s t B →
    EqJ Δ m Γ (Term.lam s) (Term.lam t) (A ⟶ B) := by
  cases m with
  | eq => exact fun hA h => .lam hA h
  | own => exact fun hA h => .own_lam hA h

/-- A judgement under a `let`. -/
theorem EqJ.letIn {Δ m Γ A B s t u} :
    A.Closed → EqJ Δ m (A :: Γ) s t B →
    (Γ ⊢[Δ] u ⦂ A) → EqJ Δ m Γ (Term.app (Term.lam s) u) (Term.app (Term.lam t) u) B := by
  cases m with
  | eq => exact fun hA h Tu => .app (.lam hA h) (.refl Tu)
  | own => exact fun hA h Tu => .own_app (.own_lam hA h) Tu

/-- **Substitution** of `u` for a variable whose usage on both sides is at
most the duplicability of `u`, in either mode. -/
theorem EqJ.subst {Δ m Γ A B} {s t u : Term} : A.Closed → EqJ Δ m (A :: Γ) s t B →
    (Γ ⊢[Δ] u ⦂ A) → s.usage 0 false ≤ u.dupAt A → t.usage 0 false ≤ u.dupAt A →
    EqJ Δ m Γ (s.inst 0 u) (t.inst 0 u) B := by
  intro hA h Tu hs ht
  obtain ⟨Ts, Tt⟩ := h.presupposition
  exact .trans (.ofEq (.sym (.beta hA Ts Tu hs)))
    (.trans (.letIn hA h Tu) (.ofEq (.beta hA Tt Tu ht)))

/-- `subst` for a variable that both sides use at most `many` times. -/
theorem EqJ.subst_many {Δ m Γ A B} {s t u : Term} : A.Closed → EqJ Δ m (A :: Γ) s t B →
    (Γ ⊢[Δ] u ⦂ A) → .many ≤ u.dupAt A → s.usage 0 false ≤ .many → t.usage 0 false ≤ .many →
    EqJ Δ m Γ (s.inst 0 u) (t.inst 0 u) B :=
  fun hA h Tu hu hs ht => .subst hA h Tu (Usage.le_trans hs hu) (Usage.le_trans ht hu)

/-- Substitution of a stable term: a rule stated for a variable holds for
a stable term. -/
theorem EqJ.subst_stable {Δ Γ A B} {s t u : Term} : A.Closed →
    ((A :: Γ) ⊢[Δ] s = t ⦂ B) → (Γ ⊢[Δ] u ⦂ A) → u.Stable 0 →
    Γ ⊢[Δ] s.inst 0 u = t.inst 0 u ⦂ B :=
  fun hA h Tu hS => .subst hA h Tu (by rw [hS.dupAt]; exact Usage.le_thunk _)
    (by rw [hS.dupAt]; exact Usage.le_thunk _)

/-- η for sums at a stable term `v`. -/
theorem EqJ.sum_eta_stable {Δ Γ A₁ A₂ B} {t v : Term} : A₁.Closed → A₂.Closed →
    ((A₁ ⨁ A₂ :: Γ) ⊢[Δ] t ⦂ B) → (Γ ⊢[Δ] v ⦂ A₁ ⨁ A₂) → v.Stable 0 →
    Γ ⊢[Δ] t.inst 0 v = Term.case v ((t.shift 1).inst 0 (Term.in1 x₀))
      ((t.shift 1).inst 0 (Term.in2 x₀)) ⦂ B := by
  intro hA₁ hA₂ Tt Tv hS
  simpa [Term.inst_shift_shift (e := Term.in1 x₀) rfl,
    Term.inst_shift_shift (e := Term.in2 x₀) rfl] using
    EqJ.subst_stable (.sum hA₁ hA₂) (EqJ.sum_eta hA₁ hA₂ Tt) Tv hS

/-- η for a sum whose left summand is a sum, the type of what `select` fires with:
`t` may case-analyse its variable into `left`, `right` and `both`. `sum_eta` twice. -/
theorem EqJ.sum_eta3 {Δ Γ A₁ A₂ A₃ B} {t : Term} : A₁.Closed → A₂.Closed → A₃.Closed →
    (((A₁ ⨁ A₂) ⨁ A₃ :: Γ) ⊢[Δ] t ⦂ B) →
    ((A₁ ⨁ A₂) ⨁ A₃ :: Γ) ⊢[Δ] t = Term.case x₀
      (Term.case x₀ ((((t.shift 1).shift 1).shift 1).inst 0 (Term.in1 (Term.in1 x₀)))
        ((((t.shift 1).shift 1).shift 1).inst 0 (Term.in1 (Term.in2 x₀))))
      (((t.shift 1).shift 1).inst 0 (Term.in2 x₀)) ⦂ B := by
  intro hA₁ hA₂ hA₃ Tt
  have T₁ : (A₁ ⨁ A₂ :: (A₁ ⨁ A₂) ⨁ A₃ :: Γ) ⊢[Δ] ((t.shift 1).shift 1).inst 0 (Term.in1 x₀) ⦂ B :=
    HasType.inst (Γ₁ := []) (HasType.shift (Γ₁ := [_]) (HasType.shift (Γ₁ := [_]) Tt))
      (.in1 hA₃ (.var rfl))
  have T₂ : (A₃ :: (A₁ ⨁ A₂) ⨁ A₃ :: Γ) ⊢[Δ] ((t.shift 1).shift 1).inst 0 (Term.in2 x₀) ⦂ B :=
    HasType.inst (Γ₁ := []) (HasType.shift (Γ₁ := [_]) (HasType.shift (Γ₁ := [_]) Tt))
      (.in2 (.sum hA₁ hA₂) (.var rfl))
  have h₂ := EqJ.sum_eta hA₁ hA₂ T₁
  rw [Term.inst_in1_inst (j := Term.in1) (by intros; rfl) (k := 0),
    Term.inst_in1_inst (j := Term.in2) (by intros; rfl) (k := 0)] at h₂
  exact (EqJ.sum_eta (.sum hA₁ hA₂) hA₃ Tt).trans
    (.case (.sum hA₁ hA₂) hA₃ (.refl (.var rfl)) h₂ (.refl T₂))

/-- η for signals at a repeatable term, such as `pr1 q`. -/
theorem EqJ.sig_eta_repeatable {Δ Γ A} {v : Term} : A.Closed → (Γ ⊢[Δ] v ⦂ .sig A) →
    .many ≤ v.dup 0 → Γ ⊢[Δ] v = Term.sig A (Term.head v) (Term.tail v) ⦂ .sig A := by
  intro hA Tv hR
  have Tx : (.sig A :: Γ) ⊢[Δ] x₀ ⦂ .sig A := .var rfl
  simpa using EqJ.subst_many (.sig hA) (.sig_eta Tx) Tv (Usage.le_trans hR Term.dup_le_dupAt)
    (by usage_tac) (by usage_tac)

/-- η for products at a term that may be read twice: a repeatable term, or any term
of a value type. -/
theorem EqJ.prod_eta_repeatable {Δ Γ A B} {v : Term} : A.Closed → B.Closed →
    (Γ ⊢[Δ] v ⦂ A ⨂ B) → .many ≤ v.dupAt (A ⨂ B) →
    Γ ⊢[Δ] v = Term.pair (Term.pr1 v) (Term.pr2 v) ⦂ A ⨂ B := by
  intro hA hB Tv hR
  have Tx : (A ⨂ B :: Γ) ⊢[Δ] x₀ ⦂ A ⨂ B := .var rfl
  simpa using EqJ.subst_many (.prod hA hB) (.prod_eta Tx) Tv hR (by usage_tac) (by usage_tac)

/-- η for functions at a stable term. -/
theorem EqJ.eta_stable {Δ Γ A B} {v : Term} : A.Closed → B.Closed → (Γ ⊢[Δ] v ⦂ A ⟶ B) →
    v.Stable 0 → Γ ⊢[Δ] v = Term.lam (Term.app (v.shift 0) x₀) ⦂ A ⟶ B := by
  intro hA hB Tv hS
  simpa using EqJ.subst_stable (.arr hA hB)
    (EqJ.eta (Γ := (A ⟶ B) :: Γ) (x := 0) hA (.var rfl)) Tv hS

/-- Function extensionality, at stable terms. For all terms it would give
η for every term (`etaExpand_app`), refuted by `Examples/Machine/EtaHead.lean`. -/
theorem EqJ.funext_stable {Δ m Γ A B s t} : A.Closed → B.Closed → s.Stable 0 → t.Stable 0 →
    EqJ Δ m (A :: Γ) (Term.app (s.shift 0) x₀) (Term.app (t.shift 0) x₀) B →
    EqJ Δ m Γ s t (A ⟶ B) := by
  intro hA hB Ss St h
  have typed : ∀ {u}, ((A :: Γ) ⊢[Δ] Term.app (u.shift 0) x₀ ⦂ B) → Γ ⊢[Δ] u ⦂ A ⟶ B := by
    intro u T
    cases T with | app Tu Tx =>
    cases Tx with | var L =>
    obtain rfl : A = _ := by simpa using L
    simpa using HasType.strengthen (Γ₁ := []) (u := Term.unit) Tu Term.noVar_shift
  obtain ⟨Ts, Tt⟩ := h.presupposition
  exact .trans (.ofEq (.eta_stable hA hB (typed Ts) Ss))
    (.trans (.lamM hA h) (.ofEq (.sym (.eta_stable hA hB (typed Tt) St))))

/-- The premise of function extensionality holds for a term and its η-expansion. -/
theorem EqJ.etaExpand_app {Δ Γ A B s} : A.Closed → (Γ ⊢[Δ] s ⦂ A ⟶ B) →
    ((A :: Γ) ⊢[Δ] Term.app (s.shift 0) x₀ =
      Term.app ((Term.lam (Term.app (s.shift 0) x₀)).shift 0) x₀ ⦂ B) := by
  intro hA Ts
  have Tb : (A :: A :: Γ) ⊢[Δ] Term.app ((s.shift 0).shift 1) x₀ ⦂ B :=
    .app (HasType.shift (Γ₁ := [A]) Ts.shift0) (.var rfl)
  have h := EqJ.beta_stable (u := x₀) hA Tb (.var rfl) .var
  simpa [Term.shift] using h.sym

/-- `(let x = u in b) v = let x = u in b v`, for any `u`. -/
theorem EqJ.app_letIn {Δ Γ} {U V C : Typ} {b u v : Term} :
    U.Closed → ((U :: Γ) ⊢[Δ] b ⦂ V ⟶ C) → (Γ ⊢[Δ] u ⦂ U) → (Γ ⊢[Δ] v ⦂ V) →
    (Γ ⊢[Δ] Term.app (Term.app (Term.lam b) u) v =
      Term.app (Term.lam (Term.app b (v.shift 0))) u ⦂ C) := by
  intro hU Tb Tu Tv
  have Tb' : (U :: U :: Γ) ⊢[Δ] b.shift 1 ⦂ V ⟶ C := HasType.shift (Γ₁ := [U]) Tb
  have Tv' : (U :: Γ) ⊢[Δ] v.shift 0 ⦂ V := Tv.shift0
  have Tv'' : (U :: U :: Γ) ⊢[Δ] (v.shift 0).shift 1 ⦂ V := HasType.shift (Γ₁ := [U]) Tv'
  have E : (U :: Γ) ⊢[Δ] Term.app (Term.app (Term.lam (b.shift 1)) x₀) (v.shift 0) =
      Term.app (Term.lam (Term.app (b.shift 1) ((v.shift 0).shift 1))) x₀ ⦂ C := by
    refine .trans (.app (.beta_stable hU Tb' (.var rfl) .var) (.refl Tv')) (.sym ?_)
    have h := EqJ.beta_stable (u := x₀) hU (.app Tb' Tv'') (.var rfl) .var
    simpa using h
  have h := EqJ.subst hU E Tu (by usage_tac)
    (by usage_tac)
  simpa using h

/-- `f (let x = u in b) = let x = u in f b`, for any `u`. -/
theorem EqJ.arg_letIn {Δ Γ} {U V C : Typ} {f b u : Term} :
    U.Closed → (Γ ⊢[Δ] f ⦂ V ⟶ C) → ((U :: Γ) ⊢[Δ] b ⦂ V) → (Γ ⊢[Δ] u ⦂ U) →
    (Γ ⊢[Δ] Term.app f (Term.app (Term.lam b) u) =
      Term.app (Term.lam (Term.app (f.shift 0) b)) u ⦂ C) := by
  intro hU Tf Tb Tu
  have Tf' : (U :: Γ) ⊢[Δ] f.shift 0 ⦂ V ⟶ C := Tf.shift0
  have Tf'' : (U :: U :: Γ) ⊢[Δ] (f.shift 0).shift 1 ⦂ V ⟶ C := HasType.shift (Γ₁ := [U]) Tf'
  have Tb' : (U :: U :: Γ) ⊢[Δ] b.shift 1 ⦂ V := HasType.shift (Γ₁ := [U]) Tb
  have E : (U :: Γ) ⊢[Δ] Term.app (f.shift 0) (Term.app (Term.lam (b.shift 1)) x₀) =
      Term.app (Term.lam (Term.app ((f.shift 0).shift 1) (b.shift 1))) x₀ ⦂ C := by
    refine .trans (.app (.refl Tf') (.beta_stable hU Tb' (.var rfl) .var)) (.sym ?_)
    have h := EqJ.beta_stable (u := x₀) hU (.app Tf'' Tb') (.var rfl) .var
    simpa using h
  have h := EqJ.subst hU E Tu (by usage_tac)
    (by usage_tac)
  simpa using h

/-- `Γ.arrows A`: the type of a term of type `A` in `Γ` with all its
variables `λ`-abstracted, the variable `0` innermost. -/
def _root_.Ctx.arrows (Γ : Ctx) (A : Typ) : Typ := Γ.foldl (fun B C => C ⟶ B) A

/-- One more `λ`, innermost. -/
lemma _root_.Term.nlam_succ' : ∀ {n : Nat} {t : Term}, Term.nlam (n + 1) t = Term.nlam n (Term.lam t)
  | 0, _ => rfl
  | n + 1, t => by rw [Term.nlam, Term.nlam_succ' (n := n)]; rfl

/-- An open equation with its variables `λ`-abstracted is a closed one. -/
theorem EqJ.nlam {Δ : ChanCtx} : ∀ {Γ : Ctx} {s t : Term} {A : Typ}, Ctx.Closed Γ →
    (Γ ⊢[Δ] s = t ⦂ A) → ⊢[Δ] Term.nlam Γ.length s = Term.nlam Γ.length t ⦂ Γ.arrows A
  | [], _, _, _, _, h => h
  | B :: Γ, s, t, A, hΓ, h => by
      rw [List.length_cons, Term.nlam_succ', Term.nlam_succ']
      exact EqJ.nlam (Γ := Γ) (fun hC => hΓ (List.mem_cons_of_mem _ hC))
        (.lam (hΓ List.mem_cons_self) h)

end Equality
