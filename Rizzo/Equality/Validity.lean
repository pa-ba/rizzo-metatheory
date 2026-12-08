import Rizzo.Equality.Chains
import Rizzo.Equality.Never
import Rizzo.Equality.Select
import Rizzo.Equality.SelectAssoc
import Rizzo.Equality.Beta
import Rizzo.Equality.Keep
import Rizzo.Equality.Renew
import Rizzo.Equality.ZipHead
import Rizzo.Equality.WatchRules
import Rizzo.Equality.WatchUnit
import Rizzo.Equality.Instantiate

/-!
Validity of the equational theory (`EqJ.logEq`): a derivable equation holds at every
index in the chains of the logical relation (`LogEq.Plus`; `trans` needs chains,
as the relation cannot supply the middle term), and a derivable owned
equality in those of the owned relation (`LogEqO.Plus`). Congruences are pushed through a chain
one link at a time, which is why chains record their middle terms as typed.
-/

open Typ Term

namespace Equality

/-- A link of a mode: `LogEq` for equations, `LogEqO` for owned equations. -/
def Mode.Rel : Mode → ChanCtx → Ctx → Nat → Term → Term → Typ → Prop
  | .eq => LogEq
  | .own => LogEqO

lemma Mode.Rel.symm {Δ Γ i s t A} : ∀ {m : Mode}, m.Rel Δ Γ i s t A → m.Rel Δ Γ i t s A
  | .eq, h => LogEq.symm h
  | .own, h => LogEqO.symm h

/-- What a judgement of a mode means: a chain of its links. -/
abbrev Mode.LogEq (m : Mode) (Δ : ChanCtx) (Γ : Ctx) (i : Nat) (s t : Term) (A : Typ) : Prop :=
  Chain (m.Rel Δ Γ i · · A) (Γ ⊢[Δ] · ⦂ A) s t

/-- The `delay` rules: chains at every smaller index give a chain under `delay`; at `0`,
any two delayed computations are related (`LogEq.zeroA`). -/
lemma Mode.LogEq.delay {Δ Γ s t A} : ∀ {m : Mode} {i}, Ctx.Closed Γ → (Γ ⊢[Δ] s ⦂ A) →
    (Γ ⊢[Δ] t ⦂ A) → (∀ j < i, m.LogEq Δ Γ j s t A) →
    m.LogEq Δ Γ i (Term.delay s) (Term.delay t) (Ⓐ A)
  | .eq, 0, hΓ, Ts, Tt, _ => .single (LogEq.zeroA hΓ (.delay Ts) (.delay Tt))
  | .own, 0, hΓ, Ts, Tt, _ => .single (.of_logEq (LogEq.zeroA hΓ (.delay Ts) (.delay Tt)))
  | .eq, i + 1, hΓ, Ts, Tt, h => (h i (Nat.lt_succ_self i)).map Ts Tt
      (fun T₁ T₂ l => Equality.LogEq.delay hΓ ⟨T₁, T₂⟩ l) (fun T => .delay T)
  | .own, i + 1, hΓ, Ts, Tt, h => (h i (Nat.lt_succ_self i)).map Ts Tt
      (fun T₁ T₂ l => LogEqO.delay hΓ ⟨T₁, T₂⟩ l) (fun T => .delay T)

/-- A chain of a judgement pushed through a one-argument former `F`. -/
lemma EqJ.map₁ {Δ Γ Γ' A B i s t} {m m' : Mode} {F : Term → Term} (E : EqJ Δ m Γ' s t A)
    (ih : m.LogEq Δ Γ' i s t A)
    (hF : ∀ {s t}, (Γ' ⊢[Δ] s ⦂ A) → (Γ' ⊢[Δ] t ⦂ A) → m.Rel Δ Γ' i s t A →
      m'.Rel Δ Γ i (F s) (F t) B)
    (hT : ∀ {s}, (Γ' ⊢[Δ] s ⦂ A) → (Γ ⊢[Δ] F s ⦂ B)) : m'.LogEq Δ Γ i (F s) (F t) B :=
  ih.map E.presupposition.left E.presupposition.right hF hT

/-- **Substitution in a chain**, as `EqJ.subst`: a chain at the variable `0` gives one at a
term the variable's usages admit, by β on both sides. -/
lemma Mode.LogEq.subst {Δ Γ A B i} {s t u : Term} : ∀ {m : Mode}, A.Closed → Ctx.Closed Γ →
    Typed₂ Δ (A :: Γ) s t B → m.LogEq Δ (A :: Γ) i s t B → (Γ ⊢[Δ] u ⦂ A) →
    SubstCond A u s t → m.LogEq Δ Γ i (s.inst 0 u) (t.inst 0 u) B := by
  intro m hA hΓ p h Tu hc
  have Tl : ∀ {r}, ((A :: Γ) ⊢[Δ] r ⦂ B) → Γ ⊢[Δ] Term.app (Term.lam r) u ⦂ B :=
    fun T => .app (.lam hA T) Tu
  have bs := LogEq.Plus.beta (i := i) hA hΓ p.left Tu hc.1
  have bt := LogEq.Plus.beta (i := i) hA hΓ p.right Tu hc.2
  have Ts := HasType.inst (Γ₁ := []) p.left Tu
  have Tt := HasType.inst (Γ₁ := []) p.right Tu
  cases m with
  | eq =>
      have h' : LogEq.Plus Δ (A :: Γ) i s t B := h
      exact (bs.symm (Tl p.left) LogEq.symm).trans (Tl p.left)
        (((LogEq.Plus.lam' hA hΓ p.left p.right h').app_l hΓ (.lam hA p.left) (.lam hA p.right)
          Tu).trans (Tl p.right) bt)
  | own =>
      exact (LogEq.Plus.toOwn Ts (Tl p.left) (bs.symm (Tl p.left) LogEq.symm)).trans (Tl p.left)
        ((h.map p.left p.right (F := fun r => Term.app (Term.lam r) u)
          (fun T₁ T₂ l => LogEqO.app hΓ (LogEqO.lam hA hΓ ⟨T₁, T₂⟩ l) Tu) Tl).trans
          (Tl p.right) (LogEq.Plus.toOwn (Tl p.right) Tt bt))

/-- **Instantiating a chain stated for variables**, as `EqJ.instantiate`: by terms `σ` that
may replace them (`SubstOK`). -/
lemma Mode.LogEq.instantiate {Δ Γ A i} {m : Mode} (hΓ : Ctx.Closed Γ) :
    ∀ {Γ₀ : Ctx} {σ : List Term} {s t : Term}, Ctx.Closed Γ₀ → Typed₂ Δ (Γ₀ ++ Γ) s t A →
    m.LogEq Δ (Γ₀ ++ Γ) i s t A → SubstOK Δ Γ Γ₀ σ s t →
    m.LogEq Δ Γ i (s.substs σ) (t.substs σ) A
  | [], [], _, _, _, _, h, _ => h
  | T :: Γ₀, u :: σ, s, t, hΓ₀, p, h, hσ => by
      simp only [SubstOK] at hσ
      obtain ⟨Tu, hc, hσ⟩ := hσ
      have hΓ₀' : Ctx.Closed Γ₀ := fun hB => hΓ₀ (List.mem_cons_of_mem _ hB)
      have Tv : (Γ₀ ++ Γ) ⊢[Δ] u.shiftN σ.length ⦂ T := by
        rw [SubstOK.length hσ]; exact HasType.shiftN Γ₀ Tu
      rw [SubstCond, ← Term.dupAt_shiftN (n := σ.length)] at hc
      simp only [Term.substs_cons]
      exact Mode.LogEq.instantiate hΓ hΓ₀'
        ⟨HasType.inst (Γ₁ := []) p.left Tv, HasType.inst (Γ₁ := []) p.right Tv⟩
        (Mode.LogEq.subst (hΓ₀ (List.mem_cons_self ..))
          (fun hB => (List.mem_append.1 hB).elim hΓ₀' hΓ) p h Tv hc) hσ
  | [], _ :: _, _, _, _, _, _, hσ => by simp [SubstOK] at hσ
  | _ :: _, [], _, _, _, _, _, hσ => by simp [SubstOK] at hσ

---------------------------------------
-- The rules at terms                --
---------------------------------------

/-! The rules whose lemmas of the relation are stated at variables, at any terms: the
lemmas instantiated as `EqJ.subst` asks (each variable is used at most once, now). -/

section Terms

variable {Δ : ChanCtx} {Γ : Ctx}

/-- `usage_tac` with the combinators' closedness: each variable is used at most once, now. -/
local macro "usage_closed" : tactic => `(tactic|
  (refine Usage.le_trans (v := .one) ?_ Term.one_le_dupAt
   simp [Term.usage, Term.usage_shift_self, Term.fmapE_closed.inst, Term.map_closed.inst,
     Term.mkSig_closed.inst, Term.fmapMaybe_closed.inst, Term.joinMb_closed.inst,
     Term.fmapE_closed.usage, Term.map_closed.usage, Term.mkSig_closed.usage,
     Term.fmapMaybe_closed.usage, Term.joinMb_closed.usage, Term.renew_closed.usage] <;> decide))

private lemma Ctx.Closed.append' {Γ₀ Γ : Ctx} (h₀ : Ctx.Closed Γ₀) (h : Ctx.Closed Γ) :
    Ctx.Closed (Γ₀ ++ Γ) := fun hB => (List.mem_append.1 hB).elim h₀ h

/-- `delay (λ _ . t) ⊛ a = delay t`, for any `a`. -/
lemma LogEq.Plus.appA_const {i A B} {a t : Term} (hA : A.Closed) (hΓ : Ctx.Closed Γ)
    (Ta : Γ ⊢[Δ] a ⦂ Ⓐ A) (Tt : Γ ⊢[Δ] t ⦂ B) :
    LogEq.Plus Δ Γ i (Term.appA (Term.delay (Term.lam (t.shift 0))) a) (Term.delay t) (Ⓐ B) := by
  have hT : (Ⓐ A).Closed := .delayA hA
  have h : LogEq.Plus Δ Γ i _ _ _ := Mode.LogEq.subst (m := .eq) hT hΓ
    (EqJ.appA_const (Γ := Ⓐ A :: Γ) (a := Term.var 0) hA (.var rfl) Tt.shift0).presupposition
    (.single (LogEq.appA_const (i := i) hA (hΓ.cons hT) (.var rfl) Tt.shift0)) Ta
    ⟨Usage.le_trans (by usage_shifted) Term.one_le_dupAt,
      Usage.le_trans (by usage_shifted) Term.one_le_dupAt⟩
  simpa [← Term.shift_shift (t := t) (Nat.le_refl 0)] using h

/-- `delay (λ x y . (x, y)) ⊛ a ⊛ b = delay (λ y x . (x, y)) ⊛ b ⊛ a`, for any `a`, `b`. -/
lemma LogEq.Plus.appA_swap {i A B} {a b : Term} (hA : A.Closed) (hB : B.Closed)
    (hΓ : Ctx.Closed Γ) (Ta : Γ ⊢[Δ] a ⦂ Ⓐ A) (Tb : Γ ⊢[Δ] b ⦂ Ⓐ B) :
    LogEq.Plus Δ Γ i (Term.appA (Term.appA (Term.delay Term.pairFn) a) b)
      (Term.appA (Term.appA (Term.delay Term.pairFnSwap) b) a) (Ⓐ (A ⨂ B)) := by
  have h₀ : Ctx.Closed [Ⓐ B, Ⓐ A] :=
    Ctx.Closed.cons (.delayA hB) (Ctx.Closed.cons (.delayA hA) Ctx.Closed.nil)
  have h : LogEq.Plus Δ Γ i _ _ _ := Mode.LogEq.instantiate (m := .eq) (σ := [b, a]) hΓ h₀
    (EqJ.appA_swap (Γ := [Ⓐ B, Ⓐ A] ++ Γ) (a := Term.var 1) (b := Term.var 0) hA hB
      (.var rfl) (.var rfl)).presupposition
    (.single (LogEq.appA_swap (i := i) hA hB (Ctx.Closed.append' h₀ hΓ) (.var rfl) (.var rfl)))
    ⟨Tb, ⟨by usage_closed, by usage_closed⟩, Ta, ⟨by usage_closed, by usage_closed⟩, trivial⟩
  simpa [Term.fmapE_closed.inst, Term.map_closed.inst, Term.mkSig_closed.inst,
    Term.fmapMaybe_closed.inst, Term.joinMb_closed.inst, Term.renew_closed.inst] using h

/-- η for `𝟭` at any term. -/
lemma LogEq.Plus.unit_eta {i} {s : Term} (hΓ : Ctx.Closed Γ) (Ts : Γ ⊢[Δ] s ⦂ 𝟭) :
    LogEq.Plus Δ Γ i s Term.unit 𝟭 := by
  have h : LogEq.Plus Δ Γ i _ _ _ := Mode.LogEq.subst (m := .eq) .unit hΓ ⟨.var rfl, .unit⟩
    (.single (LogEq.unit_eta (Δ := Δ) (Γ := 𝟭 :: Γ) (i := i) (x := 0) rfl)) Ts
    ⟨by usage_closed, Nat.zero_le _⟩
  simpa [Term.fmapE_closed.inst, Term.map_closed.inst, Term.mkSig_closed.inst,
    Term.fmapMaybe_closed.inst, Term.joinMb_closed.inst, Term.renew_closed.inst] using h

/-- `f ▹ watch xs = watch (map (fmap f) xs)`, for any `f`, `xs`. -/
lemma LogEq.Plus.watch_map_value {i A B} {f xs : Term} (hA : A.Closed) (hB : B.Closed)
    (hD : B.IsValueType) (hΓ : Ctx.Closed Γ) (Tf : Γ ⊢[Δ] f ⦂ A ⟶ B)
    (Tx : Γ ⊢[Δ] xs ⦂ .sig (A ⨁ 𝟭)) :
    LogEq.Plus Δ Γ i (Term.app (Term.app Term.fmapE f) (Term.watch xs))
      (Term.watch (Term.app (Term.app (Term.map (B ⨁ 𝟭)) (Term.app Term.fmapMaybe f)) xs))
      (Ⓔ B) := by
  have h₀ : Ctx.Closed [.sig (A ⨁ 𝟭), A ⟶ B] :=
    Ctx.Closed.cons (.sig (.sum hA .unit)) (Ctx.Closed.cons (.arr hA hB) Ctx.Closed.nil)
  have h : LogEq.Plus Δ Γ i _ _ _ := Mode.LogEq.instantiate (m := .eq) (σ := [xs, f]) hΓ h₀
    (EqJ.watch_map_value (Γ := [.sig (A ⨁ 𝟭), A ⟶ B] ++ Γ) (f := Term.var 1) (xs := Term.var 0)
      hA hB hD (.var rfl) (.var rfl)).presupposition
    (LogEq.Plus.watch_map_value_var (i := i) hA hB hD (Ctx.Closed.append' h₀ hΓ) (.var rfl)
      (.var rfl))
    ⟨Tx, ⟨by usage_closed, by usage_closed⟩, Tf, ⟨by usage_closed, by usage_closed⟩, trivial⟩
  simpa [Term.fmapE_closed.inst, Term.map_closed.inst, Term.mkSig_closed.inst,
    Term.fmapMaybe_closed.inst, Term.joinMb_closed.inst, Term.renew_closed.inst] using h

/-- `watch (nothing :: mkSig (watch xs)) = watch (map joinMb xs)`, for any `xs`. -/
lemma LogEq.Plus.watch_join {i B} {xs : Term} (hB : B.Closed) (hΓ : Ctx.Closed Γ)
    (Tx : Γ ⊢[Δ] xs ⦂ .sig ((B ⨁ 𝟭) ⨁ 𝟭)) :
    LogEq.Plus Δ Γ i
      (Term.watch (Term.sig (B ⨁ 𝟭) (Term.in2 Term.unit)
        (Term.app (Term.mkSig (B ⨁ 𝟭)) (Term.watch xs))))
      (Term.watch (Term.app (Term.app (Term.map (B ⨁ 𝟭)) Term.joinMb) xs)) (Ⓔ B) := by
  have h₀ : Ctx.Closed [.sig ((B ⨁ 𝟭) ⨁ 𝟭)] :=
    Ctx.Closed.cons (.sig (.sum (.sum hB .unit) .unit)) Ctx.Closed.nil
  have h : LogEq.Plus Δ Γ i _ _ _ := Mode.LogEq.instantiate (m := .eq) (σ := [xs]) hΓ h₀
    (EqJ.watch_join (Γ := [.sig ((B ⨁ 𝟭) ⨁ 𝟭)] ++ Γ) (xs := Term.var 0) hB
      (.var rfl)).presupposition
    (LogEq.Plus.watch_join_var (i := i) hB (Ctx.Closed.append' h₀ hΓ) (.var rfl))
    ⟨Tx, ⟨by usage_closed, by usage_closed⟩, trivial⟩
  simpa [Term.fmapE_closed.inst, Term.map_closed.inst, Term.mkSig_closed.inst,
    Term.fmapMaybe_closed.inst, Term.joinMb_closed.inst, Term.renew_closed.inst] using h

/-- `watch (s :: t) = watch (s' :: t)`, for any `s`, `s'`, `t`. -/
lemma LogEq.Plus.watch_head {i A} {s s' t : Term} (hA : A.Closed) (hΓ : Ctx.Closed Γ)
    (Ts : Γ ⊢[Δ] s ⦂ A ⨁ 𝟭) (Ts' : Γ ⊢[Δ] s' ⦂ A ⨁ 𝟭) (Tt : Γ ⊢[Δ] t ⦂ Ⓔ (.sig (A ⨁ 𝟭))) :
    LogEq.Plus Δ Γ i (Term.watch (Term.sig (A ⨁ 𝟭) s t)) (Term.watch (Term.sig (A ⨁ 𝟭) s' t))
      (Ⓔ A) := by
  have hM : (A ⨁ 𝟭).Closed := .sum hA .unit
  have h₀ : Ctx.Closed [Ⓔ (.sig (A ⨁ 𝟭)), A ⨁ 𝟭, A ⨁ 𝟭] :=
    Ctx.Closed.cons (.delayE (.sig hM)) (Ctx.Closed.cons hM (Ctx.Closed.cons hM Ctx.Closed.nil))
  have h : LogEq.Plus Δ Γ i _ _ _ := Mode.LogEq.instantiate (m := .eq) (σ := [t, s', s]) hΓ h₀
    (EqJ.watch_head (Γ := [Ⓔ (.sig (A ⨁ 𝟭)), A ⨁ 𝟭, A ⨁ 𝟭] ++ Γ) (s := Term.var 2)
      (s' := Term.var 1) (t := Term.var 0) hA (.var rfl) (.var rfl) (.var rfl)).presupposition
    (.single (LogEq.watch_head (i := i) (Ctx.Closed.append' h₀ hΓ) (.var rfl) (.var rfl)
      (.var rfl)))
    ⟨Tt, ⟨by usage_closed, by usage_closed⟩, Ts', ⟨by usage_closed, by usage_closed⟩, Ts,
      ⟨by usage_closed, by usage_closed⟩, trivial⟩
  simpa [Term.fmapE_closed.inst, Term.map_closed.inst, Term.mkSig_closed.inst,
    Term.fmapMaybe_closed.inst, Term.joinMb_closed.inst, Term.renew_closed.inst] using h

/-- `watch (map just xs) = head ▹ tail xs`, for any `xs`. -/
lemma LogEq.Plus.watch_just {i A} {xs : Term} (hA : A.Closed) (hΓ : Ctx.Closed Γ)
    (Tx : Γ ⊢[Δ] xs ⦂ .sig A) :
    LogEq.Plus Δ Γ i (Term.watch (Term.app (Term.app (Term.map (A ⨁ 𝟭)) Term.justFn) xs))
      (Term.app (Term.app Term.fmapE (Term.lam (Term.head x₀))) (Term.tail xs)) (Ⓔ A) := by
  have h₀ : Ctx.Closed [.sig A] :=
    Ctx.Closed.cons (.sig hA) Ctx.Closed.nil
  have h : LogEq.Plus Δ Γ i _ _ _ := Mode.LogEq.instantiate (m := .eq) (σ := [xs]) hΓ h₀
    (EqJ.watch_just (Γ := [.sig A] ++ Γ) (xs := Term.var 0) hA (.var rfl)).presupposition
    (.single (LogEq.watch_just (i := i) hA (Ctx.Closed.append' h₀ hΓ) (.var rfl)))
    ⟨Tx, ⟨by usage_closed, by usage_closed⟩, trivial⟩
  simpa [Term.fmapE_closed.inst, Term.map_closed.inst, Term.mkSig_closed.inst,
    Term.fmapMaybe_closed.inst, Term.joinMb_closed.inst, Term.renew_closed.inst] using h

/-- `watch (s :: (map (λ _ . nothing) ▹ d)) = never`, for any `s`, `d`. -/
lemma LogEq.Plus.watch_nothing {i A B} {s d : Term} (hA : A.Closed) (hB : B.Closed)
    (hΓ : Ctx.Closed Γ) (Ts : Γ ⊢[Δ] s ⦂ A ⨁ 𝟭) (Td : Γ ⊢[Δ] d ⦂ Ⓔ (.sig B)) :
    LogEq.Plus Δ Γ i (Term.watch (Term.sig (A ⨁ 𝟭) s
        (Term.app (Term.app Term.fmapE (Term.app (Term.map (A ⨁ 𝟭)) Term.nothingFn)) d)))
      Term.never (Ⓔ A) := by
  have h₀ : Ctx.Closed [Ⓔ (.sig B), A ⨁ 𝟭] :=
    Ctx.Closed.cons (.delayE (.sig hB)) (Ctx.Closed.cons (.sum hA .unit) Ctx.Closed.nil)
  have h : LogEq.Plus Δ Γ i _ _ _ := Mode.LogEq.instantiate (m := .eq) (σ := [d, s]) hΓ h₀
    (EqJ.watch_nothing (Γ := [Ⓔ (.sig B), A ⨁ 𝟭] ++ Γ) (s := Term.var 1) (d := Term.var 0) hA hB
      (.var rfl) (.var rfl)).presupposition
    (.single (LogEq.watch_nothing (i := i) hA hB (Ctx.Closed.append' h₀ hΓ) (.var rfl) (.var rfl)))
    ⟨Td, ⟨by usage_closed, by usage_closed⟩, Ts, ⟨by usage_closed, by usage_closed⟩, trivial⟩
  simpa [Term.fmapE_closed.inst, Term.map_closed.inst, Term.mkSig_closed.inst,
    Term.fmapMaybe_closed.inst, Term.joinMb_closed.inst, Term.renew_closed.inst] using h

/-- `(λ w . λ u . head w) (renew x d) = λ u . head x`, for a variable `x` and any `d`. -/
lemma LogEq.Plus.renew_head {i A B C x} {d : Term} (hA : A.Closed) (hB : B.Closed)
    (hC : C.Closed) (hΓ : Ctx.Closed Γ) (Tx : Γ ⊢[Δ] Term.var x ⦂ .sig A)
    (Td : Γ ⊢[Δ] d ⦂ Ⓔ B) :
    LogEq.Plus Δ Γ i (Term.app (Term.lam (Term.lam (Term.head (Term.var 1))))
        (Term.app (Term.app (Term.renew A) (Term.var x)) d))
      (Term.lam (Term.head (Term.var (x + 1)))) (C ⟶ A) := by
  have hT : (Ⓔ B).Closed := .delayE hB
  have Tx' : (Ⓔ B :: Γ) ⊢[Δ] Term.var (x + 1) ⦂ .sig A := Tx.shift0
  have h : LogEq.Plus Δ Γ i _ _ _ := Mode.LogEq.subst (m := .eq) hT hΓ
    (EqJ.renew_head (Γ := Ⓔ B :: Γ) (d := Term.var 0) hA hB hC Tx' (.var rfl)).presupposition
    (.single (LogEq.renew_head (i := i) hA hB hC (hΓ.cons hT) Tx' (.var rfl))) Td
    ⟨by usage_closed, by usage_closed⟩
  simpa [Term.fmapE_closed.inst, Term.map_closed.inst, Term.mkSig_closed.inst,
    Term.fmapMaybe_closed.inst, Term.joinMb_closed.inst, Term.renew_closed.inst] using h

/-- `mkSig (f ▹ watch xs) ≗ mkSig (watch (map (fmap f) xs))`, for any `f`, `xs`. -/
lemma LogEqO.Plus.watch_map_mkSig {i A B} {f xs : Term} (hA : A.Closed) (hB : B.Closed)
    (hΓ : Ctx.Closed Γ) (Tf : Γ ⊢[Δ] f ⦂ A ⟶ B) (Tx : Γ ⊢[Δ] xs ⦂ .sig (A ⨁ 𝟭)) :
    LogEqO.Plus Δ Γ i (Term.app (Term.mkSig B) (Term.app (Term.app Term.fmapE f) (Term.watch xs)))
      (Term.app (Term.mkSig B)
        (Term.watch (Term.app (Term.app (Term.map (B ⨁ 𝟭)) (Term.app Term.fmapMaybe f)) xs)))
      (Ⓔ (.sig B)) := by
  have h₀ : Ctx.Closed [.sig (A ⨁ 𝟭), A ⟶ B] :=
    Ctx.Closed.cons (.sig (.sum hA .unit)) (Ctx.Closed.cons (.arr hA hB) Ctx.Closed.nil)
  have h : LogEqO.Plus Δ Γ i _ _ _ := Mode.LogEq.instantiate (m := .own) (σ := [xs, f]) hΓ h₀
    (EqJ.watch_map_mkSig (Γ := [.sig (A ⨁ 𝟭), A ⟶ B] ++ Γ) (f := Term.var 1) (xs := Term.var 0)
      hA hB (.var rfl) (.var rfl)).presupposition
    (LogEqO.Plus.watch_map_mkSig_var (i := i) hA hB (Ctx.Closed.append' h₀ hΓ) (.var rfl)
      (.var rfl))
    ⟨Tx, ⟨by usage_closed, by usage_closed⟩, Tf, ⟨by usage_closed, by usage_closed⟩, trivial⟩
  simpa [Term.fmapE_closed.inst, Term.map_closed.inst, Term.mkSig_closed.inst,
    Term.fmapMaybe_closed.inst, Term.joinMb_closed.inst, Term.renew_closed.inst] using h

/-- **Keep for a signal** at any terms `f`, `u`. -/
lemma LogEqO.keepS {i A B C} {f u : Term} {x z : Nat} (hA : A.Closed) (hB : B.Closed)
    (hC : C.Closed) (hΓ : Ctx.Closed Γ) (Tf : Γ ⊢[Δ] f ⦂ B ⟶ .sig A ⟶ C) (Tu : Γ ⊢[Δ] u ⦂ Ⓔ B)
    (Tx : Γ ⊢[Δ] Term.var x ⦂ A) (Tz : Γ ⊢[Δ] Term.var z ⦂ Ⓔ (.sig A)) :
    LogEqO.Plus Δ Γ i (keepSL A f u x z) (keepSR A f u x z) (Ⓔ ((C ⨁ .sig A) ⨁ (B ⨂ .sig A))) := by
  have hT : (Ⓔ B).Closed := .delayE hB
  have Tx' : (Ⓔ B :: Γ) ⊢[Δ] Term.var (x + 1) ⦂ A := Tx.shift0
  have Tz' : (Ⓔ B :: Γ) ⊢[Δ] Term.var (z + 1) ⦂ Ⓔ (.sig A) := Tz.shift0
  have h : LogEqO.Plus Δ Γ i _ _ _ := Mode.LogEq.subst (m := .own) hT hΓ
    (EqJ.keepS (Γ := Ⓔ B :: Γ) (u := Term.var 0) hA hB hC Tf.shift0 (.var rfl) Tx'
      Tz').presupposition
    (LogEqO.keepS_fn (i := i) hA hB hC (hΓ.cons hT) Tf.shift0 (.var rfl) Tx' Tz') Tu
    ⟨Usage.le_trans (by simp (disch := omega) [keepSL, Term.usage, Term.usage_shift_le,
        Term.usage_shift_self, Usage.later]; decide) Term.one_le_dupAt,
      Usage.le_trans (by simp (disch := omega) [keepSR, Term.usage, Term.usage_shift_le,
        Term.usage_shift_self, Usage.later]; decide) Term.one_le_dupAt⟩
  have s₁ : (f.shift 0).shift 1 = (f.shift 0).shift 0 := Term.shift_shift (Nat.le_refl 0)
  have s₂ : ((f.shift 0).shift 0).shift 2 = ((f.shift 0).shift 1).shift 0 :=
    Term.shift_shift (Nat.zero_le 1)
  have e₁ : ∀ {v}, (((f.shift 0).shift 0).shift 0).inst 2 v = (f.shift 0).shift 0 := by
    intro v; rw [← s₁, ← s₂, s₁, Term.inst_shift]
  have e₂ : ∀ {v}, ((f.shift 0).shift 0).inst 1 v = f.shift 0 := by
    intro v; rw [← s₁, Term.inst_shift]
  simpa [keepSL, keepSR, Term.inst, Term.fmapE_closed.inst, Term.mapLeft_closed.inst, e₁, e₂]
    using h

end Terms

--------------
-- Validity --
--------------

/-- **Validity.** A derivable judgement holds at every index in the chains of its mode's
relation, for any closed context. -/
theorem EqJ.logEq {Δ m Γ s t A} : EqJ Δ m Γ s t A → Ctx.Closed Γ →
    ∀ i, m.LogEq Δ Γ i s t A := by
  intro E
  induction E with
  | refl T => intro hΓ i; exact .single (reflexivity _ T hΓ)
  | sym E ih => intro hΓ i; exact (ih hΓ i).symm E.presupposition.left Mode.Rel.symm
  | trans E₁ _ ih₁ ih₂ => intro hΓ i; exact (ih₁ hΓ i).trans E₁.presupposition.right (ih₂ hΓ i)
  -- congruence: one argument
  | in1 hB E ih =>
      intro hΓ i; exact E.map₁ (ih hΓ i) (fun _ _ h => LogEqR.in1 h) (fun T => .in1 hB T)
  | in2 hA E ih =>
      intro hΓ i; exact E.map₁ (ih hΓ i) (fun _ _ h => LogEqR.in2 h) (fun T => .in2 hA T)
  | pr1 E ih => intro hΓ i; exact E.map₁ (ih hΓ i) (fun _ _ h => LogEqR.pr1 h) (fun T => .pr1 T)
  | pr2 E ih => intro hΓ i; exact E.map₁ (ih hΓ i) (fun _ _ h => LogEqR.pr2 h) (fun T => .pr2 T)
  | wait E ih =>
      intro hΓ i
      exact E.map₁ (ih hΓ i) (fun _ _ h => LogEqR.wait h (reflBelow _)) (fun T => .wait T)
  | head E ih => intro hΓ i; exact E.map₁ (ih hΓ i) (fun _ _ h => LogEqR.head h) (fun T => .head T)
  | tail E ih => intro hΓ i; exact E.map₁ (ih hΓ i) (fun _ _ h => LogEqR.tail h) (fun T => .tail T)
  | watch E ih =>
      intro hΓ i; exact E.map₁ (ih hΓ i) (fun _ _ h => LogEqR.watch h) (fun T => .watch T)
  | lam hA E ih =>
      intro hΓ i
      exact E.map₁ (ih (hΓ.cons hA) i)
        (fun T₁ T₂ h => LogEq.lam hA hΓ ⟨T₁, T₂⟩ h) (fun T => .lam hA T)
  | fix hA E ih =>
      intro hΓ i
      exact E.map₁ (ih (hΓ.cons (.delayA hA)) i)
        (fun T₁ T₂ h => LogEq.fix hA hΓ ⟨T₁, T₂⟩ h) (fun T => .fix hA T)
  | delay E ih =>
      intro hΓ i; have p := E.presupposition
      exact Mode.LogEq.delay hΓ p.left p.right fun j _ => ih hΓ j
  -- strong induction on the index: under `delay`, `u` and `fix t` are related one index down
  | fix_unique hA Tt Tu _ ih =>
      intro hΓ i
      have hδ : (Ⓐ _).Closed := .delayA hA
      have Tl := HasType.lam hδ Tt
      have Tf := HasType.fix hA Tt
      have hg : ∀ {b v : Term} {B}, b.usage 0 false ≤ (Term.delay v).dupAt B := by
        intro b v B; rw [Term.Stable.dupAt .delay]; exact Usage.le_thunk _
      induction i using Nat.strong_induction_on with
      | _ i IH =>
        have h₂ := (LogEq.Plus.beta (i := i) hδ hΓ Tt (.delay Tu) hg).symm (.app Tl (.delay Tu)) LogEq.symm
        have h₃ := LogEq.Plus.map₂ hΓ (fun _ _ hs ht => LogEqR.app (CRel.substRel hΓ) hs ht)
          (fun T₁ T₂ => .app T₁ T₂) (.refl Tl) ⟨.delay Tu, .delay Tf⟩
          (.single (reflexivity i Tl hΓ)) (Mode.LogEq.delay (m := .eq) hΓ Tu Tf IH)
        have h₄ := LogEq.Plus.beta (i := i) hδ hΓ Tt (.delay Tf) hg
        exact (ih hΓ i).trans (HasType.inst (Γ₁ := []) Tt (.delay Tu)) (h₂.trans
          (.app Tl (.delay Tu)) (h₃.trans (.app Tl (.delay Tf)) (h₄.trans
            (HasType.inst (Γ₁ := []) Tt (.delay Tf)) (.single (LogEq.fix_unfold hA hΓ Tt).symm))))
  | cons hA E ih =>
      intro hΓ i; exact E.map₁ (ih hΓ i) (fun _ _ h => LogEqR.cons hA h) (fun T => .cons hA T)
  -- congruence: two arguments
  | pair E₁ E₂ ih₁ ih₂ =>
      intro hΓ i
      exact LogEq.Plus.map₂ hΓ (fun _ _ hs ht => LogEqR.pair (CRel.substRel hΓ) hs ht)
        (fun T₁ T₂ => .pair T₁ T₂) E₁.presupposition E₂.presupposition
        (ih₁ hΓ i) (ih₂ hΓ i)
  -- the heads with the left tail, then the tails (owned) with the right head
  | sig E₁ E₂ ih₁ ih₂ =>
      intro hΓ i
      have ps := E₁.presupposition
      have pt := E₂.presupposition
      have h₁ : LogEq.Plus _ _ _ (Term.sig _ _ _) (Term.sig _ _ _) _ :=
        (ih₁ hΓ i).map (F := (Term.sig _ · _)) ps.left ps.right
          (fun T₁ T₂ h => LogEq.sig_own hΓ ⟨T₁, T₂⟩ ⟨pt.left, pt.left⟩ h
            (.of_logEq (reflexivity _ pt.left hΓ)))
          (fun T => .sig T pt.left)
      have h₂ : LogEq.Plus _ _ _ (Term.sig _ _ _) (Term.sig _ _ _) _ :=
        (ih₂ hΓ i).map (F := (Term.sig _ _ ·)) pt.left pt.right
          (fun T₁ T₂ h => LogEq.sig_own hΓ ⟨ps.right, ps.right⟩ ⟨T₁, T₂⟩
            (reflexivity _ ps.right hΓ) h)
          (fun T => .sig ps.right T)
      exact h₁.trans (.sig ps.right pt.left) h₂
  | app E₁ E₂ ih₁ ih₂ =>
      intro hΓ i
      exact LogEq.Plus.map₂ hΓ (fun _ _ hs ht => LogEqR.app (CRel.substRel hΓ) hs ht)
        (fun T₁ T₂ => .app T₁ T₂) E₁.presupposition E₂.presupposition
        (ih₁ hΓ i) (ih₂ hΓ i)
  | select hA hB E₁ E₂ ih₁ ih₂ =>
      intro hΓ i
      exact LogEq.Plus.map₂ hΓ (fun _ _ hs ht => LogEqR.select (CRel.substRel hΓ) hA hB hs ht)
        (fun T₁ T₂ => .select hA hB T₁ T₂) E₁.presupposition E₂.presupposition
        (ih₁ hΓ i) (ih₂ hΓ i)
  | appE E₁ E₂ ih₁ ih₂ =>
      intro hΓ i
      exact LogEq.Plus.map₂ hΓ (fun _ _ hs ht => LogEqR.appE (CRel.substRel hΓ) hs ht)
        (fun T₁ T₂ => .appE T₁ T₂) E₁.presupposition E₂.presupposition
        (ih₁ hΓ i) (ih₂ hΓ i)
  | appA E₁ E₂ ih₁ ih₂ =>
      intro hΓ i
      exact LogEq.Plus.map₂ hΓ (fun _ _ hs ht => LogEqR.appA (CRel.substRel hΓ) hs ht)
        (fun T₁ T₂ => .appA T₁ T₂) E₁.presupposition E₂.presupposition
        (ih₁ hΓ i) (ih₂ hΓ i)
  -- congruence: `case`
  | case hA₁ hA₂ E₀ E₁ E₂ ih₀ ih₁ ih₂ =>
      intro hΓ i
      have p₀ := E₀.presupposition
      have p₁ := E₁.presupposition
      have p₂ := E₂.presupposition
      have hΓ₁ : Ctx.Closed (_ :: _) := hΓ.cons hA₁
      have hΓ₂ : Ctx.Closed (_ :: _) := hΓ.cons hA₂
      have c₀ : LogEq.Plus _ _ _ _ _ _ := (ih₀ hΓ i).map (F := fun x => Term.case x _ _)
        p₀.left p₀.right
        (fun _ _ h => LogEq.case hΓ h (reflexivity _ p₁.left hΓ₁) (reflexivity _ p₂.left hΓ₂))
        (fun T => .case hA₁ hA₂ T p₁.left p₂.left)
      have c₁ := LogEq.Plus.case₁ hA₁ hA₂ hΓ p₀.right p₁.left p₁.right p₂.left (ih₁ hΓ₁ i)
      have c₂ := LogEq.Plus.case₂ hA₁ hA₂ hΓ p₀.right p₁.right p₂.left p₂.right (ih₂ hΓ₂ i)
      exact (c₀.trans (.case hA₁ hA₂ p₀.right p₁.left p₂.left) c₁).trans
        (.case hA₁ hA₂ p₀.right p₁.right p₂.left) c₂
  -- congruence: `recur`
  | recur hA hB E₁ E₂ ih₁ ih₂ =>
      intro hΓ i
      have p₁ := E₁.presupposition
      have p₂ := E₂.presupposition
      have hΓ₁ : Ctx.Closed (_ :: _) :=
        hΓ.cons (Typ.Wf.sub (hA.mu_body.mono (by omega)) (Typ.Wf.prod hA hB))
      have c₂ : LogEq.Plus _ _ _ _ _ _ := (ih₂ hΓ i).map (F := fun x => Term.recur _ _ _ x)
        p₂.left p₂.right
        (fun _ _ h => LogEq.recur hA hB hΓ (.refl p₁.left) (reflexivity _ p₁.left hΓ₁) h)
        (fun T => .recur hA hB p₁.left T)
      have c₁ : LogEq.Plus _ _ _ _ _ _ := (ih₁ hΓ₁ i).map (F := fun x => Term.recur _ _ x _)
        p₁.left p₁.right
        (fun T₁ T₂ h => LogEq.recur hA hB hΓ ⟨T₁, T₂⟩ h (reflexivity _ p₂.right hΓ))
        (fun T => .recur hA hB T p₂.right)
      exact c₂.trans (.recur hA hB p₁.left p₂.right) c₁
  -- computation
  | beta hA Tb Tu hg => intro hΓ i; exact LogEq.Plus.beta hA hΓ Tb Tu hg
  | let_value hA hD hDD Tt Tb Tu =>
      intro hΓ i; exact .single (LogEq.let_value hA hD hDD hΓ Tt Tb Tu)
  | pr1_beta Ts Tt => intro hΓ i; exact .single (LogEq.pr1_beta hΓ Ts Tt)
  | pr2_beta Ts Tt => intro hΓ i; exact .single (LogEq.pr2_beta hΓ Ts Tt)
  | case_in1 hA₁ _ Tu Tb₁ _ => intro hΓ i; exact .single (LogEq.case_in1 hA₁ hΓ Tu Tb₁)
  | case_in2 _ hA₂ Tu _ Tb₂ => intro hΓ i; exact .single (LogEq.case_in2 hA₂ hΓ Tu Tb₂)
  | head_let hA Tc Ta Td => intro hΓ i; exact .single (LogEq.head_let hA hΓ Tc Ta Td)
  | recur_cons hA hB Ts Tu => intro hΓ i; exact .single (LogEq.recur_cons hA hB hΓ Ts Tu)
  | fix_unfold hA Tt => intro hΓ i; exact .single (LogEq.fix_unfold hA hΓ Tt)
  | appA_delay Ts Tt => intro hΓ i; exact .single (LogEq.appA_delay hΓ Ts Tt)
  | appA_id hA Ta => intro hΓ i; exact .single (LogEq.appA_id hA hΓ Ta)
  | appA_comp hA hB hC Tu Tv Tw => intro hΓ i; exact .single (LogEq.appA_comp hA hB hC hΓ Tu Tv Tw)
  | appA_interchange hA hB Tu Ty => intro hΓ i; exact .single (LogEq.appA_interchange hA hB hΓ Tu Ty)
  | appA_const hA Ta Tt => intro hΓ i; exact LogEq.Plus.appA_const hA hΓ Ta Tt
  | appA_swap hA hB Ta Tb => intro hΓ i; exact LogEq.Plus.appA_swap hA hB hΓ Ta Tb
  | sig_eta Tv => intro hΓ i; exact .single (LogEq.sig_eta hΓ Tv)
  | prod_eta Tv => intro hΓ i; exact .single (LogEq.prod_eta hΓ Tv)
  | unit_eta Ts => intro hΓ i; exact LogEq.Plus.unit_eta hΓ Ts
  | appE_id hA Td => intro hΓ i; exact .single (LogEq.appE_id hA hΓ Td)
  | appE_comp hA _ Tf Tg Td => intro hΓ i; exact .single (LogEq.appE_comp hA hΓ Tf Tg Td)
  | appE_never hA hB Td => intro hΓ i; exact .single (LogEq.appE_never hA hB hΓ Td)
  | select_neverR hA hB Tt => intro hΓ i; exact .single (LogEq.select_neverR hA hB hΓ Tt)
  | eta hA Tv => intro hΓ i; exact .single (LogEq.eta hA hΓ Tv)
  | sum_eta hA₁ hA₂ Tt => intro hΓ i; exact .single (LogEq.sum_eta hA₁ hA₂ hΓ Tt)
  | select_appE hA hB hA' hB' Tg Th Ta Tb =>
      intro hΓ i; exact .single (LogEq.select_appE hA hB hA' hB' hΓ Tg Th Ta Tb)
  | select_diag_fst hA Tf Tg Td =>
      intro hΓ i; exact .single (LogEq.select_diag_fst hA hΓ Tf Tg Td)
  | select_comm hA hB Ta Tb => intro hΓ i; exact .single (LogEq.select_comm hA hB hΓ Ta Tb)
  | select_assoc hA hB hC Ta Tb Tc =>
      intro hΓ i; exact .single (LogEq.select_assoc hA hB hC hΓ Ta Tb Tc)
  | tail_self hA Tv => intro hΓ i; exact .single (LogEq.tail_self hA hΓ Tv)
  | watch_map_value hA hB hD Tf Tv => intro hΓ i; exact LogEq.Plus.watch_map_value hA hB hD hΓ Tf Tv
  | watch_join hB Tv => intro hΓ i; exact LogEq.Plus.watch_join hB hΓ Tv
  | watch_head hA Ts Ts' Tt => intro hΓ i; exact LogEq.Plus.watch_head hA hΓ Ts Ts' Tt
  | watch_just hA Tv => intro hΓ i; exact LogEq.Plus.watch_just hA hΓ Tv
  | watch_nothing hA hB Ts Td => intro hΓ i; exact LogEq.Plus.watch_nothing hA hB hΓ Ts Td
  | watch_never hA Ts => intro hΓ i; exact .single (LogEq.watch_never hA hΓ Ts)
  | tail_never hA Ts => intro hΓ i; exact .single (LogEq.tail_never hA hΓ Ts)
  | renew_head hA hB hC Tx Td =>
      intro hΓ i; exact LogEq.Plus.renew_head hA hB hC hΓ Tx Td
  | zip_head hA hB hC Tx Ty =>
      intro hΓ i; exact .single (LogEq.zip_head hA hB hC hΓ Tx Ty)
  -- owned equality
  | own_eq E ih => intro hΓ i; exact E.map₁ (F := id) (ih hΓ i) (fun _ _ h => LogEqO.of_logEq h) id
  | eq_of_own hA E ih =>
      intro hΓ i; exact E.map₁ (F := id) (ih hΓ i) (fun _ _ h => LogEqO.toLogEq hA h) id
  | own_lam hA E ih =>
      intro hΓ i
      exact E.map₁ (ih (hΓ.cons hA) i)
        (fun T₁ T₂ h => LogEqO.lam hA hΓ ⟨T₁, T₂⟩ h) (fun T => .lam hA T)
  | own_app E Tu ih =>
      intro hΓ i
      exact E.map₁ (F := (Term.app · _)) (ih hΓ i)
        (fun _ _ h => LogEqO.app hΓ h Tu) (fun T => .app T Tu)
  | own_pair E₁ E₂ ih₁ ih₂ =>
      intro hΓ i
      have ps := E₁.presupposition
      have pt := E₂.presupposition
      have h₁ : LogEqO.Plus _ _ _ (Term.pair _ _) (Term.pair _ _) _ :=
        (ih₁ hΓ i).map (F := (Term.pair · _)) ps.left ps.right
          (fun _ _ h => LogEqO.pairL hΓ h pt.left) (fun T => .pair T pt.left)
      have h₂ : LogEqO.Plus _ _ _ (Term.pair _ _) (Term.pair _ _) _ :=
        (ih₂ hΓ i).map (F := (Term.pair _ ·)) pt.left pt.right
          (fun _ _ h => LogEqO.pairR hΓ ps.right h) (fun T => .pair ps.right T)
      exact h₁.trans (.pair ps.right pt.left) h₂
  -- the heads with the left tail, then the tails with the right head
  | own_sig E₁ E₂ ih₁ ih₂ =>
      intro hΓ i
      have ps := E₁.presupposition
      have pt := E₂.presupposition
      have h₁ : LogEqO.Plus _ _ _ (Term.sig _ _ _) (Term.sig _ _ _) _ :=
        (ih₁ hΓ i).map (F := (Term.sig _ · _)) ps.left ps.right
          (fun T₁ T₂ h => LogEqO.sig_head hΓ ⟨T₁, T₂⟩ pt.left h) (fun T => .sig T pt.left)
      have h₂ : LogEqO.Plus _ _ _ (Term.sig _ _ _) (Term.sig _ _ _) _ :=
        (ih₂ hΓ i).map (F := (Term.sig _ _ ·)) pt.left pt.right
          (fun T₁ T₂ h => .of_logEq (LogEq.sig_own hΓ ⟨ps.right, ps.right⟩ ⟨T₁, T₂⟩
            (reflexivity _ ps.right hΓ) h))
          (fun T => .sig ps.right T)
      exact h₁.trans (.sig ps.right pt.left) h₂
  | own_in1 hB E ih =>
      intro hΓ i; exact E.map₁ (ih hΓ i) (fun _ _ h => LogEqO.in1 h) (fun T => .in1 hB T)
  | own_in2 hA E ih =>
      intro hΓ i; exact E.map₁ (ih hΓ i) (fun _ _ h => LogEqO.in2 h) (fun T => .in2 hA T)
  | own_pr1 E ih => intro hΓ i; exact E.map₁ (ih hΓ i) (fun _ _ h => LogEqO.pr1 h) (fun T => .pr1 T)
  | own_pr2 E ih => intro hΓ i; exact E.map₁ (ih hΓ i) (fun _ _ h => LogEqO.pr2 h) (fun T => .pr2 T)
  | own_wait E ih =>
      intro hΓ i
      exact E.map₁ (ih hΓ i)
        (fun _ _ h => .of_logEq (LogEqR.wait h.toLogEq_chan (reflBelow _))) (fun T => .wait T)
  -- one branch, then the other, each against the other fixed
  | own_case hA₁ hA₂ Tu E₁ E₂ ih₁ ih₂ =>
      intro hΓ i
      have p₁ := E₁.presupposition
      have p₂ := E₂.presupposition
      have hΓ₁ : Ctx.Closed (_ :: _) := hΓ.cons hA₁
      have hΓ₂ : Ctx.Closed (_ :: _) := hΓ.cons hA₂
      have c₁ : LogEqO.Plus _ _ _ _ _ _ := (ih₁ hΓ₁ i).map (F := fun x => Term.case _ x _)
        p₁.left p₁.right
        (fun _ _ h => LogEqO.case hΓ Tu h (.of_logEq (reflexivity _ p₂.left hΓ₂)))
        (fun T => .case hA₁ hA₂ Tu T p₂.left)
      have c₂ : LogEqO.Plus _ _ _ _ _ _ := (ih₂ hΓ₂ i).map (F := fun x => Term.case _ _ x)
        p₂.left p₂.right
        (fun _ _ h => LogEqO.case hΓ Tu (.of_logEq (reflexivity _ p₁.right hΓ₁)) h)
        (fun T => .case hA₁ hA₂ Tu p₁.right T)
      exact c₁.trans (.case hA₁ hA₂ Tu p₁.right p₂.left) c₂
  | own_appE Td E ih =>
      intro hΓ i; exact E.map₁ (ih hΓ i) (fun _ _ h => LogEqO.appE hΓ Td h) (fun T => .appE Td T)
  | own_appA E Tu ih =>
      intro hΓ i
      exact E.map₁ (F := (Term.appA · _)) (ih hΓ i)
        (fun _ _ h => LogEqO.appA hΓ h Tu) (fun T => .appA T Tu)
  | own_selectL hA hB E Tu ih =>
      intro hΓ i
      exact E.map₁ (F := (Term.select · _)) (ih hΓ i)
        (fun _ _ h => LogEqO.selectL hA hB hΓ h Tu) (fun T => .select hA hB T Tu)
  | own_head E ih =>
      intro hΓ i; exact E.map₁ (ih hΓ i) (fun _ _ h => LogEqO.head h) (fun T => .head T)
  | own_tail E ih =>
      intro hΓ i; exact E.map₁ (ih hΓ i) (fun _ _ h => LogEqO.tail h) (fun T => .tail T)
  | own_watch E ih =>
      intro hΓ i; exact E.map₁ (ih hΓ i) (fun _ _ h => LogEqO.watch h) (fun T => .watch T)
  | own_cons hA E ih =>
      intro hΓ i; exact E.map₁ (ih hΓ i) (fun _ _ h => LogEqO.cons hA h) (fun T => .cons hA T)
  | own_delay E ih =>
      intro hΓ i; have p := E.presupposition
      exact Mode.LogEq.delay hΓ p.left p.right fun j _ => ih hΓ j
  | tail_sig Ts Tt => intro hΓ i; exact .single (LogEqO.tail_sig hΓ Ts Tt)
  | keepS hA hB hC Tf Tu Tx Tz =>
      intro hΓ i; exact LogEqO.keepS hA hB hC hΓ Tf Tu Tx Tz
  | watch_map_mkSig hA hB Tf Tv => intro hΓ i; exact LogEqO.Plus.watch_map_mkSig hA hB hΓ Tf Tv

end Equality
