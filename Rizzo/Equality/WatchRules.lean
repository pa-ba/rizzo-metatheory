import Rizzo.Equality.WatchMap
import Rizzo.Equality.BetaChain
import Rizzo.Equality.BetaAffine

/-!
The `Term.watch` rules in their map forms, from the lemmas `LogEq.watch_map_value`,
`LogEq.watch_join` and `LogEqO.watch_map_mkSig`, which state the mapped signal with `mkSig`:
`map h xs` is `h (head xs) :: mkSig ((λ y . h (head y)) ▹ tail xs)`, by induction on the index.
-/

open Typ Term

namespace Equality

variable {Δ : ChanCtx} {Γ : Ctx}

--------------------------------------
-- Chains through term formers      --
--------------------------------------

/-- A chain at every index gives one under `delay` at every index, by `LogEq.zeroA` at `0`. -/
lemma LogEq.Plus.delay_all {s t A} (hΓ : Ctx.Closed Γ) (Ts : Γ ⊢[Δ] s ⦂ A) (Tt : Γ ⊢[Δ] t ⦂ A)
    (h : ∀ j, LogEq.Plus Δ Γ j s t A) : ∀ i, LogEq.Plus Δ Γ i (Term.delay s) (Term.delay t) (Ⓐ A)
  | 0 => .single (LogEq.zeroA hΓ (.delay Ts) (.delay Tt))
  | i + 1 => LogEq.Plus.delay_succ hΓ Ts Tt (h i)

/-- A chain reversed. -/
lemma LogEq.Plus.symm' {i s t A} (Ts : Γ ⊢[Δ] s ⦂ A) :
    LogEq.Plus Δ Γ i s t A → LogEq.Plus Δ Γ i t s A :=
  fun h => h.symm Ts LogEq.symm

/-- A chain of equations is one of owned equations. -/
lemma LogEq.Plus.toOwn {i s t A} (Ts : Γ ⊢[Δ] s ⦂ A) (Tt : Γ ⊢[Δ] t ⦂ A) :
    LogEq.Plus Δ Γ i s t A → LogEqO.Plus Δ Γ i s t A :=
  fun h => h.map (F := id) Ts Tt (fun _ _ l => LogEqO.of_logEq l) id

/-- The variable `0` of a chain instantiated by a stable term: β backwards, the chain
under `λ`, β. -/
lemma LogEq.Plus.inst_stable {i s t u A B} (hA : A.Closed) (hΓ : Ctx.Closed Γ)
    (Ts : (A :: Γ) ⊢[Δ] s ⦂ B) (Tt : (A :: Γ) ⊢[Δ] t ⦂ B) (Tu : Γ ⊢[Δ] u ⦂ A) (S : u.Stable 0) :
    LogEq.Plus Δ (A :: Γ) i s t B → LogEq.Plus Δ Γ i (s.inst 0 u) (t.inst 0 u) B :=
  fun h =>
    ((LogEq.Plus.beta_stable hA hΓ Ts Tu S).symm' (.app (.lam hA Ts) Tu)).trans
      (.app (.lam hA Ts) Tu)
      (((h.lam' hA hΓ Ts Tt).app_l hΓ (.lam hA Ts) (.lam hA Tt) Tu).trans (.app (.lam hA Tt) Tu)
        (LogEq.Plus.beta_stable hA hΓ Tt Tu S))

--------------------------------------
-- `map` as `mkSig`                 --
--------------------------------------

/-- The body of `map`: `fix r . λ f s . let x = head s in let xs = tail s in
f x :: (delay (λ r' . r' f) ⊛ r ⧁ xs)`, with `r` and `f` given as `r'`, `f'`. -/
private def mapBody (B : Typ) (rt ft : Term) : Term :=
  Term.app (Term.lam (Term.app (Term.lam (Term.sig B (Term.app ft (Term.var 1))
    (Term.appE (Term.appA (Term.delay (Term.lam (Term.app (Term.var 0) (ft.shift 0)))) rt)
        (Term.var 0)))) (Term.tail (Term.var 1)))) (Term.head (Term.var 0))

/-- `map h xs` at `h`, `xs` is `h (head xs) :: mkSig ((λ y . h (head y)) ▹ tail xs)`. -/
private def mapRhs (B : Typ) (h x : Nat) : Term :=
  Term.sig B (Term.app (Term.var h) (Term.head (Term.var x))) (Term.app (Term.mkSig B)
    (Term.app (Term.app Term.fmapE (Term.lam (Term.app (Term.var (h + 1)) (Term.head x₀))))
        (Term.tail (Term.var x))))

lemma HasType.mapRhs {A B : Typ} {h x} (hA : A.Closed) (hB : B.Closed) (Th : Γ ⊢[Δ] Term.var h ⦂ A
    ⟶ B)
    (Tx : Γ ⊢[Δ] Term.var x ⦂ .sig A) : Γ ⊢[Δ] mapRhs B h x ⦂ .sig B :=
  .sig (.app Th (.head Tx)) (.app (HasType.mkSig hB) (.app (.app (HasType.fmapE (.sig hA) hB)
    (.lam (.sig hA) (.app Th.shift0 (.head (.var rfl))))) (.tail Tx)))

/-- The body of `λ y . h (head y) :: mkSig ((λ y . h (head y)) ▹ tail xs)`, at `h`, `xs`. -/
private def lwBody (B : Typ) (h x : Nat) : Term :=
  Term.sig B (Term.app (Term.var (h + 1)) (Term.head x₀)) (Term.app (Term.mkSig B)
    (Term.app (Term.app Term.fmapE (Term.lam (Term.app (Term.var (h + 2)) (Term.head x₀))))
      (Term.tail (Term.var (x + 1)))))

lemma HasType.lwBody {A B : Typ} {h x} (hA : A.Closed) (hB : B.Closed) (Th : Γ ⊢[Δ] Term.var h ⦂ A
    ⟶ B)
    (Tx : Γ ⊢[Δ] Term.var x ⦂ .sig A) : (.sig A :: Γ) ⊢[Δ] lwBody B h x ⦂ .sig B :=
  .sig (.app Th.shift0 (.head (.var rfl))) (.app (HasType.mkSig hB) (.app (.app (HasType.fmapE
      (.sig hA) hB)
    (.lam (.sig hA) (.app Th.shift0.shift0 (.head (.var rfl))))) (.tail Tx.shift0)))

/-- `map h xs` unfolded to `h (head xs) :: (delay (λ _ . map h xs) ⧁ tail xs)`. -/
private theorem LogEq.Plus.map_unfold {A B : Typ} {i h x} (hA : A.Closed) (hB : B.Closed)
    (hΓ : Ctx.Closed Γ) (Th : Γ ⊢[Δ] Term.var h ⦂ A ⟶ B) (Tx : Γ ⊢[Δ] Term.var x ⦂ .sig A) :
    LogEq.Plus Δ Γ i (Term.app (Term.app (Term.map B) (Term.var h)) (Term.var x))
      (Term.sig B (Term.app (Term.var h) (Term.head (Term.var x)))
        (Term.appE (Term.delay (Term.lam (Term.app (Term.app (Term.map B) (Term.var (h + 1)))
            (Term.var (x + 1))))) (Term.tail (Term.var x))))
      (.sig B) := by
  have hSA : (Typ.sig A).Closed := .sig hA
  have hSB : (Typ.sig B).Closed := .sig hB
  have hAB : (A ⟶ B).Closed := .arr hA hB
  have hM : ((A ⟶ B) ⟶ .sig A ⟶ .sig B).Closed := .arr hAB (.arr hSA hSB)
  have TM : Γ ⊢[Δ] Term.map B ⦂ (A ⟶ B) ⟶ .sig A ⟶ .sig B := HasType.map hA hB
  -- the body of `fix`
  have TMB : (Ⓐ ((A ⟶ B) ⟶ .sig A ⟶ .sig B) :: Γ) ⊢[Δ]
      Term.lam (Term.lam (mapBody B (Term.var 4) (Term.var 3))) ⦂ (A ⟶ B) ⟶ .sig A ⟶ .sig B :=
    .lam hAB (.lam hSA (.app (.lam hA (.app (.lam (.delayE hSA) (.sig (.app (.var rfl) (.var rfl))
      (.appE (.appA (.delay (.lam hM (.app (.var rfl) (.var rfl)))) (.var rfl))
        (.var rfl)))) (.tail (.var rfl)))) (.head (.var rfl))))
  have L1 : LogEq.Plus Δ Γ i (Term.app (Term.app (Term.map B) (Term.var h)) (Term.var x))
      (Term.app (Term.app (Term.lam (Term.lam (mapBody B (Term.delay (Term.map B)) (Term.var 3))))
          (Term.var h)) (Term.var x)) (.sig B) :=
    ((LogEq.Plus.one (LogEq.fix_unfold hM hΓ TMB)).app_l hΓ TM (HasType.inst (Γ₁ := []) TMB (.delay
        TM))
      Th).app_l hΓ (.app TM Th) (.app (HasType.inst (Γ₁ := []) TMB (.delay TM)) Th) Tx
  -- β at `f := h`
  have TB2 : ((A ⟶ B) :: Γ) ⊢[Δ] Term.lam (mapBody B (Term.delay (Term.map B)) (Term.var 3)) ⦂ .sig
      A ⟶ .sig B :=
    .lam hSA (.app (.lam hA (.app (.lam (.delayE hSA) (.sig (.app (.var rfl) (.var rfl))
      (.appE (.appA (.delay (.lam hM (.app (.var rfl) (.var rfl)))) (.delay
          TM.shift0.shift0.shift0.shift0))
        (.var rfl)))) (.tail (.var rfl)))) (.head (.var rfl)))
  have L2 : LogEq.Plus Δ Γ i (Term.app (Term.app (Term.lam (Term.lam (mapBody B (Term.delay
      (Term.map B)) (Term.var 3)))) (Term.var h)) (Term.var x))
      (Term.app (Term.lam (mapBody B (Term.delay (Term.map B)) (Term.var (h + 3)))) (Term.var x))
          (.sig B) :=
    (LogEq.Plus.beta_stable hAB hΓ TB2 Th .var).app_l hΓ (.app (.lam hAB TB2) Th)
      (HasType.inst (Γ₁ := []) TB2 Th) Tx
  -- β at `s := xs`
  have TB3 : (.sig A :: Γ) ⊢[Δ] mapBody B (Term.delay (Term.map B)) (Term.var (h + 3)) ⦂ .sig B :=
    .app (.lam hA (.app (.lam (.delayE hSA) (.sig (.app Th.shift0.shift0.shift0 (.var rfl))
      (.appE (.appA (.delay (.lam hM (.app (.var rfl) Th.shift0.shift0.shift0.shift0)))
        (.delay TM.shift0.shift0.shift0)) (.var rfl)))) (.tail (.var rfl)))) (.head (.var rfl))
  have L3 : LogEq.Plus Δ Γ i (Term.app (Term.lam (mapBody B (Term.delay (Term.map B)) (Term.var (h
      + 3)))) (Term.var x))
      (Term.app (Term.lam (Term.app (Term.lam (Term.sig B (Term.app (Term.var (h + 2)) (Term.var 1))
        (Term.appE (Term.appA (Term.delay (Term.lam (Term.app (Term.var 0) (Term.var (h + 3)))))
            (Term.delay (Term.map B))) (Term.var 0))))
        (Term.tail (Term.var (x + 1))))) (Term.head (Term.var x))) (.sig B) :=
    LogEq.Plus.beta_stable hSA hΓ TB3 Tx .var
  -- β at `x := head xs`
  have TB4 : (A :: Γ) ⊢[Δ] Term.app (Term.lam (Term.sig B (Term.app (Term.var (h + 2)) (Term.var 1))
        (Term.appE (Term.appA (Term.delay (Term.lam (Term.app (Term.var 0) (Term.var (h + 3)))))
            (Term.delay (Term.map B))) (Term.var 0))))
        (Term.tail (Term.var (x + 1))) ⦂ .sig B :=
    .app (.lam (.delayE hSA) (.sig (.app Th.shift0.shift0 (.var rfl))
      (.appE (.appA (.delay (.lam hM (.app (.var rfl) Th.shift0.shift0.shift0)))
        (.delay TM.shift0.shift0)) (.var rfl)))) (.tail Tx.shift0)
  have hAff4 : Term.Affine 0 (Term.app (Term.lam (Term.sig B (Term.app
      (Term.var (h + 2)) (Term.var 1))
        (Term.appE (Term.appA (Term.delay (Term.lam (Term.app (Term.var 0) (Term.var (h + 3)))))
            (Term.delay (Term.map B))) (Term.var 0))))
        (Term.tail (Term.var (x + 1)))) := by
    simp [Term.Affine, Term.usage, Term.letIn, Term.map, show h + 2 ≠ 1 by omega, show h + 3 ≠ 2 by
        omega]; decide
  have L4 : LogEq.Plus Δ Γ i (Term.app (Term.lam (Term.app (Term.lam (Term.sig B (Term.app
      (Term.var (h + 2)) (Term.var 1))
        (Term.appE (Term.appA (Term.delay (Term.lam (Term.app (Term.var 0) (Term.var (h + 3)))))
            (Term.delay (Term.map B))) (Term.var 0))))
        (Term.tail (Term.var (x + 1))))) (Term.head (Term.var x)))
      (Term.app (Term.lam (Term.sig B (Term.app (Term.var (h + 1)) (Term.head (Term.var (x + 1))))
        (Term.appE (Term.appA (Term.delay (Term.lam (Term.app (Term.var 0) (Term.var (h + 2)))))
            (Term.delay (Term.map B))) (Term.var 0))))
        (Term.tail (Term.var x))) (.sig B) :=
    .single (LogEq.beta_affine hA hΓ TB4 (.head Tx) hAff4)
  -- β at `xs' := tail xs`
  have TB5 : (Ⓔ (.sig A) :: Γ) ⊢[Δ] Term.sig B (Term.app (Term.var (h + 1)) (Term.head (Term.var (x
      + 1))))
        (Term.appE (Term.appA (Term.delay (Term.lam (Term.app (Term.var 0) (Term.var (h + 2)))))
            (Term.delay (Term.map B))) (Term.var 0)) ⦂ .sig B :=
    .sig (.app Th.shift0 (.head Tx.shift0))
      (.appE (.appA (.delay (.lam hM (.app (.var rfl) Th.shift0.shift0)))
        (.delay TM.shift0)) (.var rfl))
  have hAff5 : Term.Affine 0 (Term.sig B (Term.app (Term.var (h + 1)) (Term.head
      (Term.var (x + 1))))
        (Term.appE (Term.appA (Term.delay (Term.lam (Term.app (Term.var 0) (Term.var (h + 2)))))
            (Term.delay (Term.map B))) (Term.var 0))) := by
    simp [Term.Affine, Term.usage, Term.letIn, Term.map, show h + 2 ≠ 1 by omega]; decide
  have L5 : LogEq.Plus Δ Γ i (Term.app (Term.lam (Term.sig B (Term.app (Term.var (h + 1))
      (Term.head (Term.var (x + 1))))
        (Term.appE (Term.appA (Term.delay (Term.lam (Term.app (Term.var 0) (Term.var (h + 2)))))
            (Term.delay (Term.map B))) (Term.var 0))))
        (Term.tail (Term.var x)))
      (Term.sig B (Term.app (Term.var h) (Term.head (Term.var x)))
        (Term.appE (Term.appA (Term.delay (Term.lam (Term.app (Term.var 0) (Term.var (h + 1)))))
            (Term.delay (Term.map B))) (Term.tail (Term.var x))))
      (.sig B) :=
    .single (LogEq.beta_affine (.delayE hSA) hΓ TB5 (.tail Tx) hAff5)
  -- `delay (λ r' . r' h) ⊛ delay map = delay (map h)`
  have TH : Γ ⊢[Δ] Term.app (Term.var h) (Term.head (Term.var x)) ⦂ B := .app Th (.head Tx)
  have Tr : Γ ⊢[Δ] Term.lam (Term.app (Term.var 0) (Term.var (h + 1))) ⦂ ((A ⟶ B) ⟶ .sig A ⟶ .sig
      B) ⟶ .sig A ⟶ .sig B :=
    .lam hM (.app (.var rfl) Th.shift0)
  have L6 : LogEq.Plus Δ Γ i
      (Term.sig B (Term.app (Term.var h) (Term.head (Term.var x)))
        (Term.appE (Term.appA (Term.delay (Term.lam (Term.app (Term.var 0) (Term.var (h + 1)))))
            (Term.delay (Term.map B))) (Term.tail (Term.var x))))
      (Term.sig B (Term.app (Term.var h) (Term.head (Term.var x)))
        (Term.appE (Term.delay (Term.app (Term.lam (Term.app (Term.var 0) (Term.var (h + 1))))
            (Term.map B))) (Term.tail (Term.var x)))) (.sig B) :=
    ((LogEq.Plus.one (LogEq.appA_delay hΓ Tr TM)).appE_l hΓ (.appA (.delay Tr) (.delay TM))
      (.delay (.app Tr TM)) (.tail Tx)).sig_r hΓ TH
      (.appE (.appA (.delay Tr) (.delay TM)) (.tail Tx)) (.appE (.delay (.app Tr TM)) (.tail Tx))
  have L7 : LogEq.Plus Δ Γ i
      (Term.sig B (Term.app (Term.var h) (Term.head (Term.var x)))
        (Term.appE (Term.delay (Term.app (Term.lam (Term.app (Term.var 0) (Term.var (h + 1))))
            (Term.map B))) (Term.tail (Term.var x))))
      (Term.sig B (Term.app (Term.var h) (Term.head (Term.var x))) (Term.appE (Term.delay (Term.app
          (Term.map B) (Term.var h))) (Term.tail (Term.var x))))
      (.sig B) :=
    ((LogEq.Plus.delay_all hΓ (.app Tr TM) (.app TM Th)
      (fun _ => LogEq.Plus.beta_stable hM hΓ (.app (.var rfl) Th.shift0) TM (.fix .lam0)) i).appE_l
          hΓ
        (.delay (.app Tr TM)) (.delay (.app TM Th)) (.tail Tx)).sig_r hΓ TH
      (.appE (.delay (.app Tr TM)) (.tail Tx)) (.appE (.delay (.app TM Th)) (.tail Tx))
  -- `tail xs = delay (λ _ . xs) ⧁ tail xs`, then composition
  have Tg : Γ ⊢[Δ] Term.lam (Term.var (x + 1)) ⦂ .sig A ⟶ .sig A := .lam hSA Tx.shift0
  have L8 : LogEq.Plus Δ Γ i
      (Term.sig B (Term.app (Term.var h) (Term.head (Term.var x))) (Term.appE (Term.delay (Term.app
          (Term.map B) (Term.var h))) (Term.tail (Term.var x))))
      (Term.sig B (Term.app (Term.var h) (Term.head (Term.var x)))
        (Term.appE (Term.delay (Term.app (Term.map B) (Term.var h))) (Term.appE (Term.delay
            (Term.lam (Term.var (x + 1)))) (Term.tail (Term.var x)))))
      (.sig B) :=
    ((LogEq.Plus.one (LogEq.tail_self hA hΓ Tx)).appE_r hΓ (.delay (.app TM Th)) (.tail Tx)
      (.appE (.delay Tg) (.tail Tx))).sig_r hΓ TH (.appE (.delay (.app TM Th)) (.tail Tx))
      (.appE (.delay (.app TM Th)) (.appE (.delay Tg) (.tail Tx)))
  have Tc : Γ ⊢[Δ] Term.lam (Term.app (Term.app (Term.map B) (Term.var (h + 1))) (Term.app
      (Term.lam (Term.var (x + 2))) (Term.var 0))) ⦂
      .sig A ⟶ .sig B :=
    .lam hSA (.app (.app TM.shift0 Th.shift0) (.app (.lam hSA Tx.shift0.shift0) (.var rfl)))
  have L9 : LogEq.Plus Δ Γ i
      (Term.sig B (Term.app (Term.var h) (Term.head (Term.var x)))
        (Term.appE (Term.delay (Term.app (Term.map B) (Term.var h))) (Term.appE (Term.delay
            (Term.lam (Term.var (x + 1)))) (Term.tail (Term.var x)))))
      (Term.sig B (Term.app (Term.var h) (Term.head (Term.var x)))
        (Term.appE (Term.delay (Term.lam (Term.app (Term.app (Term.map B) (Term.var (h + 1)))
            (Term.app (Term.lam (Term.var (x + 2))) (Term.var 0)))))
          (Term.tail (Term.var x)))) (.sig B) :=
    (LogEq.Plus.one (LogEq.appE_comp hSA hΓ (.app TM Th) Tg (.tail Tx))).sig_r hΓ TH
      (.appE (.delay (.app TM Th)) (.appE (.delay Tg) (.tail Tx))) (.appE (.delay Tc) (.tail Tx))
  -- β at `_ := y` under the `λ`
  have hΓ' : Ctx.Closed (.sig A :: Γ) := hΓ.cons hSA
  have Tc' : Γ ⊢[Δ] Term.lam (Term.app (Term.app (Term.map B) (Term.var (h + 1)))
      (Term.var (x + 1))) ⦂ .sig A ⟶ .sig B :=
    .lam hSA (.app (.app TM.shift0 Th.shift0) Tx.shift0)
  have L10 : LogEq.Plus Δ Γ i
      (Term.sig B (Term.app (Term.var h) (Term.head (Term.var x)))
        (Term.appE (Term.delay (Term.lam (Term.app (Term.app (Term.map B) (Term.var (h + 1)))
            (Term.app (Term.lam (Term.var (x + 2))) (Term.var 0)))))
          (Term.tail (Term.var x))))
      (Term.sig B (Term.app (Term.var h) (Term.head (Term.var x)))
        (Term.appE (Term.delay (Term.lam (Term.app (Term.app (Term.map B) (Term.var (h + 1)))
            (Term.var (x + 1))))) (Term.tail (Term.var x))))
      (.sig B) :=
    ((LogEq.Plus.delay_all hΓ Tc Tc' (fun _ =>
      ((LogEq.Plus.one (LogEq.beta_affine hSA hΓ' Tx.shift0.shift0 (.var rfl)
        (by simp [Term.Affine, Term.usage]; decide))).app_r hΓ' (.app TM.shift0 Th.shift0)
          (.app (.lam hSA Tx.shift0.shift0) (.var rfl)) Tx.shift0).lam' hSA hΓ
            (.app (.app TM.shift0 Th.shift0) (.app (.lam hSA Tx.shift0.shift0) (.var rfl)))
            (.app (.app TM.shift0 Th.shift0) Tx.shift0)) i).appE_l hΓ (.delay Tc) (.delay Tc')
      (.tail Tx)).sig_r hΓ TH (.appE (.delay Tc) (.tail Tx)) (.appE (.delay Tc') (.tail Tx))
  exact L1.trans (.app (.app (HasType.inst (Γ₁ := []) TMB (.delay TM)) Th) Tx)
    (L2.trans (.app (HasType.inst (Γ₁ := []) TB2 Th) Tx)
    (L3.trans (.app (.lam hA TB4) (.head Tx))
    (L4.trans (.app (.lam (.delayE hSA) TB5) (.tail Tx))
    (L5.trans (.sig TH (.appE (.appA (.delay Tr) (.delay TM)) (.tail Tx)))
    (L6.trans (.sig TH (.appE (.delay (.app Tr TM)) (.tail Tx)))
    (L7.trans (.sig TH (.appE (.delay (.app TM Th)) (.tail Tx)))
    (L8.trans (.sig TH (.appE (.delay (.app TM Th)) (.appE (.delay Tg) (.tail Tx))))
    (L9.trans (.sig TH (.appE (.delay Tc) (.tail Tx))) L10))))))))

/-- `h (head xs) :: mkSig ((λ y . h (head y)) ▹ tail xs)` unfolded to
`h (head xs) :: (delay (λ _ . h (head xs) :: mkSig ((λ y . h (head y)) ▹ tail xs)) ⧁ tail xs)`. -/
private theorem LogEq.Plus.mapRhs_unfold {A B : Typ} {i h x} (hA : A.Closed) (hB : B.Closed)
    (hΓ : Ctx.Closed Γ) (Th : Γ ⊢[Δ] Term.var h ⦂ A ⟶ B) (Tx : Γ ⊢[Δ] Term.var x ⦂ .sig A) :
    LogEq.Plus Δ Γ i (mapRhs B h x)
      (Term.sig B (Term.app (Term.var h) (Term.head (Term.var x))) (Term.appE (Term.delay (Term.lam
          (mapRhs B (h + 1) (x + 1)))) (Term.tail (Term.var x))))
      (.sig B) := by
  have hSA : (Typ.sig A).Closed := .sig hA
  have hSB : (Typ.sig B).Closed := .sig hB
  have hEB : (Ⓔ (.sig B)).Closed := .delayE hSB
  have hMS : (Ⓔ B ⟶ Ⓔ (.sig B)).Closed := .arr (.delayE hB) hEB
  have hΓ' : Ctx.Closed (.sig A :: Γ) := hΓ.cons hSA
  have TH : Γ ⊢[Δ] Term.app (Term.var h) (Term.head (Term.var x)) ⦂ B := .app Th (.head Tx)
  have TMS : Γ ⊢[Δ] Term.mkSig B ⦂ Ⓔ B ⟶ Ⓔ (.sig B) := HasType.mkSig hB
  -- `G = λ y . h (head y)`, and `E = G ▹ tail xs`, shifted
  have TG : ∀ {Γ' : Ctx} {h'}, Γ' ⊢[Δ] Term.var h' ⦂ A ⟶ B →
      Γ' ⊢[Δ] Term.lam (Term.app (Term.var (h' + 1)) (Term.head x₀)) ⦂ .sig A ⟶ B :=
    fun Th' => .lam hSA (.app Th'.shift0 (.head (.var rfl)))
  have TE : ∀ {Γ' : Ctx} {h' x'}, Γ' ⊢[Δ] Term.var h' ⦂ A ⟶ B → Γ' ⊢[Δ] Term.var x' ⦂ .sig A →
      Γ' ⊢[Δ] Term.app (Term.app Term.fmapE (Term.lam (Term.app (Term.var (h' + 1)) (Term.head
          x₀)))) (Term.tail (Term.var x')) ⦂ Ⓔ B :=
    fun Th' Tx' => .app (.app (HasType.fmapE hSA hB) (TG Th')) (.tail Tx')
  have SE : (Term.app (Term.app Term.fmapE (Term.lam (Term.app (Term.var (h + 1)) (Term.head x₀))))
      (Term.tail (Term.var x))).Stable 0 :=
    .app (.app (.lam (.lam (.appE .delay .var))) .lam0) (.tail .var)
  -- the body of `mkSig`'s `fix`
  have TMB : (Ⓐ (Ⓔ B ⟶ Ⓔ (.sig B)) :: Γ) ⊢[Δ]
      Term.lam (Term.appE (Term.appA (Term.delay (Term.lam (Term.lam (Term.sig B (Term.var 0)
          (Term.app (Term.var 1) (Term.var 2)))))) (Term.var 1)) (Term.var 0)) ⦂
      Ⓔ B ⟶ Ⓔ (.sig B) :=
    .lam (.delayE hB) (.appE (.appA (.delay (.lam hMS (.lam hB (.sig (.var rfl)
      (.app (.var rfl) (.var rfl)))))) (.var rfl)) (.var rfl))
  have TMB' : Γ ⊢[Δ] Term.lam (Term.appE (Term.appA (Term.delay (Term.lam (Term.lam (Term.sig B
      (Term.var 0) (Term.app (Term.var 1) (Term.var 2))))))
      (Term.delay (Term.mkSig B))) (Term.var 0)) ⦂ Ⓔ B ⟶ Ⓔ (.sig B) :=
    HasType.inst (Γ₁ := []) TMB (.delay TMS)
  have R1 : LogEq.Plus Δ Γ i (mapRhs B h x)
      (Term.sig B (Term.app (Term.var h) (Term.head (Term.var x))) (Term.app (Term.lam (Term.appE
          (Term.appA (Term.delay (Term.lam (Term.lam (Term.sig B (Term.var 0)
        (Term.app (Term.var 1) (Term.var 2)))))) (Term.delay (Term.mkSig B))) (Term.var 0)))
        (Term.app (Term.app Term.fmapE (Term.lam (Term.app (Term.var (h + 1)) (Term.head x₀))))
            (Term.tail (Term.var x))))) (.sig B) :=
    ((LogEq.Plus.one (LogEq.fix_unfold hMS hΓ TMB)).app_l hΓ TMS TMB' (TE Th Tx)).sig_r hΓ TH
      (.app TMS (TE Th Tx)) (.app TMB' (TE Th Tx))
  -- β at `da := E`
  have TB2 : (Ⓔ B :: Γ) ⊢[Δ] Term.appE (Term.appA (Term.delay (Term.lam (Term.lam (Term.sig B
      (Term.var 0) (Term.app (Term.var 1) (Term.var 2))))))
      (Term.delay (Term.mkSig B))) (Term.var 0) ⦂ Ⓔ (.sig B) :=
    .appE (.appA (.delay (.lam hMS (.lam hB (.sig (.var rfl) (.app (.var rfl) (.var rfl))))))
      (.delay TMS.shift0)) (.var rfl)
  have Tk : Γ ⊢[Δ] Term.lam (Term.lam (Term.sig B (Term.var 0) (Term.app (Term.var 1)
      (Term.app (Term.app Term.fmapE (Term.lam (Term.app (Term.var (h + 3)) (Term.head x₀))))
          (Term.tail (Term.var (x + 2))))))) ⦂
      (Ⓔ B ⟶ Ⓔ (.sig B)) ⟶ B ⟶ .sig B :=
    .lam hMS (.lam hB (.sig (.var rfl) (.app (.var rfl) (TE Th.shift0.shift0 Tx.shift0.shift0))))
  have R2 : LogEq.Plus Δ Γ i
      (Term.sig B (Term.app (Term.var h) (Term.head (Term.var x))) (Term.app (Term.lam (Term.appE
          (Term.appA (Term.delay (Term.lam (Term.lam (Term.sig B (Term.var 0)
        (Term.app (Term.var 1) (Term.var 2)))))) (Term.delay (Term.mkSig B))) (Term.var 0)))
        (Term.app (Term.app Term.fmapE (Term.lam (Term.app (Term.var (h + 1)) (Term.head x₀))))
            (Term.tail (Term.var x)))))
      (Term.sig B (Term.app (Term.var h) (Term.head (Term.var x))) (Term.appE (Term.appA
          (Term.delay (Term.lam (Term.lam (Term.sig B (Term.var 0) (Term.app (Term.var 1)
        (Term.app (Term.app Term.fmapE (Term.lam (Term.app (Term.var (h + 3)) (Term.head x₀))))
            (Term.tail (Term.var (x + 2)))))))))
        (Term.delay (Term.mkSig B))) (Term.app (Term.app Term.fmapE (Term.lam (Term.app
            (Term.var (h + 1)) (Term.head x₀)))) (Term.tail (Term.var x)))))
      (.sig B) :=
    (LogEq.Plus.beta_stable (.delayE hB) hΓ TB2 (TE Th Tx) SE).sig_r hΓ TH (.app TMB' (TE Th Tx))
      (.appE (.appA (.delay Tk) (.delay TMS)) (TE Th Tx))
  -- `delay (λ r' a . a :: r' E) ⊛ delay mkSig = delay ((λ r' a . …) mkSig)`, then β
  have R3 : LogEq.Plus Δ Γ i
      (Term.sig B (Term.app (Term.var h) (Term.head (Term.var x))) (Term.appE (Term.appA
          (Term.delay (Term.lam (Term.lam (Term.sig B (Term.var 0) (Term.app (Term.var 1)
        (Term.app (Term.app Term.fmapE (Term.lam (Term.app (Term.var (h + 3)) (Term.head x₀))))
            (Term.tail (Term.var (x + 2)))))))))
        (Term.delay (Term.mkSig B))) (Term.app (Term.app Term.fmapE (Term.lam (Term.app
            (Term.var (h + 1)) (Term.head x₀)))) (Term.tail (Term.var x)))))
      (Term.sig B (Term.app (Term.var h) (Term.head (Term.var x))) (Term.appE (Term.delay (Term.app
          (Term.lam (Term.lam (Term.sig B (Term.var 0) (Term.app (Term.var 1)
        (Term.app (Term.app Term.fmapE (Term.lam (Term.app (Term.var (h + 3)) (Term.head x₀))))
            (Term.tail (Term.var (x + 2))))))))
        (Term.mkSig B))) (Term.app (Term.app Term.fmapE (Term.lam (Term.app (Term.var (h + 1))
            (Term.head x₀)))) (Term.tail (Term.var x)))))
      (.sig B) :=
    ((LogEq.Plus.one (LogEq.appA_delay hΓ Tk TMS)).appE_l hΓ (.appA (.delay Tk) (.delay TMS))
      (.delay (.app Tk TMS)) (TE Th Tx)).sig_r hΓ TH
      (.appE (.appA (.delay Tk) (.delay TMS)) (TE Th Tx)) (.appE (.delay (.app Tk TMS)) (TE Th Tx))
  have Tw0 : Γ ⊢[Δ] Term.lam (Term.sig B (Term.var 0) (Term.app (Term.mkSig B)
      (Term.app (Term.app Term.fmapE (Term.lam (Term.app (Term.var (h + 2)) (Term.head x₀))))
          (Term.tail (Term.var (x + 1)))))) ⦂ B ⟶ .sig B :=
    .lam hB (.sig (.var rfl) (.app TMS.shift0 (TE Th.shift0 Tx.shift0)))
  have R4 : LogEq.Plus Δ Γ i
      (Term.sig B (Term.app (Term.var h) (Term.head (Term.var x))) (Term.appE (Term.delay (Term.app
          (Term.lam (Term.lam (Term.sig B (Term.var 0) (Term.app (Term.var 1)
        (Term.app (Term.app Term.fmapE (Term.lam (Term.app (Term.var (h + 3)) (Term.head x₀))))
            (Term.tail (Term.var (x + 2))))))))
        (Term.mkSig B))) (Term.app (Term.app Term.fmapE (Term.lam (Term.app (Term.var (h + 1))
            (Term.head x₀)))) (Term.tail (Term.var x)))))
      (Term.sig B (Term.app (Term.var h) (Term.head (Term.var x))) (Term.appE (Term.delay (Term.lam
          (Term.sig B (Term.var 0) (Term.app (Term.mkSig B)
        (Term.app (Term.app Term.fmapE (Term.lam (Term.app (Term.var (h + 2)) (Term.head x₀))))
            (Term.tail (Term.var (x + 1))))))))
        (Term.app (Term.app Term.fmapE (Term.lam (Term.app (Term.var (h + 1)) (Term.head x₀))))
            (Term.tail (Term.var x))))) (.sig B) :=
    ((LogEq.Plus.delay_all hΓ (.app Tk TMS) Tw0 (fun _ => LogEq.Plus.beta_stable hMS hΓ
      (.lam hB (.sig (.var rfl) (.app (.var rfl) (TE Th.shift0.shift0 Tx.shift0.shift0)))) TMS
      (.fix .lam0)) i).appE_l hΓ (.delay (.app Tk TMS)) (.delay Tw0) (TE Th Tx)).sig_r hΓ TH
      (.appE (.delay (.app Tk TMS)) (TE Th Tx)) (.appE (.delay Tw0) (TE Th Tx))
  -- `E = delay G ⧁ tail xs`
  have TF1 : ((.sig A ⟶ B) :: Γ) ⊢[Δ] Term.lam (Term.appE (Term.delay (Term.var 1)) (Term.var 0)) ⦂
      Ⓔ (.sig A) ⟶ Ⓔ B :=
    .lam (.delayE hSA) (.appE (.delay (.var rfl)) (.var rfl))
  have TF2 : (Ⓔ (.sig A) :: Γ) ⊢[Δ] Term.appE (Term.delay (Term.lam (Term.app (Term.var (h + 2))
      (Term.head x₀)))) (Term.var 0) ⦂ Ⓔ B :=
    .appE (.delay (TG Th.shift0)) (.var rfl)
  have R5 : LogEq.Plus Δ Γ i
      (Term.sig B (Term.app (Term.var h) (Term.head (Term.var x))) (Term.appE (Term.delay (Term.lam
          (Term.sig B (Term.var 0) (Term.app (Term.mkSig B)
        (Term.app (Term.app Term.fmapE (Term.lam (Term.app (Term.var (h + 2)) (Term.head x₀))))
            (Term.tail (Term.var (x + 1))))))))
        (Term.app (Term.app Term.fmapE (Term.lam (Term.app (Term.var (h + 1)) (Term.head x₀))))
            (Term.tail (Term.var x)))))
      (Term.sig B (Term.app (Term.var h) (Term.head (Term.var x))) (Term.appE (Term.delay (Term.lam
          (Term.sig B (Term.var 0) (Term.app (Term.mkSig B)
        (Term.app (Term.app Term.fmapE (Term.lam (Term.app (Term.var (h + 2)) (Term.head x₀))))
            (Term.tail (Term.var (x + 1))))))))
        (Term.appE (Term.delay (Term.lam (Term.app (Term.var (h + 1)) (Term.head x₀)))) (Term.tail
            (Term.var x))))) (.sig B) :=
    (LogEq.Plus.appE_r hΓ (.delay Tw0) (TE Th Tx) (.appE (.delay (TG Th)) (.tail Tx))
      (((LogEq.Plus.beta_stable (.arr hSA hB) hΓ TF1 (TG Th) .lam0).app_l hΓ
        (.app (HasType.fmapE hSA hB) (TG Th)) (HasType.inst (Γ₁ := []) TF1 (TG Th)) (.tail
            Tx)).trans
        (.app (HasType.inst (Γ₁ := []) TF1 (TG Th)) (.tail Tx))
        (LogEq.Plus.beta_stable (.delayE hSA) hΓ TF2 (.tail Tx) (.tail .var)))).sig_r hΓ TH
      (.appE (.delay Tw0) (TE Th Tx)) (.appE (.delay Tw0) (.appE (.delay (TG Th)) (.tail Tx)))
  -- composition, then β twice under the `λ`
  have Tw1 : (.sig A :: Γ) ⊢[Δ] Term.lam (Term.sig B (Term.var 0) (Term.app (Term.mkSig B)
      (Term.app (Term.app Term.fmapE (Term.lam (Term.app (Term.var (h + 3)) (Term.head x₀))))
          (Term.tail (Term.var (x + 2)))))) ⦂ B ⟶ .sig B :=
    .lam hB (.sig (.var rfl) (.app TMS.shift0.shift0 (TE Th.shift0.shift0 Tx.shift0.shift0)))
  have Tc : Γ ⊢[Δ] Term.lam (Term.app (Term.lam (Term.sig B (Term.var 0) (Term.app (Term.mkSig B)
      (Term.app (Term.app Term.fmapE (Term.lam (Term.app (Term.var (h + 3)) (Term.head x₀))))
          (Term.tail (Term.var (x + 2)))))))
      (Term.app (Term.lam (Term.app (Term.var (h + 2)) (Term.head x₀))) (Term.var 0))) ⦂ .sig A ⟶
          .sig B :=
    .lam hSA (.app Tw1 (.app (TG Th.shift0) (.var rfl)))
  have R6 : LogEq.Plus Δ Γ i
      (Term.sig B (Term.app (Term.var h) (Term.head (Term.var x))) (Term.appE (Term.delay (Term.lam
          (Term.sig B (Term.var 0) (Term.app (Term.mkSig B)
        (Term.app (Term.app Term.fmapE (Term.lam (Term.app (Term.var (h + 2)) (Term.head x₀))))
            (Term.tail (Term.var (x + 1))))))))
        (Term.appE (Term.delay (Term.lam (Term.app (Term.var (h + 1)) (Term.head x₀)))) (Term.tail
            (Term.var x)))))
      (Term.sig B (Term.app (Term.var h) (Term.head (Term.var x))) (Term.appE (Term.delay (Term.lam
          (Term.app (Term.lam (Term.sig B (Term.var 0) (Term.app (Term.mkSig B)
        (Term.app (Term.app Term.fmapE (Term.lam (Term.app (Term.var (h + 3)) (Term.head x₀))))
            (Term.tail (Term.var (x + 2)))))))
        (Term.app (Term.lam (Term.app (Term.var (h + 2)) (Term.head x₀))) (Term.var 0)))))
            (Term.tail (Term.var x)))) (.sig B) :=
    (LogEq.Plus.one (LogEq.appE_comp hSA hΓ Tw0 (TG Th) (.tail Tx))).sig_r hΓ TH
      (.appE (.delay Tw0) (.appE (.delay (TG Th)) (.tail Tx))) (.appE (.delay Tc) (.tail Tx))
  have Tw : Γ ⊢[Δ] Term.lam (lwBody B h x) ⦂ .sig A ⟶ .sig B :=
    .lam hSA (HasType.lwBody hA hB Th Tx)
  have Tm : (.sig A :: Γ) ⊢[Δ] Term.sig B (Term.app (Term.lam (Term.app (Term.var (h + 2))
      (Term.head x₀))) (Term.var 0)) (Term.app (Term.mkSig B)
      (Term.app (Term.app Term.fmapE (Term.lam (Term.app (Term.var (h + 2)) (Term.head x₀))))
          (Term.tail (Term.var (x + 1))))) ⦂ .sig B :=
    .sig (.app (TG Th.shift0) (.var rfl)) (.app TMS.shift0 (TE Th.shift0 Tx.shift0))
  have R7 : ∀ j, LogEq.Plus Δ (.sig A :: Γ) j
      (Term.app (Term.lam (Term.sig B (Term.var 0) (Term.app (Term.mkSig B)
        (Term.app (Term.app Term.fmapE (Term.lam (Term.app (Term.var (h + 3)) (Term.head x₀))))
            (Term.tail (Term.var (x + 2)))))))
        (Term.app (Term.lam (Term.app (Term.var (h + 2)) (Term.head x₀))) (Term.var 0)))
      (Term.sig B (Term.app (Term.lam (Term.app (Term.var (h + 2)) (Term.head x₀))) (Term.var 0))
          (Term.app (Term.mkSig B)
        (Term.app (Term.app Term.fmapE (Term.lam (Term.app (Term.var (h + 2)) (Term.head x₀))))
            (Term.tail (Term.var (x + 1)))))) (.sig B) :=
    fun j =>
    .single (LogEq.beta_affine hB hΓ' (.sig (.var rfl) (.app TMS.shift0.shift0
      (TE Th.shift0.shift0 Tx.shift0.shift0))) (.app (TG Th.shift0) (.var rfl))
      (by simp [Term.Affine, Term.usage, Term.mkSig, Term.fmapE, show h + 3 ≠ 1 by omega]; decide))
  have R8 : ∀ j, LogEq.Plus Δ (.sig A :: Γ) j
      (Term.sig B (Term.app (Term.lam (Term.app (Term.var (h + 2)) (Term.head x₀))) (Term.var 0))
          (Term.app (Term.mkSig B)
        (Term.app (Term.app Term.fmapE (Term.lam (Term.app (Term.var (h + 2)) (Term.head x₀))))
            (Term.tail (Term.var (x + 1))))))
      (lwBody B h x) (.sig B) :=
    fun j =>
    (LogEq.Plus.one (LogEq.beta_affine hSA hΓ' (.app Th.shift0.shift0 (.head (.var rfl))) (.var rfl)
      (by simp [Term.Affine, Term.usage]; decide))).sig_l hΓ'
      (.app (TG Th.shift0) (.var rfl)) (.app Th.shift0 (.head (.var rfl)))
      (.app TMS.shift0 (TE Th.shift0 Tx.shift0))
  have R78 : LogEq.Plus Δ Γ i
      (Term.sig B (Term.app (Term.var h) (Term.head (Term.var x))) (Term.appE (Term.delay (Term.lam
          (Term.app (Term.lam (Term.sig B (Term.var 0) (Term.app (Term.mkSig B)
        (Term.app (Term.app Term.fmapE (Term.lam (Term.app (Term.var (h + 3)) (Term.head x₀))))
            (Term.tail (Term.var (x + 2)))))))
        (Term.app (Term.lam (Term.app (Term.var (h + 2)) (Term.head x₀))) (Term.var 0)))))
            (Term.tail (Term.var x))))
      (Term.sig B (Term.app (Term.var h) (Term.head (Term.var x))) (Term.appE (Term.delay (Term.lam
          (lwBody B h x))) (Term.tail (Term.var x))))
      (.sig B) :=
    ((LogEq.Plus.delay_all hΓ Tc Tw (fun j => LogEq.Plus.lam' hSA hΓ
      (.app Tw1 (.app (TG Th.shift0) (.var rfl))) (HasType.lwBody hA hB Th Tx)
      ((R7 j).trans Tm (R8 j))) i).appE_l
      hΓ (.delay Tc) (.delay Tw) (.tail Tx)).sig_r hΓ TH (.appE (.delay Tc) (.tail Tx))
      (.appE (.delay Tw) (.tail Tx))
  -- `tail xs` fires with `xs`: `λ y . … y …` may be `λ _ . … xs …`
  have Tg : Γ ⊢[Δ] Term.lam (Term.var (x + 1)) ⦂ .sig A ⟶ .sig A := .lam hSA Tx.shift0
  have B1 : LogEq.Plus Δ Γ i
      (Term.sig B (Term.app (Term.var h) (Term.head (Term.var x))) (Term.appE (Term.delay (Term.lam
          (lwBody B h x))) (Term.tail (Term.var x))))
      (Term.sig B (Term.app (Term.var h) (Term.head (Term.var x))) (Term.appE (Term.delay (Term.lam
          (lwBody B h x)))
        (Term.appE (Term.delay (Term.lam (Term.var (x + 1)))) (Term.tail (Term.var x))))) (.sig B)
            :=
    ((LogEq.Plus.one (LogEq.tail_self hA hΓ Tx)).appE_r hΓ (.delay Tw) (.tail Tx)
      (.appE (.delay Tg) (.tail Tx))).sig_r hΓ TH (.appE (.delay Tw) (.tail Tx))
      (.appE (.delay Tw) (.appE (.delay Tg) (.tail Tx)))
  have Tw2 : (.sig A :: Γ) ⊢[Δ] Term.lam (lwBody B (h + 1) (x + 1)) ⦂ .sig A ⟶ .sig B :=
    .lam hSA (HasType.lwBody hA hB Th.shift0 Tx.shift0)
  have Tc2 : Γ ⊢[Δ] Term.lam (Term.app (Term.lam (lwBody B (h + 1) (x + 1))) (Term.app (Term.lam
      (Term.var (x + 2))) (Term.var 0))) ⦂
      .sig A ⟶ .sig B :=
    .lam hSA (.app Tw2 (.app (.lam hSA Tx.shift0.shift0) (.var rfl)))
  have B2 : LogEq.Plus Δ Γ i
      (Term.sig B (Term.app (Term.var h) (Term.head (Term.var x))) (Term.appE (Term.delay (Term.lam
          (lwBody B h x)))
        (Term.appE (Term.delay (Term.lam (Term.var (x + 1)))) (Term.tail (Term.var x)))))
      (Term.sig B (Term.app (Term.var h) (Term.head (Term.var x)))
        (Term.appE (Term.delay (Term.lam (Term.app (Term.lam (lwBody B (h + 1) (x + 1))) (Term.app
            (Term.lam (Term.var (x + 2))) (Term.var 0)))))
          (Term.tail (Term.var x)))) (.sig B) :=
    (LogEq.Plus.one (LogEq.appE_comp hSA hΓ Tw Tg (.tail Tx))).sig_r hΓ TH
      (.appE (.delay Tw) (.appE (.delay Tg) (.tail Tx))) (.appE (.delay Tc2) (.tail Tx))
  have Tc3 : Γ ⊢[Δ] Term.lam (Term.app (Term.lam (lwBody B (h + 1) (x + 1))) (Term.var (x + 1))) ⦂
      .sig A ⟶ .sig B :=
    .lam hSA (.app Tw2 Tx.shift0)
  have Tw' : Γ ⊢[Δ] Term.lam (mapRhs B (h + 1) (x + 1)) ⦂ .sig A ⟶ .sig B :=
    .lam hSA (HasType.mapRhs hA hB Th.shift0 Tx.shift0)
  have B3 : ∀ j, LogEq.Plus Δ (.sig A :: Γ) j
      (Term.app (Term.lam (lwBody B (h + 1) (x + 1))) (Term.app (Term.lam (Term.var (x + 2)))
          (Term.var 0)))
      (Term.app (Term.lam (lwBody B (h + 1) (x + 1))) (Term.var (x + 1))) (.sig B) :=
    fun j =>
    (LogEq.Plus.one (LogEq.beta_affine hSA hΓ' Tx.shift0.shift0 (.var rfl)
      (by simp [Term.Affine, Term.usage]; decide))).app_r hΓ' Tw2 (.app (.lam hSA Tx.shift0.shift0)
          (.var rfl))
      Tx.shift0
  have B4 : ∀ j, LogEq.Plus Δ (.sig A :: Γ) j (Term.app (Term.lam (lwBody B (h + 1) (x + 1)))
      (Term.var (x + 1)))
      (mapRhs B (h + 1) (x + 1)) (.sig B) :=
    fun j =>
    LogEq.Plus.beta_stable hSA hΓ' (HasType.lwBody hA hB Th.shift0 Tx.shift0) Tx.shift0 .var
  have B34 : LogEq.Plus Δ Γ i
      (Term.sig B (Term.app (Term.var h) (Term.head (Term.var x)))
        (Term.appE (Term.delay (Term.lam (Term.app (Term.lam (lwBody B (h + 1) (x + 1))) (Term.app
            (Term.lam (Term.var (x + 2))) (Term.var 0)))))
          (Term.tail (Term.var x))))
      (Term.sig B (Term.app (Term.var h) (Term.head (Term.var x))) (Term.appE (Term.delay (Term.lam
          (mapRhs B (h + 1) (x + 1)))) (Term.tail (Term.var x))))
      (.sig B) :=
    ((LogEq.Plus.delay_all hΓ Tc2 Tw' (fun j => LogEq.Plus.lam' hSA hΓ
      (.app Tw2 (.app (.lam hSA Tx.shift0.shift0) (.var rfl)))
      (HasType.mapRhs hA hB Th.shift0 Tx.shift0) ((B3 j).trans (.app Tw2 Tx.shift0) (B4 j)))
          i).appE_l hΓ (.delay Tc2) (.delay Tw')
      (.tail Tx)).sig_r hΓ TH (.appE (.delay Tc2) (.tail Tx)) (.appE (.delay Tw') (.tail Tx))
  exact R1.trans (.sig TH (.app TMB' (TE Th Tx)))
    (R2.trans (.sig TH (.appE (.appA (.delay Tk) (.delay TMS)) (TE Th Tx)))
    (R3.trans (.sig TH (.appE (.delay (.app Tk TMS)) (TE Th Tx)))
    (R4.trans (.sig TH (.appE (.delay Tw0) (TE Th Tx)))
    (R5.trans (.sig TH (.appE (.delay Tw0) (.appE (.delay (TG Th)) (.tail Tx))))
    (R6.trans (.sig TH (.appE (.delay Tc) (.tail Tx)))
    (R78.trans (.sig TH (.appE (.delay Tw) (.tail Tx)))
    (B1.trans (.sig TH (.appE (.delay Tw) (.appE (.delay Tg) (.tail Tx))))
    (B2.trans (.sig TH (.appE (.delay Tc2) (.tail Tx))) B34))))))))

/-- **`map h xs = h (head xs) :: mkSig ((λ y . h (head y)) ▹ tail xs)`**, for variables
`h`, `xs`, by induction on the index: both sides unfold to `h (head xs) :: (delay (λ _ . …)
⧁ tail xs)` with the two sides under the `delay`. -/
theorem LogEq.Plus.map_as_mkSig {A B : Typ} (hA : A.Closed) (hB : B.Closed) :
    ∀ (i : Nat) {Γ : Ctx} {h x : Nat}, Ctx.Closed Γ → (Γ ⊢[Δ] Term.var h ⦂ A ⟶ B) →
      (Γ ⊢[Δ] Term.var x ⦂ .sig A) →
      LogEq.Plus Δ Γ i (Term.app (Term.app (Term.map B) (Term.var h)) (Term.var x)) (mapRhs B h x)
          (.sig B) := by
  intro i
  induction i with
  | zero =>
      intro Γ h x hΓ Th Tx
      have hSA : (Typ.sig A).Closed := .sig hA
      have TM : Γ ⊢[Δ] Term.map B ⦂ (A ⟶ B) ⟶ .sig A ⟶ .sig B := HasType.map hA hB
      have Tl : Γ ⊢[Δ] Term.lam (Term.app (Term.app (Term.map B) (Term.var (h + 1)))
          (Term.var (x + 1))) ⦂ .sig A ⟶ .sig B :=
        .lam hSA (.app (.app TM.shift0 Th.shift0) Tx.shift0)
      have Tr : Γ ⊢[Δ] Term.lam (mapRhs B (h + 1) (x + 1)) ⦂ .sig A ⟶ .sig B :=
        .lam hSA (HasType.mapRhs hA hB Th.shift0 Tx.shift0)
      have mid : LogEq.Plus Δ Γ 0
          (Term.sig B (Term.app (Term.var h) (Term.head (Term.var x))) (Term.appE (Term.delay
              (Term.lam (Term.app (Term.app (Term.map B) (Term.var (h + 1)))
            (Term.var (x + 1))))) (Term.tail (Term.var x))))
          (Term.sig B (Term.app (Term.var h) (Term.head (Term.var x))) (Term.appE (Term.delay
              (Term.lam (mapRhs B (h + 1) (x + 1))))
            (Term.tail (Term.var x)))) (.sig B) :=
        ((LogEq.Plus.one (LogEq.zeroA hΓ (.delay Tl) (.delay Tr))).appE_l hΓ (.delay Tl) (.delay Tr)
          (.tail Tx)).sig_r hΓ (.app Th (.head Tx)) (.appE (.delay Tl) (.tail Tx))
          (.appE (.delay Tr) (.tail Tx))
      exact (LogEq.Plus.map_unfold hA hB hΓ Th Tx).trans
        (.sig (.app Th (.head Tx)) (.appE (.delay Tl) (.tail Tx)))
        (mid.trans (.sig (.app Th (.head Tx)) (.appE (.delay Tr) (.tail Tx)))
          ((LogEq.Plus.mapRhs_unfold hA hB hΓ Th Tx).symm' (HasType.mapRhs hA hB Th Tx)))
  | succ i ih =>
      intro Γ h x hΓ Th Tx
      have hSA : (Typ.sig A).Closed := .sig hA
      have TM : Γ ⊢[Δ] Term.map B ⦂ (A ⟶ B) ⟶ .sig A ⟶ .sig B := HasType.map hA hB
      have Tl : Γ ⊢[Δ] Term.lam (Term.app (Term.app (Term.map B) (Term.var (h + 1)))
          (Term.var (x + 1))) ⦂ .sig A ⟶ .sig B :=
        .lam hSA (.app (.app TM.shift0 Th.shift0) Tx.shift0)
      have Tr : Γ ⊢[Δ] Term.lam (mapRhs B (h + 1) (x + 1)) ⦂ .sig A ⟶ .sig B :=
        .lam hSA (HasType.mapRhs hA hB Th.shift0 Tx.shift0)
      have mid : LogEq.Plus Δ Γ (i + 1)
          (Term.sig B (Term.app (Term.var h) (Term.head (Term.var x))) (Term.appE (Term.delay
              (Term.lam (Term.app (Term.app (Term.map B) (Term.var (h + 1)))
            (Term.var (x + 1))))) (Term.tail (Term.var x))))
          (Term.sig B (Term.app (Term.var h) (Term.head (Term.var x))) (Term.appE (Term.delay
              (Term.lam (mapRhs B (h + 1) (x + 1))))
            (Term.tail (Term.var x)))) (.sig B) :=
        (((ih (hΓ.cons hSA) Th.shift0 Tx.shift0).lam' hSA hΓ (.app (.app TM.shift0 Th.shift0)
            Tx.shift0)
          (HasType.mapRhs hA hB Th.shift0 Tx.shift0)).delay_succ hΓ Tl Tr).appE_l hΓ (.delay Tl)
          (.delay Tr) (.tail Tx) |>.sig_r hΓ (.app Th (.head Tx)) (.appE (.delay Tl) (.tail Tx))
          (.appE (.delay Tr) (.tail Tx))
      exact (LogEq.Plus.map_unfold hA hB hΓ Th Tx).trans
        (.sig (.app Th (.head Tx)) (.appE (.delay Tl) (.tail Tx)))
        (mid.trans (.sig (.app Th (.head Tx)) (.appE (.delay Tr) (.tail Tx)))
          ((LogEq.Plus.mapRhs_unfold hA hB hΓ Th Tx).symm' (HasType.mapRhs hA hB Th Tx)))


--------------------------------------
-- The rules                        --
--------------------------------------

/-- `fmap f` on `Maybe`. -/
private abbrev fmapMb (f : Term) : Term := Term.app Term.fmapMaybe f

private lemma fmapMb_stable {f} : (fmapMb (Term.var f)).Stable 0 := .app (.lam .lam0) .var


/-- `f ▹ d = delay f ⧁ d` for a variable `f` and a stable `d`. -/
private theorem LogEq.Plus.fmapE_var {i A B f d} (hA : A.Closed) (hB : B.Closed) (hΓ : Ctx.Closed Γ)
    (Tf : Γ ⊢[Δ] Term.var f ⦂ A ⟶ B) (Td : Γ ⊢[Δ] d ⦂ Ⓔ A) (S : d.Stable 0) :
    LogEq.Plus Δ Γ i (Term.app (Term.app Term.fmapE (Term.var f)) d)
      (Term.appE (Term.delay (Term.var f)) d) (Ⓔ B) :=
  have T1 : ((A ⟶ B) :: Γ) ⊢[Δ] Term.lam (Term.appE (Term.delay (Term.var 1)) (Term.var 0)) ⦂
      Ⓔ A ⟶ Ⓔ B :=
    .lam (.delayE hA) (.appE (.delay (.var rfl)) (.var rfl))
  have T2 : (Ⓔ A :: Γ) ⊢[Δ] Term.appE (Term.delay (Term.var (f + 1))) (Term.var 0) ⦂ Ⓔ B :=
    .appE (.delay Tf.shift0) (.var rfl)
  ((LogEq.Plus.beta_stable (.arr hA hB) hΓ T1 Tf .var).app_l hΓ (.app (HasType.fmapE hA hB) Tf)
    (HasType.inst (Γ₁ := []) T1 Tf) Td).trans (.app (HasType.inst (Γ₁ := []) T1 Tf) Td)
    (LogEq.Plus.beta_stable (.delayE hA) hΓ T2 Td S)

/-- `map_as_mkSig` at a stable function `F` in place of the variable. -/
private theorem LogEq.Plus.map_as_mkSig_at {i A B x F} (hA : A.Closed) (hB : B.Closed)
    (hΓ : Ctx.Closed Γ) (TF : Γ ⊢[Δ] F ⦂ A ⟶ B) (S : F.Stable 0) (Tx : Γ ⊢[Δ] Term.var x ⦂ .sig A) :
    LogEq.Plus Δ Γ i (Term.app (Term.app (Term.map B) F) (Term.var x))
      (Term.sig B (Term.app F (Term.head (Term.var x))) (Term.app (Term.mkSig B)
        (Term.app (Term.app Term.fmapE (Term.lam (Term.app (F.shift 0) (Term.head x₀))))
          (Term.tail (Term.var x))))) (.sig B) :=
  have hAB : (A ⟶ B).Closed := .arr hA hB
  have T0 : ((A ⟶ B) :: Γ) ⊢[Δ] Term.var 0 ⦂ A ⟶ B := .var rfl
  LogEq.Plus.inst_stable hAB hΓ (.app (.app (HasType.map hA hB) T0) Tx.shift0)
    (HasType.mapRhs hA hB T0 Tx.shift0) TF S
    (LogEq.Plus.map_as_mkSig hA hB i (hΓ.cons hAB) T0 Tx.shift0)

/-- `fmap f u = case u of just a . just (f a) | nothing . nothing`, for a variable `f` and
`fmap` at `α ⨁ 𝟭`: β three times, and η for `𝟭` (`LogEq.unit_eta`) for `nothing`. -/
private theorem LogEq.Plus.fmapMaybe_app {i A B f u} (hA : A.Closed) (hB : B.Closed)
    (hΓ : Ctx.Closed Γ) (Tf : Γ ⊢[Δ] Term.var f ⦂ A ⟶ B) (Tu : Γ ⊢[Δ] u ⦂ A ⨁ 𝟭) :
    LogEq.Plus Δ Γ i (Term.app (Term.app Term.fmapMaybe (Term.var f)) u)
      (Term.case u (Term.in1 (Term.app (Term.var (f + 1)) x₀)) (Term.in2 Term.unit)) (B ⨁ 𝟭) := by
  unfold Term.fmapMaybe
  have hAB : (A ⟶ B).Closed := .arr hA hB
  have hA' : (A ⨁ 𝟭).Closed := .sum hA .unit
  -- `λ g y . g y` and `λ g y . y`, in any context
  have TG : ∀ {Γ'}, Γ' ⊢[Δ] Term.lam (Term.lam (Term.app (Term.var 1) x₀)) ⦂ (A ⟶ B) ⟶ A ⟶ B :=
    .lam hAB (.lam hA (.app (.var rfl) (.var rfl)))
  have TK : ∀ {Γ'}, Γ' ⊢[Δ] Term.lam (Term.lam x₀) ⦂ (A ⟶ B) ⟶ 𝟭 ⟶ 𝟭 :=
    .lam hAB (.lam .unit (.var rfl))
  have TC : ((A ⨁ 𝟭) :: (A ⟶ B) :: Γ) ⊢[Δ]
      Term.case x₀ (Term.in1 (Term.app (Term.app (Term.lam (Term.lam (Term.app (Term.var 1) x₀)))
        (Term.var 2)) x₀)) (Term.in2 (Term.app (Term.app (Term.lam (Term.lam x₀)) (Term.var 2)) x₀))
        ⦂ B ⨁ 𝟭 :=
    .case hA .unit (.var rfl) (.in1 .unit (.app (.app TG (.var rfl)) (.var rfl)))
      (.in2 hB (.app (.app TK (.var rfl)) (.var rfl)))
  have TC₁ := HasType.inst (Γ₁ := []) (.lam hA' TC) Tf
  have TCb := HasType.inst (Γ₁ := [A ⨁ 𝟭]) TC Tf.shift0
  have TC₂ := HasType.inst (Γ₁ := []) TCb Tu
  -- `fmap f` by β at the variable `f`, then the argument by β at its one use
  have h₁ := ((LogEq.Plus.beta_stable (i := i) hAB hΓ (.lam hA' TC) Tf .var).app_l hΓ
    (.app (.lam hAB (.lam hA' TC)) Tf) TC₁ Tu).trans (.app TC₁ Tu)
    (LogEq.Plus.one (LogEq.beta_affine (i := i) hA' hΓ TCb Tu (by usage_tac)))
  -- the branches: β twice each, and `z = unit` at `𝟭`
  have Tf₁ : (A :: Γ) ⊢[Δ] Term.var (f + 1) ⦂ A ⟶ B := Tf.shift0
  have Tf₂ : (𝟭 :: Γ) ⊢[Δ] Term.var (f + 1) ⦂ A ⟶ B := Tf.shift0
  have TG₁ : (A :: Γ) ⊢[Δ] (Term.lam (Term.app (Term.var 1) x₀)).inst 0 (Term.var (f + 1)) ⦂
      A ⟶ B :=
    HasType.inst (Γ₁ := []) (Γ₂ := A :: Γ) (A := A ⟶ B) (.lam hA (.app (.var rfl) (.var rfl))) Tf₁
  have TK₁ : (𝟭 :: Γ) ⊢[Δ] (Term.lam x₀).inst 0 (Term.var (f + 1)) ⦂ 𝟭 ⟶ 𝟭 :=
    HasType.inst (Γ₁ := []) (Γ₂ := 𝟭 :: Γ) (A := A ⟶ B) (.lam .unit (.var rfl)) Tf₂
  have Tx : (A :: Γ) ⊢[Δ] x₀ ⦂ A := .var rfl
  have Tz : (𝟭 :: Γ) ⊢[Δ] x₀ ⦂ 𝟭 := .var rfl
  have b₁ : LogEq.Plus Δ (A :: Γ) i
      (Term.app (Term.app (Term.lam (Term.lam (Term.app (Term.var 1) x₀))) (Term.var (f + 1))) x₀)
      (Term.app (Term.var (f + 1)) x₀) B :=
    ((LogEq.Plus.beta_stable (i := i) hAB (hΓ.cons hA) (.lam hA (.app (.var rfl) (.var rfl))) Tf₁
      .var).app_l (hΓ.cons hA) (.app TG Tf₁) TG₁ Tx).trans (.app TG₁ Tx)
      (LogEq.Plus.beta_stable (u := x₀) hA (hΓ.cons hA) (.app Tf₁.shift0 (.var rfl)) Tx .var)
  have b₂ : LogEq.Plus Δ (𝟭 :: Γ) i
      (Term.app (Term.app (Term.lam (Term.lam x₀)) (Term.var (f + 1))) x₀) Term.unit 𝟭 :=
    ((LogEq.Plus.beta_stable (i := i) hAB (hΓ.cons .unit) (.lam .unit (.var rfl)) Tf₂ .var).app_l
      (hΓ.cons .unit) (.app TK Tf₂) TK₁ Tz).trans (.app TK₁ Tz)
      ((LogEq.Plus.beta_stable (u := x₀) .unit (hΓ.cons .unit) (.var rfl) Tz .var).trans Tz
        (LogEq.Plus.one (LogEq.unit_eta rfl)))
  have Tb₁ : (A :: Γ) ⊢[Δ] Term.in1 (Term.app (Term.var (f + 1)) x₀) ⦂ B ⨁ 𝟭 :=
    .in1 .unit (.app Tf₁ Tx)
  have Tb₂ : (𝟭 :: Γ) ⊢[Δ] Term.in2 (Term.app (Term.app (Term.lam (Term.lam x₀))
      (Term.var (f + 1))) x₀) ⦂ B ⨁ 𝟭 := .in2 hB (.app (.app TK Tf₂) Tz)
  exact h₁.trans TC₂ (((b₁.in1' .unit (.app (.app TG Tf₁) Tx) (.app Tf₁ Tx)).case₁
    hA .unit hΓ Tu (.in1 .unit (.app (.app TG Tf₁) Tx)) Tb₁ Tb₂).trans
    (.case hA .unit Tu Tb₁ Tb₂)
    ((b₂.in2' hB (.app (.app TK Tf₂) Tz) .unit).case₂ hA .unit hΓ Tu Tb₁ Tb₂
      (.in2 hB .unit)))

/-- `(λ y . fmap f (head y)) ▹ tail xs = delay (fmapHead f) ⧁ tail xs`, for a variable `f`. -/
private theorem LogEq.Plus.fmapHead_fmap {i A B f x} (hA : A.Closed) (hB : B.Closed)
    (hΓ : Ctx.Closed Γ) (Tf : Γ ⊢[Δ] Term.var f ⦂ A ⟶ B) (Tx : Γ ⊢[Δ] Term.var x ⦂ .sig (A ⨁ 𝟭)) :
    LogEq.Plus Δ Γ i
      (Term.app (Term.app Term.fmapE (Term.lam (Term.app (fmapMb (Term.var (f + 1)))
        (Term.head x₀)))) (Term.tail (Term.var x)))
      (Term.appE (Term.delay (Term.fmapHead (Term.var f))) (Term.tail (Term.var x))) (Ⓔ (B ⨁ 𝟭)) :=
    by
  have hB' : (B ⨁ 𝟭).Closed := .sum hB .unit
  have hS : (Typ.sig (A ⨁ 𝟭)).Closed := .sig (.sum hA .unit)
  have hΓ' : Ctx.Closed (.sig (A ⨁ 𝟭) :: Γ) := hΓ.cons hS
  have TF₁ : (.sig (A ⨁ 𝟭) :: Γ) ⊢[Δ] Term.app (fmapMb (Term.var (f + 1))) (Term.head x₀) ⦂
      B ⨁ 𝟭 := .app (.app (HasType.fmapMaybe hA hB) Tf.shift0) (.head (.var rfl))
  have TG : Γ ⊢[Δ] Term.lam (Term.app (fmapMb (Term.var (f + 1))) (Term.head x₀)) ⦂
      .sig (A ⨁ 𝟭) ⟶ B ⨁ 𝟭 := .lam hS TF₁
  have T1 : ((.sig (A ⨁ 𝟭) ⟶ B ⨁ 𝟭) :: Γ) ⊢[Δ] Term.lam (Term.appE (Term.delay (Term.var 1))
      (Term.var 0)) ⦂ Ⓔ (.sig (A ⨁ 𝟭)) ⟶ Ⓔ (B ⨁ 𝟭) :=
    .lam (.delayE hS) (.appE (.delay (.var rfl)) (.var rfl))
  have T2 : (Ⓔ (.sig (A ⨁ 𝟭)) :: Γ) ⊢[Δ]
      Term.appE (Term.delay (Term.lam (Term.app (fmapMb (Term.var (f + 2))) (Term.head x₀))))
        (Term.var 0) ⦂ Ⓔ (B ⨁ 𝟭) :=
    .appE (.delay (.lam hS (.app (.app (HasType.fmapMaybe hA hB) Tf.shift0.shift0)
      (.head (.var rfl))))) (.var rfl)
  have TH : Γ ⊢[Δ] Term.fmapHead (Term.var f) ⦂ .sig (A ⨁ 𝟭) ⟶ B ⨁ 𝟭 := HasType.fmapHead hA hB Tf
  -- `▹` unfolded
  have h1 : LogEq.Plus Δ Γ i
      (Term.app (Term.app Term.fmapE (Term.lam (Term.app (fmapMb (Term.var (f + 1)))
        (Term.head x₀)))) (Term.tail (Term.var x)))
      (Term.appE (Term.delay (Term.lam (Term.app (fmapMb (Term.var (f + 1))) (Term.head x₀))))
        (Term.tail (Term.var x))) (Ⓔ (B ⨁ 𝟭)) :=
    ((LogEq.Plus.beta_stable (.arr hS hB') hΓ T1 TG .lam0).app_l hΓ (.app (HasType.fmapE hS hB') TG)
      (HasType.inst (Γ₁ := []) T1 TG) (.tail Tx)).trans (.app (HasType.inst (Γ₁ := []) T1 TG)
          (.tail Tx))
      (LogEq.Plus.beta_stable (.delayE hS) hΓ T2 (.tail Tx) (.tail .var))
  -- `fmap f` written out under the `λ`
  have h2 : ∀ j, LogEq.Plus Δ (.sig (A ⨁ 𝟭) :: Γ) j
      (Term.app (fmapMb (Term.var (f + 1))) (Term.head x₀))
      (Term.case (Term.head x₀) (Term.in1 (Term.app (Term.var (f + 2)) x₀)) (Term.in2 Term.unit))
          (B ⨁ 𝟭) :=
    fun j => LogEq.Plus.fmapMaybe_app hA hB hΓ' Tf.shift0 (.head (.var rfl))
  exact h1.trans (.appE (.delay TG) (.tail Tx))
    ((LogEq.Plus.delay_all hΓ TG TH (fun j => LogEq.Plus.lam' hS hΓ TF₁
      (.case hA .unit (.head (.var rfl)) (.in1 .unit (.app Tf.shift0.shift0 (.var rfl)))
          (.in2 hB .unit))
      (h2 j)) i).appE_l hΓ (.delay TG) (.delay TH) (.tail Tx))

/-- `(λ y . joinMb (head y)) ▹ tail xs = delay joinH ⧁ tail xs`. -/
private theorem LogEq.Plus.joinH_joinMb {i B x} (hB : B.Closed) (hΓ : Ctx.Closed Γ)
    (Tx : Γ ⊢[Δ] Term.var x ⦂ .sig ((B ⨁ 𝟭) ⨁ 𝟭)) :
    LogEq.Plus Δ Γ i
      (Term.app (Term.app Term.fmapE (Term.lam (Term.app Term.joinMb (Term.head x₀)))) (Term.tail
          (Term.var x)))
      (Term.appE (Term.delay Term.joinH) (Term.tail (Term.var x))) (Ⓔ (B ⨁ 𝟭)) := by
  have hB' : (B ⨁ 𝟭).Closed := .sum hB .unit
  have hA' : ((B ⨁ 𝟭) ⨁ 𝟭).Closed := .sum hB' .unit
  have hS : (Typ.sig ((B ⨁ 𝟭) ⨁ 𝟭)).Closed := .sig hA'
  have hΓ' : Ctx.Closed (.sig ((B ⨁ 𝟭) ⨁ 𝟭) :: Γ) := hΓ.cons hS
  have TG : Γ ⊢[Δ] Term.lam (Term.app Term.joinMb (Term.head x₀)) ⦂ .sig ((B ⨁ 𝟭) ⨁ 𝟭) ⟶ B ⨁ 𝟭 :=
    .lam hS (.app (HasType.joinMb hB) (.head (.var rfl)))
  have T1 : ((.sig ((B ⨁ 𝟭) ⨁ 𝟭) ⟶ B ⨁ 𝟭) :: Γ) ⊢[Δ]
      Term.lam (Term.appE (Term.delay (Term.var 1)) (Term.var 0)) ⦂ Ⓔ (.sig ((B ⨁ 𝟭) ⨁ 𝟭)) ⟶ Ⓔ (B ⨁
          𝟭) :=
    .lam (.delayE hS) (.appE (.delay (.var rfl)) (.var rfl))
  have T2 : (Ⓔ (.sig ((B ⨁ 𝟭) ⨁ 𝟭)) :: Γ) ⊢[Δ]
      Term.appE (Term.delay (Term.lam (Term.app Term.joinMb (Term.head x₀)))) (Term.var 0) ⦂ Ⓔ (B ⨁
          𝟭) :=
    .appE (.delay (.lam hS (.app (HasType.joinMb hB) (.head (.var rfl))))) (.var rfl)
  have TH : Γ ⊢[Δ] Term.joinH ⦂ .sig ((B ⨁ 𝟭) ⨁ 𝟭) ⟶ B ⨁ 𝟭 := HasType.joinH hB
  have h1 : LogEq.Plus Δ Γ i
      (Term.app (Term.app Term.fmapE (Term.lam (Term.app Term.joinMb (Term.head x₀)))) (Term.tail
          (Term.var x)))
      (Term.appE (Term.delay (Term.lam (Term.app Term.joinMb (Term.head x₀)))) (Term.tail
          (Term.var x)))
      (Ⓔ (B ⨁ 𝟭)) :=
    ((LogEq.Plus.beta_stable (.arr hS hB') hΓ T1 TG .lam0).app_l hΓ (.app (HasType.fmapE hS hB') TG)
      (HasType.inst (Γ₁ := []) T1 TG) (.tail Tx)).trans (.app (HasType.inst (Γ₁ := []) T1 TG)
          (.tail Tx))
      (LogEq.Plus.beta_stable (.delayE hS) hΓ T2 (.tail Tx) (.tail .var))
  have h2 : ∀ j, LogEq.Plus Δ (.sig ((B ⨁ 𝟭) ⨁ 𝟭) :: Γ) j (Term.app Term.joinMb (Term.head x₀))
      (Term.case (Term.head x₀) x₀ (Term.in2 Term.unit)) (B ⨁ 𝟭) :=
    fun j => .single (LogEq.beta_affine hA' hΓ' (.case hB' .unit (.var rfl) (.var rfl)
        (.in2 hB .unit))
      (.head (.var rfl)) (by simp [Term.Affine, Term.usage]; decide))
  exact h1.trans (.appE (.delay TG) (.tail Tx))
    ((LogEq.Plus.delay_all hΓ TG TH (fun j => LogEq.Plus.lam' hS hΓ
      (.app (HasType.joinMb hB) (.head (.var rfl)))
      (.case hB' .unit (.head (.var rfl)) (.var rfl) (.in2 hB .unit)) (h2 j)) i).appE_l hΓ (.delay
          TG)
      (.delay TH) (.tail Tx))

/-- The right side of `watch_map_value`'s lemma form, `watch (s :: mkSig (delay (fmapHead f) ⧁
tail xs))` with `s = fmap f (head xs)`, is `watch (map (fmap f) xs)`. -/
private theorem LogEq.Plus.watch_fmapHead_to_map {i A B f x} (hA : A.Closed) (hB : B.Closed)
    (hΓ : Ctx.Closed Γ) (Tf : Γ ⊢[Δ] Term.var f ⦂ A ⟶ B) (Tx : Γ ⊢[Δ] Term.var x ⦂ .sig (A ⨁ 𝟭)) :
    LogEq.Plus Δ Γ i
      (Term.watch (Term.sig (B ⨁ 𝟭) (Term.app (fmapMb (Term.var f)) (Term.head (Term.var x)))
        (Term.app (Term.mkSig (B ⨁ 𝟭))
          (Term.appE (Term.delay (Term.fmapHead (Term.var f))) (Term.tail (Term.var x))))))
      (Term.watch (Term.app (Term.app (Term.map (B ⨁ 𝟭)) (fmapMb (Term.var f))) (Term.var x)))
          (Ⓔ B) := by
  have hA' : (A ⨁ 𝟭).Closed := .sum hA .unit
  have hB' : (B ⨁ 𝟭).Closed := .sum hB .unit
  have hS : (Typ.sig (A ⨁ 𝟭)).Closed := .sig hA'
  have TF : Γ ⊢[Δ] fmapMb (Term.var f) ⦂ (A ⨁ 𝟭) ⟶ B ⨁ 𝟭 := .app (HasType.fmapMaybe hA hB) Tf
  have Ts : Γ ⊢[Δ] Term.app (fmapMb (Term.var f)) (Term.head (Term.var x)) ⦂ B ⨁ 𝟭 := .app TF
      (.head Tx)
  have TMS : Γ ⊢[Δ] Term.mkSig (B ⨁ 𝟭) ⦂ Ⓔ (B ⨁ 𝟭) ⟶ Ⓔ (.sig (B ⨁ 𝟭)) := HasType.mkSig hB'
  have TE₁ : Γ ⊢[Δ] Term.appE (Term.delay (Term.fmapHead (Term.var f))) (Term.tail (Term.var x)) ⦂
      Ⓔ (B ⨁ 𝟭) :=
    .appE (.delay (HasType.fmapHead hA hB Tf)) (.tail Tx)
  have TE₂ : Γ ⊢[Δ]
      Term.app (Term.app Term.fmapE
          (Term.lam (Term.app (fmapMb (Term.var (f + 1))) (Term.head x₀))))
        (Term.tail (Term.var x)) ⦂ Ⓔ (B ⨁ 𝟭) :=
    .app (.app (HasType.fmapE hS hB')
        (.lam hS (.app (.app (HasType.fmapMaybe hA hB) Tf.shift0) (.head (.var rfl)))))
      (.tail Tx)
  have h1 : LogEq.Plus Δ Γ i
      (Term.sig (B ⨁ 𝟭) (Term.app (fmapMb (Term.var f)) (Term.head (Term.var x)))
        (Term.app (Term.mkSig (B ⨁ 𝟭))
          (Term.appE (Term.delay (Term.fmapHead (Term.var f))) (Term.tail (Term.var x)))))
      (Term.sig (B ⨁ 𝟭) (Term.app (fmapMb (Term.var f)) (Term.head (Term.var x)))
        (Term.app (Term.mkSig (B ⨁ 𝟭))
          (Term.app (Term.app Term.fmapE (Term.lam (Term.app (fmapMb (Term.var (f + 1)))
              (Term.head x₀))))
            (Term.tail (Term.var x))))) (.sig (B ⨁ 𝟭)) :=
    ((LogEq.Plus.fmapHead_fmap hA hB hΓ Tf Tx).symm' TE₂).app_r hΓ TMS TE₁ TE₂ |>.sig_r hΓ Ts
      (.app TMS TE₁) (.app TMS TE₂)
  have h2 : LogEq.Plus Δ Γ i
      (Term.sig (B ⨁ 𝟭) (Term.app (fmapMb (Term.var f)) (Term.head (Term.var x)))
        (Term.app (Term.mkSig (B ⨁ 𝟭))
          (Term.app (Term.app Term.fmapE (Term.lam (Term.app (fmapMb (Term.var (f + 1)))
              (Term.head x₀))))
            (Term.tail (Term.var x)))))
      (Term.app (Term.app (Term.map (B ⨁ 𝟭)) (fmapMb (Term.var f))) (Term.var x)) (.sig (B ⨁
          𝟭)) :=
    (LogEq.Plus.map_as_mkSig_at hA' hB' hΓ TF fmapMb_stable Tx).symm'
      (.app (.app (HasType.map hA' hB') TF) Tx)
  exact LogEq.Plus.watch' (.sig Ts (.app TMS TE₁)) (.app (.app (HasType.map hA' hB') TF) Tx)
    (h1.trans (.sig Ts (.app TMS TE₂)) h2)

/-- **`f ▹ watch xs = watch (map (fmap f) xs)`** for `f` to a value type, at variables,
from `LogEq.watch_map_value`. -/
theorem LogEq.Plus.watch_map_value_var {i A B f x} (hA : A.Closed) (hB : B.Closed)
    (hD : B.IsValueType) (hΓ : Ctx.Closed Γ) (Tf : Γ ⊢[Δ] Term.var f ⦂ A ⟶ B) (Tx : Γ ⊢[Δ] Term.var x ⦂ .sig (A ⨁ 𝟭)) :
    LogEq.Plus Δ Γ i (Term.app (Term.app Term.fmapE (Term.var f)) (Term.watch (Term.var x)))
      (Term.watch (Term.app (Term.app (Term.map (B ⨁ 𝟭)) (fmapMb (Term.var f))) (Term.var x)))
          (Ⓔ B) :=
  have hB' : (B ⨁ 𝟭).Closed := .sum hB .unit
  have Ts : Γ ⊢[Δ] Term.app (fmapMb (Term.var f)) (Term.head (Term.var x)) ⦂ B ⨁ 𝟭 :=
    .app (.app (HasType.fmapMaybe hA hB) Tf) (.head Tx)
  (LogEq.Plus.fmapE_var hA hB hΓ Tf (.watch Tx) (.watch .var)).trans (.appE (.delay Tf) (.watch Tx))
    ((LogEq.Plus.one (LogEq.watch_map_value hA hB hΓ Tf Tx Ts hD)).trans
      (.watch (.sig Ts (.app (HasType.mkSig hB') (.appE (.delay (HasType.fmapHead hA hB Tf)) (.tail
          Tx)))))
      (LogEq.Plus.watch_fmapHead_to_map hA hB hΓ Tf Tx))

/-- **`mkSig (f ▹ watch xs) ≗ mkSig (watch (map (fmap f) xs))`**, at variables, from
`LogEqO.watch_map_mkSig`. -/
theorem LogEqO.Plus.watch_map_mkSig_var {i A B f x} (hA : A.Closed) (hB : B.Closed)
    (hΓ : Ctx.Closed Γ) (Tf : Γ ⊢[Δ] Term.var f ⦂ A ⟶ B) (Tx : Γ ⊢[Δ] Term.var x ⦂ .sig (A ⨁ 𝟭)) :
    LogEqO.Plus Δ Γ i
      (Term.app (Term.mkSig B) (Term.app (Term.app Term.fmapE (Term.var f)) (Term.watch
          (Term.var x))))
      (Term.app (Term.mkSig B)
        (Term.watch (Term.app (Term.app (Term.map (B ⨁ 𝟭)) (fmapMb (Term.var f)))
            (Term.var x))))
      (Ⓔ (.sig B)) :=
  have hA' : (A ⨁ 𝟭).Closed := .sum hA .unit
  have hB' : (B ⨁ 𝟭).Closed := .sum hB .unit
  have Ts : Γ ⊢[Δ] Term.app (fmapMb (Term.var f)) (Term.head (Term.var x)) ⦂ B ⨁ 𝟭 :=
    .app (.app (HasType.fmapMaybe hA hB) Tf) (.head Tx)
  have TM : Γ ⊢[Δ] Term.mkSig B ⦂ Ⓔ B ⟶ Ⓔ (.sig B) := HasType.mkSig hB
  have T₁ : Γ ⊢[Δ] Term.app (Term.app Term.fmapE (Term.var f)) (Term.watch (Term.var x)) ⦂ Ⓔ B :=
    .app (.app (HasType.fmapE hA hB) Tf) (.watch Tx)
  have T₂ : Γ ⊢[Δ] Term.appE (Term.delay (Term.var f)) (Term.watch (Term.var x)) ⦂ Ⓔ B :=
    .appE (.delay Tf) (.watch Tx)
  have T₃ : Γ ⊢[Δ] Term.watch (Term.sig (B ⨁ 𝟭) (Term.app (fmapMb (Term.var f)) (Term.head
      (Term.var x)))
      (Term.app (Term.mkSig (B ⨁ 𝟭))
        (Term.appE (Term.delay (Term.fmapHead (Term.var f))) (Term.tail (Term.var x))))) ⦂ Ⓔ B :=
    .watch (.sig Ts (.app (HasType.mkSig hB') (.appE (.delay (HasType.fmapHead hA hB Tf)) (.tail
        Tx))))
  have T₄ : Γ ⊢[Δ] Term.watch (Term.app (Term.app (Term.map (B ⨁ 𝟭)) (fmapMb (Term.var f)))
      (Term.var x)) ⦂
      Ⓔ B :=
    .watch (.app (.app (HasType.map hA' hB') (.app (HasType.fmapMaybe hA hB) Tf)) Tx)
  (((LogEq.Plus.fmapE_var hA hB hΓ Tf (.watch Tx) (.watch .var)).app_r hΓ TM T₁ T₂).toOwn (.app TM
      T₁)
    (.app TM T₂)).trans (.app TM T₂)
    ((Chain.single (LogEqO.watch_map_mkSig hA hB hΓ Tf Tx Ts)).trans (.app TM T₃)
      (((LogEq.Plus.watch_fmapHead_to_map hA hB hΓ Tf Tx).app_r hΓ TM T₃ T₄).toOwn (.app TM T₃)
        (.app TM T₄)))

/-- **`watch (nothing :: mkSig (watch xs)) = watch (map joinMb xs)`**, at a variable, from
`LogEq.watch_join`. -/
theorem LogEq.Plus.watch_join_var {i B x} (hB : B.Closed) (hΓ : Ctx.Closed Γ)
    (Tx : Γ ⊢[Δ] Term.var x ⦂ .sig ((B ⨁ 𝟭) ⨁ 𝟭)) :
    LogEq.Plus Δ Γ i
      (Term.watch (Term.sig (B ⨁ 𝟭) (Term.in2 Term.unit)
        (Term.app (Term.mkSig (B ⨁ 𝟭)) (Term.watch (Term.var x)))))
      (Term.watch (Term.app (Term.app (Term.map (B ⨁ 𝟭)) Term.joinMb) (Term.var x))) (Ⓔ B) := by
  have hB' : (B ⨁ 𝟭).Closed := .sum hB .unit
  have hA' : ((B ⨁ 𝟭) ⨁ 𝟭).Closed := .sum hB' .unit
  have hS : (Typ.sig ((B ⨁ 𝟭) ⨁ 𝟭)).Closed := .sig hA'
  have TJ : Γ ⊢[Δ] Term.joinMb ⦂ ((B ⨁ 𝟭) ⨁ 𝟭) ⟶ B ⨁ 𝟭 := HasType.joinMb hB
  have Ts' : Γ ⊢[Δ] Term.app Term.joinMb (Term.head (Term.var x)) ⦂ B ⨁ 𝟭 := .app TJ (.head Tx)
  have TMS : Γ ⊢[Δ] Term.mkSig (B ⨁ 𝟭) ⦂ Ⓔ (B ⨁ 𝟭) ⟶ Ⓔ (.sig (B ⨁ 𝟭)) := HasType.mkSig hB'
  have TE₁ : Γ ⊢[Δ] Term.appE (Term.delay Term.joinH) (Term.tail (Term.var x)) ⦂ Ⓔ (B ⨁ 𝟭) :=
    .appE (.delay (HasType.joinH hB)) (.tail Tx)
  have TE₂ : Γ ⊢[Δ] Term.app (Term.app Term.fmapE (Term.lam (Term.app Term.joinMb (Term.head x₀))))
      (Term.tail (Term.var x)) ⦂ Ⓔ (B ⨁ 𝟭) :=
    .app (.app (HasType.fmapE hS hB') (.lam hS (.app (HasType.joinMb hB) (.head (.var rfl)))))
        (.tail Tx)
  have h1 : LogEq.Plus Δ Γ i
      (Term.sig (B ⨁ 𝟭) (Term.app Term.joinMb (Term.head (Term.var x)))
        (Term.app (Term.mkSig (B ⨁ 𝟭)) (Term.appE (Term.delay Term.joinH) (Term.tail
            (Term.var x)))))
      (Term.sig (B ⨁ 𝟭) (Term.app Term.joinMb (Term.head (Term.var x)))
        (Term.app (Term.mkSig (B ⨁ 𝟭)) (Term.app (Term.app Term.fmapE (Term.lam (Term.app
            Term.joinMb (Term.head x₀))))
          (Term.tail (Term.var x))))) (.sig (B ⨁ 𝟭)) :=
    ((LogEq.Plus.joinH_joinMb hB hΓ Tx).symm' TE₂).app_r hΓ TMS TE₁ TE₂ |>.sig_r hΓ Ts'
      (.app TMS TE₁) (.app TMS TE₂)
  have h2 : LogEq.Plus Δ Γ i
      (Term.sig (B ⨁ 𝟭) (Term.app Term.joinMb (Term.head (Term.var x)))
        (Term.app (Term.mkSig (B ⨁ 𝟭)) (Term.app (Term.app Term.fmapE (Term.lam (Term.app
            Term.joinMb (Term.head x₀))))
          (Term.tail (Term.var x)))))
      (Term.app (Term.app (Term.map (B ⨁ 𝟭)) Term.joinMb) (Term.var x)) (.sig (B ⨁ 𝟭)) :=
    (LogEq.Plus.map_as_mkSig_at hA' hB' hΓ TJ .lam0 Tx).symm' (.app (.app (HasType.map hA' hB') TJ)
        Tx)
  exact (LogEq.Plus.one (LogEq.watch_join hB hΓ Tx (.in2 hB .unit) Ts')).trans
    (.watch (.sig Ts' (.app TMS TE₁)))
    (LogEq.Plus.watch' (.sig Ts' (.app TMS TE₁)) (.app (.app (HasType.map hA' hB') TJ) Tx)
      (h1.trans (.sig Ts' (.app TMS TE₂)) h2))

end Equality
