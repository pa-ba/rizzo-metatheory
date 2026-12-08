import AsyncRaTT.Embedding.Bisimulation

/-!
Sanity checks: the paper's examples, their typing and translation, a
machine run, and programs satisfying the hypotheses of the main theorems.
-/

namespace AsyncRaTT

open AsyncRaTT.Term ClockExp

/-- Solve typing goals by applying the typing rules. -/
macro "ratt_type_check" : tactic => `(tactic|
  repeat' first
    | exact HasType.var rfl (Or.inl rfl)
    | exact HasType.var rfl (Or.inr (by simp [Typ.Stable]))
    | exact HasType.var rfl (Or.inr ‹_›)
    | exact HasType.advA rfl
    | exact trivial
    | assumption
    | rfl
    | constructor)

/-! ### Example terms from the paper and their typing -/

section
variable {Δ : ChanCtx}

/-- `sync = λx.λy. delay_{cl(x) ⊔ cl(y)} (select x y)` (sect. 2.1) -/
def sync : Term :=
  lam (lam (delay (union (cl (var 1)) (cl (var 0))) (select (var 1) (var 0))))

example : ⊪[Δ] sync ⦂ Ⓔ A₁ ⟶ Ⓔ A₂ ⟶ Ⓔ (A₁.selectTy A₂) := by
  unfold sync; ratt_type_check

/-- `map` elaborated into the core calculus (sect. 3.6):
```
map = fix r. λf. λs. let x = π₁ (out s) in let xs = π₂ (out s) in
        into (unbox f x, delay_cl(xs) (adv∀ r f (adv xs)))
```
-/
def map (B : Typ) : Term :=
  fix (lam (lam (letin (pr1 (out (var 0))) (letin (pr2 (out (var 1)))
    (into B (pair (app (unbox (var 3)) (var 1))
      (delay (cl (var 0)) (app (app (advA (var 4)) (var 3)) (adv (var 0))))))))))

example : ⊪[Δ] map B ⦂ □ (A ⟶ B) ⟶ .sig A ⟶ .sig B := by
  unfold map; ratt_type_check

/-- `sigAwait_κ = fix x. delay_cl(wait_κ) (into (adv wait_κ, adv∀ x))` (sect. 2.2) -/
def sigAwait (A : Typ) (κ : Chan) : Term :=
  fix (delay (cl (wait κ)) (into A (pair (adv (wait κ)) (advA (var 0)))))

theorem sigAwait_typed : Δ.lookup κ = some A → ⊪[Δ] sigAwait A κ ⦂ Ⓔ (.sig A) := by
  intro L; unfold sigAwait; ratt_type_check

/-- Example (5): `λx. delay_cl(x) (let y = adv x in delay_cl(y) (suc (adv y)))` (sect. 6.1) -/
def ex5 : Term :=
  lam (delay (cl (var 0)) (letin (adv (var 0)) (delay (cl (var 0)) (suc (adv (var 0))))))

example : ⊪[Δ] ex5 ⦂ Ⓔ (Ⓔ .nat) ⟶ Ⓔ (Ⓔ .nat) := by
  unfold ex5; ratt_type_check

/-- `cnt_κ = fix r. λn. into (n, delay_cl(wait_κ) (adv∀ r (suc n)))` counts
ticks on `κ` from `n`. -/
def cnt (κ : Chan) : Term :=
  fix (lam (into .nat (pair (var 0) (delay (cl (wait κ)) (app (advA (var 1)) (suc (var 0)))))))

/-- `boxCex_κ = let b = box (cnt_κ 0) in into (0, delay_cl(wait_κ) (unbox b))`
produces `0, 0, 1, 2, …`; erasing `□` would share one in-place updated
Rizzo signal and produce `0, 1, 2, …`, hence the thunks. -/
def boxCex (κ : Chan) : Term :=
  letin (box (app (cnt κ) zero)) (into .nat (pair zero (delay (cl (wait κ)) (unbox (var 0)))))

theorem boxCex_typed : Δ.lookup κ = some .unit → ⊪[Δ] boxCex κ ⦂ .sig .nat := by
  intro L; unfold boxCex cnt; ratt_type_check

/-- `switch` elaborated into the core calculus (sect. 3.2):
```
switch = fix r. λs. λd. let x = π₁ (out s) in let xs = π₂ (out s) in
  into (x, delay_{cl(xs) ⊔ cl(d)} (case select xs d of
      in₁ p. case p of in₁ q. adv∀ r (π₁ q) (π₂ q) ; in₂ q. π₂ q
      in₂ q. π₂ q))
```
-/
def switch (A : Typ) : Term :=
  fix (lam (lam (letin (pr1 (out (var 1))) (letin (pr2 (out (var 2)))
    (into A (pair (var 1)
      (delay (union (cl (var 0)) (cl (var 2)))
        (case (select (var 0) (var 2))
          (case (var 0)
            (app (app (advA (var 6)) (pr1 (var 0))) (pr2 (var 0)))
            (pr2 (var 0)))
          (pr2 (var 0))))))))))

theorem switch_typed : ⊪[Δ] switch A ⦂ .sig A ⟶ Ⓔ (.sig A) ⟶ .sig A := by
  unfold switch; ratt_type_check

/-- `scan` elaborated into the core calculus (sect. 3.6); `B` must be stable:
```
scan = fix r. λf. λacc. λs. let x = π₁ (out s) in let xs = π₂ (out s) in
  let acc' = unbox f acc x in into (acc', delay_cl(xs) (adv∀ r f acc' (adv xs)))
```
-/
def scan (B : Typ) : Term :=
  fix (lam (lam (lam (letin (pr1 (out (var 0))) (letin (pr2 (out (var 1)))
    (letin (app (app (unbox (var 4)) (var 3)) (var 1))
      (into B (pair (var 0)
        (delay (cl (var 1)) (app (app (app (advA (var 6)) (var 5)) (var 0)) (adv (var 1))))))))))))

example : B.Stable → ⊪[Δ] scan B ⦂ □ (B ⟶ A ⟶ B) ⟶ B ⟶ .sig A ⟶ .sig B := by
  intro hB; unfold scan; ratt_type_check

end

/-! ### Negative typing tests

Each violates a condition the lock encoding of `Γ□` must enforce. -/

section
variable {Δ : ChanCtx} {A : Typ} {κ : Chan}

/-- `adv` needs a tick in the context. -/
example : ¬ (⊪[Δ] lam (adv (var 0)) ⦂ Ⓔ A ⟶ A) := by
  intro T
  cases T with | lam T => cases T with | adv L => cases L with | var L => cases L

/-- A lock destroys the ticks to its left, so `adv` cannot reach across `box`. -/
example : ¬ (⊪[Δ] delay (cl (wait κ)) (box (adv (wait κ))) ⦂ Ⓔ (□ A)) := by
  intro T
  cases T with | delay _ T => cases T with | box T => cases T with | adv L => cases L

/-- A variable of non-stable type is not accessible across a tick. -/
example : ¬ (⊪[Δ] lam (delay (cl (wait κ)) (var 0)) ⦂ Ⓔ A ⟶ Ⓔ (Ⓔ A)) := by
  intro T
  cases T with | lam T => cases T with | delay _ T => cases T with | var L h =>
  rcases h with rfl | h
  · simp [Ctx.lookup] at L
  · simp [Typ.Stable] at h

/-- `adv∀ x` needs a tick, not just a variable of type `Ⓐ A`. -/
example : ¬ (⊪[Δ] lam (advA (var 0)) ⦂ Ⓐ A ⟶ A) := by
  intro T
  cases T with | lam T => cases T with | advA L => simp [Ctx.lookup] at L

/-- `adv v` must advance the value named by the *last* tick's clock expression. -/
example : ¬ (⊪[Δ] lam (lam (delay (cl (var 0)) (adv (var 1)))) ⦂
    Ⓔ A ⟶ Ⓔ A ⟶ Ⓔ A) := by
  intro T
  cases T with | lam T => cases T with | lam T => cases T with | delay _ T =>
  cases T with | adv L _ _ he => cases L; simp [Term.rename] at he

/-- `select` needs the tick's clock to be a union of exactly two `cl(·)`s. -/
example : ¬ (⊪[Δ] lam (lam (lam (delay (union (cl (var 2)) (union (cl (var 1)) (cl (var 0))))
    (select (var 2) (var 1))))) ⦂ Ⓔ A ⟶ Ⓔ A ⟶ Ⓔ A ⟶ Ⓔ (A.selectTy A)) := by
  intro T
  cases T with | lam T => cases T with | lam T => cases T with | lam T =>
  cases T with | delay _ T => cases T with | select L => cases L

end

/-! ### Translation to Rizzo -/

/-- `λx. delay_cl(x) (adv x)` translates to `λx. delay (λy. y) *> x`. -/
example : ToRizzo.translate (lam (delay (cl (var 0)) (adv (var 0)))) =
    .lam (.appE (.delay (.lam (.var 0))) (.var 0)) := rfl

/-- `delay` without `adv` or `select`: `λx. delay_cl(x) ()` translates to
`λx. delay (λ_. ()) *> x`. -/
example : ToRizzo.translate (lam (delay (cl (var 0)) unit)) =
    .lam (.appE (.delay (.lam .unit)) (.var 0)) := rfl

/-- `sigAwait_κ = fix x. delay_cl(wait_κ) (into (adv wait_κ, adv∀ x))`
translates to `fix x. delay (λx' y. into (y, x')) <*> x *> wait κ`. -/
example : ToRizzo.translate (sigAwait A κ) =
    .fix (.appE (.appA (.delay (.lam (.lam (.app (.lam (.sig (ToRizzo.trTyp A) (.pr1 (.var 0)) (.pr2 (.var 0))))
      (.pair (.var 0) (.var 1)))))) (.var 0)) (.wait (.chan κ))) := rfl

/-- `λb. unbox b` translates to `λb. b ()`, and `box ()` to `λ_. ()`. -/
example : ToRizzo.translate (lam (unbox (var 0))) = .lam (.app (.var 0) .unit) := rfl

example : ToRizzo.translate (box unit) = .lam .unit := rfl

/-- The boxed counter becomes a thunk applied inside the delayed computation. -/
example : ToRizzo.translate (boxCex κ) =
    .app (.lam (.app (.lam (.sig NatTy (.pr1 (.var 0)) (.pr2 (.var 0))))
        (.pair .zero
          (.appE (.delay (.lam (.app (.var 1) .unit))) (.wait (.chan κ))))))
      (.lam (.app (ToRizzo.translate (cnt κ)) .zero)) := rfl

example {Δ : ChanCtx} : Δ.lookup κ = some .unit →
    [] ⊢[ToRizzo.trChanCtx Δ] ToRizzo.translate (boxCex κ) ⦂ .sig NatTy :=
  fun L => ToRizzo.translate_typing (A := .sig .nat) (boxCex_typed L)

example {Δ : ChanCtx} : [] ⊢[ToRizzo.trChanCtx Δ] ToRizzo.translate (switch A) ⦂
    ToRizzo.trTyp (.sig A ⟶ Ⓔ (.sig A) ⟶ .sig A) :=
  ToRizzo.translate_typing switch_typed

example {Δ : ChanCtx} : Δ.lookup κ = some A →
    [] ⊢[ToRizzo.trChanCtx Δ] ToRizzo.translate (sigAwait A κ) ⦂ Ⓔ (.sig (ToRizzo.trTyp A)) :=
  fun L => ToRizzo.translate_typing (A := Ⓔ (.sig A)) (sigAwait_typed L)

/-! ### Operational semantics -/

/-- `boxCex_0` on two ticks of channel `0` outputs `0`, then `0`, then `1`. -/
theorem boxCex_run : ∃ s₀ s₁ s₂,
    InitStep (boxCex 0) [zero] s₀ ∧
    ReactStep s₀ ⟨0, unit⟩ [some zero] s₁ ∧
    ReactStep s₁ ⟨0, unit⟩ [some (suc zero)] s₂ := by
  apply Exists.intro; apply Exists.intro; apply Exists.intro
  refine ⟨?I, ?R₁, ?R₂⟩
  case I =>
    apply InitStep.init
    unfold boxCex
    apply Eval.letin
    · exact Eval.value trivial
    simp only [Term.subst, ClockExp.subst]
    apply Eval.into
    apply Eval.pair
    · exact Eval.value trivial
    · exact Eval.delay
    exact .sig
  case R₁ =>
    apply ReactStep.react
    apply ReactSigs.compute
    · simp [Store.fresh, ClockExp.clockOf, Term.clockOf]
    · apply Eval.advLoc
      · rfl
      apply Eval.unbox
      · exact Eval.value trivial
      unfold cnt
      apply Eval.app
      · apply Eval.fix
        exact Eval.value trivial
      · exact Eval.value trivial
      simp only [Term.subst, ClockExp.subst]
      apply Eval.into
      apply Eval.pair
      · exact Eval.value trivial
      exact Eval.delay
    · exact .nil
  case R₂ =>
    apply ReactStep.react
    apply ReactSigs.compute
    · simp [Store.fresh, ClockExp.clockOf, Term.clockOf]
    · apply Eval.advLoc
      · rfl
      apply Eval.app
      · apply Eval.advA
        exact Eval.value trivial
      · exact Eval.value trivial
      simp only [Term.subst, ClockExp.subst]
      apply Eval.into
      apply Eval.pair
      · exact Eval.value trivial
      exact Eval.delay
    · exact .nil

/-- The corresponding run of the machine. -/
example : ∃ s, Steps (boxCex 0) [⟨0, unit⟩, ⟨0, unit⟩] [suc zero] [true] s :=
  let ⟨_, _, s₂, I, R₁, R₂⟩ := boxCex_run
  ⟨s₂, .react (.react (.init I) R₁) R₂⟩

/-! ### The hypotheses of adequacy are satisfiable -/

/-- Two push channels, `0` and `1`, of type `𝟭`. -/
def Δcex2 : ChanCtx := AList.insert 1 𝟭 (AList.insert 0 𝟭 ∅)

lemma Δcex2_lookup : ∀ κ, κ = 0 ∨ κ = 1 → Δcex2.lookup κ = some (𝟭 : Typ) := by
  rintro κ (rfl | rfl)
  · rw [Δcex2, AList.lookup_insert_ne (by decide), AList.lookup_insert]
  · rw [Δcex2, AList.lookup_insert]

lemma Δcex2_valueType : Δcex2.ValueTypes := by
  intro κ T L
  have h := AList.mem_lookup_iff.mp L
  simp [Δcex2] at h
  rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> trivial

lemma Δcex2_event {κ} : κ = 0 ∨ κ = 1 → (⟨κ, unit⟩ : Event).WellTyped Δcex2 :=
  fun h => ⟨𝟭, Δcex2_lookup κ h, trivial, trivial, .unit⟩

/-- Adequacy applies to `boxCex_0`, so its statement is not vacuous. -/
example : ∃ vs bs s, Steps (boxCex 0) [⟨0, unit⟩, ⟨0, unit⟩] vs bs s :=
  (ToRizzo.translate_adequate Δcex2_valueType (.sig (A := Typ.nat) trivial)
    (boxCex_typed (Δcex2_lookup 0 (.inl rfl))) (by simp [Δcex2_event])).1

/-- The output trace (reversed) of `boxCex_0` on two ticks of channel `0`. -/
theorem boxCex_trace : Trace (boxCex 0) [⟨0, unit⟩, ⟨0, unit⟩]
    [([suc zero], [true]), ([zero], [true]), ([zero], [false])] :=
  let ⟨_, _, s₂, I, R₁, R₂⟩ := boxCex_run
  .cons ⟨s₂, .react (.react (.init I) R₁) R₂⟩
    (.cons ⟨_, .react (.init I) R₁⟩ (.cons ⟨_, .init I⟩ .nil))

/-- The translation produces the translated trace. -/
example : SigTrace (ToRizzo.translate (boxCex 0)) (ToRizzo.trChanCtx Δcex2)
    ([⟨0, unit⟩, ⟨0, unit⟩].map ToRizzo.trEvent)
    ([([suc zero], [true]), ([zero], [true]), ([zero], [false])].map ToRizzo.trOut) := by
  obtain ⟨os, hOs, hRs⟩ := ToRizzo.translate_trace (es := [⟨0, unit⟩, ⟨0, unit⟩])
    Δcex2_valueType (.sig (A := Typ.nat) trivial) (boxCex_typed (Δcex2_lookup 0 (.inl rfl)))
    (by simp [Δcex2_event])
  rwa [← boxCex_trace.determ hOs] at hRs

/-! ### Several output signals -/

/-- Two independent counters, on channels `0` and `1`: two output signals. -/
def boxCex2 : Term := pair (boxCex 0) (boxCex 1)

theorem boxCex2_typed : ⊪[Δcex2] boxCex2 ⦂ .sig .nat ⨂ .sig .nat :=
  .pair (boxCex_typed (Δcex2_lookup 0 (.inl rfl))) (boxCex_typed (Δcex2_lookup 1 (.inr rfl)))

theorem boxCex2_sigs : (Typ.sig .nat ⨂ Typ.sig .nat).IsSigs [.nat, .nat] :=
  .prod (As := [.nat]) (Bs := [.nat]) (.sig (A := .nat) trivial) (.sig (A := .nat) trivial)

/-- Adequacy applies to a program with two output signals. -/
example : ∃ vs bs s, Steps boxCex2 [⟨0, unit⟩, ⟨1, unit⟩] vs bs s :=
  (ToRizzo.translate_adequate Δcex2_valueType boxCex2_sigs boxCex2_typed
    (by simp [Δcex2_event])).1

/-- Bisimilarity applies to it as well. -/
example : ∃ s r, ToRizzo.AInit boxCex2 s ∧
    ToRizzo.RInit (ToRizzo.translate boxCex2) (ToRizzo.trChanCtx Δcex2) r ∧
    ToRizzo.Bisimilar Δcex2 s r := by
  obtain ⟨⟨s, r, hA, hR⟩, hB⟩ :=
    ToRizzo.translate_bisimilar Δcex2_valueType boxCex2_sigs boxCex2_typed
  exact ⟨s, r, hA, hR, hB s r hA hR⟩

end AsyncRaTT
