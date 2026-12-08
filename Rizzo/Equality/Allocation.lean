import Rizzo.Preservation

/-!
A well-typed machine allocates channels at closed types only, since `newchan A` needs a
closed `A`. The proofs follow those of type preservation.
-/

open Term Typ MVal

/-- The channels of `Δ'` that `Δ` lacks have closed types. -/
def ChanCtx.ClosedOver (Δ Δ' : ChanCtx) : Prop :=
  ∀ ⦃κ : Chan⦄ ⦃B : Typ⦄, Δ'.lookup κ = some B → κ ∉ Δ → B.Closed

lemma ChanCtx.ClosedOver.refl (Δ : ChanCtx) : Δ.ClosedOver Δ :=
  fun _ _ h n => absurd (AList.mem_of_lookup_eq_some h) n

lemma ChanCtx.ClosedOver.cons {Δ₀ Δ : ChanCtx} {κ} {A : Typ} {p : κ ∉ Δ} : Δ₀.ClosedOver Δ →
    A.Closed → Δ₀.ClosedOver (Δ.cons κ A p) := by
  intro h hA
  intro κ' B hl n
  by_cases e : κ' = κ
  · subst e
    have := AList.lookup_cons κ' A Δ p
    rw [hl] at this
    obtain rfl : B = A := by simpa using this
    exact hA
  · rw [AList.lookup_cons_ne p e] at hl
    exact h hl n

--------------------------------
-- Evaluation and advance     --
--------------------------------

/-- **Evaluation allocates channels at closed types only.** -/
theorem Eval.closedOver {Δ₀ : ChanCtx} {t A} {v : MVal} {ε ε' : Env} :
    ⊩{ε} t ⦂ A → (t, ε) ⇓ (v, ε') → Δ₀.ClosedOver ε.chans → Δ₀.ClosedOver ε'.chans := by
  suffices H : ∀ {C : Term × Env} {C' : MVal × Env}, C ⇓ C' → ∀ {A}, ⊩{C.2} C.1 ⦂ A →
      Δ₀.ClosedOver C.2.chans → Δ₀.ClosedOver C'.2.chans from fun T R => H R T
  intro C C' R
  induction R with
  | value => exact fun _ h => h
  | pair R₁ R₂ ih₁ ih₂ | appE R₁ R₂ ih₁ ih₂ | select R₁ R₂ ih₁ ih₂ | appA R₁ R₂ ih₁ ih₂
  | sig R₁ R₂ ih₁ ih₂ =>
      intro A T h
      cases T.term
      rename_i T₁ T₂
      have U₁ := Eval.preserve ⟨T₁, T.env⟩ R₁
      exact ih₂ (EvalType.Eval_aux' U₁ R₁ ⟨T₂, T.env⟩) (ih₁ ⟨T₁, T.env⟩ h)
  | in1 _ ih | in2 _ ih | cons _ ih | pr1 _ ih | pr2 _ ih | wait _ ih | watch _ ih | tail _ ih
  | head _ _ ih =>
      intro A T h
      cases T.term
      rename_i T₁
      exact ih ⟨T₁, T.env⟩ h
  | case1 R₁ R₂ ih₁ ih₂ =>
      intro A T h
      cases T.term with | case _ _ T₁ T₂ T₃ =>
      have U₁ := Eval.preserve ⟨T₁, T.env⟩ R₁
      cases U₁.term with | in1 _ V₁ =>
      exact ih₂ ⟨V₁.sub (HasType.Eval_aux R₁ T₂), U₁.env⟩ (ih₁ ⟨T₁, T.env⟩ h)
  | case2 R₁ R₂ ih₁ ih₂ =>
      intro A T h
      cases T.term with | case _ _ T₁ T₂ T₃ =>
      have U₁ := Eval.preserve ⟨T₁, T.env⟩ R₁
      cases U₁.term with | in2 _ V₁ =>
      exact ih₂ ⟨V₁.sub (HasType.Eval_aux R₁ T₃), U₁.env⟩ (ih₁ ⟨T₁, T.env⟩ h)
  | app R₁ R₂ R₃ ih₁ ih₂ ih₃ =>
      intro A T h
      cases T.term with | app T₁ T₂ =>
      have U₁ := Eval.preserve ⟨T₁, T.env⟩ R₁
      have U₂ := Eval.preserve (EvalType.Eval_aux' U₁ R₁ ⟨T₂, T.env⟩) R₂
      have U₁' := EvalType.Eval_aux' U₂ R₂ U₁
      cases U₁'.term with | lam _ V₁ =>
      exact ih₃ ⟨U₂.term.sub V₁, U₂.env⟩
        (ih₂ (EvalType.Eval_aux' U₁ R₁ ⟨T₂, T.env⟩) (ih₁ ⟨T₁, T.env⟩ h))
  | newchan =>
      intro A T h
      cases T.term with
      | newchan hA => exact ChanCtx.ClosedOver.cons (p := AList.alloc_fresh _) h hA
  | fix _ ih =>
      intro A T h
      have T₁ := T.term.delay
      cases T.term with | fix _ T₂ => exact ih ⟨T₁.sub T₂, T.env⟩ h
  | @recur t ε B v ε₁ A' s w ε₂ u ε₃ R₁ R₂ R₃ ih₁ ih₂ ih₃ =>
      intro A T h
      cases T.term with | recur WF₂ WF₁ T₂ T₁ =>
      have U₁ := Eval.preserve ⟨T₁, T.env⟩ R₁
      have U₂ := EvalType.Eval_aux' U₁ R₁ ⟨T₂, T.env⟩
      cases U₁.term with | cons _ Tv =>
      have WF₃ := WF₂
      cases WF₂ with | mu WF₂ =>
      have T₃ : ⊢[ε₁.chans, ε₁.now.type]
          ((Term.fmap₁ B (μ B) (μ B ⨂ A')).app
            ((Term.var 0).pair (Term.recur B A' s (Term.var 0))).lam).app v ⦂
            B.sub (μ B ⨂ A') :=
        .app (.app (HasType.fmap₁ WF₂ WF₃ (WF₃.prod WF₁))
          (.lam WF₃ (.pair (.var rfl) (.recur WF₃ WF₁ U₂.term.weaken (.var rfl))))) Tv
      have U₃ := Eval.preserve ⟨T₃, U₂.env⟩ R₂
      have U₂' := EvalType.Eval_aux' U₃ R₂ U₂
      exact ih₃ ⟨U₃.term.sub U₂'.term, U₂'.env⟩ (ih₂ ⟨T₃, U₂.env⟩ (ih₁ ⟨T₁, T.env⟩ h))

/-- **Advancing on a well-typed event allocates channels at closed types only.** -/
theorem Adv.closedOver {Δ₀ : ChanCtx} {e A} {v v' : MVal} {ε ε' : Env} :
    ⊢[ε.chans] e ⦂Event → ⊩{ε} v ⦂ Ⓔ A → (v, ε) [e]⇘ (v', ε') →
    Δ₀.ClosedOver ε.chans → Δ₀.ClosedOver ε'.chans := by
  suffices H : ∀ {C C' : MVal × Env}, C [e]⇘ C' → ∀ {A}, ⊢[C.2.chans] e ⦂Event →
      ⊩{C.2} C.1 ⦂ Ⓔ A → Δ₀.ClosedOver C.2.chans → Δ₀.ClosedOver C'.2.chans from
    fun I T R => H R I T
  intro C C' R
  induction R with
  | tail => exact fun _ _ h => h
  | watch => exact fun _ _ h => h
  | @wait ε w ε' κ u R =>
      intro A I T h
      obtain ⟨B, hlook, hu⟩ := I
      exact Eval.closedOver ⟨HasType.le hu (AList.le_empty _) (AList.refl _), T.env⟩ R h
  | appE R₁ R₂ ih =>
      intro A I T h
      cases T.term with | appE T₁ T₂ =>
      cases T₁ with | delay T₁ =>
      have V₂ := Adv.preserve I ⟨T₂, T.env⟩ R₁
      have U₁ := EvalType.Adv_aux' V₂ R₁ (EvalType.mk T₁ T.env)
      exact Eval.closedOver ⟨.app U₁.term V₂.term, U₁.env⟩ R₂ (ih I ⟨T₂, T.env⟩ h)
  | select1 _ _ _ ih =>
      intro A I T h
      cases T.term with | select _ _ T₁ T₂ => exact ih I ⟨T₁, T.env⟩ h
  | select2 _ _ _ ih =>
      intro A I T h
      cases T.term with | select _ _ T₁ T₂ => exact ih I ⟨T₂, T.env⟩ h
  | select3 _ _ R₁ R₂ ih₁ ih₂ =>
      intro A I T h
      cases T.term with | select _ _ T₁ T₂ =>
      have U₁ := Adv.preserve I ⟨T₁, T.env⟩ R₁
      exact ih₂ (I.le R₁.incr.chans) (EvalType.Adv_aux' U₁ R₁ ⟨T₂, T.env⟩)
        (ih₁ I ⟨T₁, T.env⟩ h)

--------------------------------
-- Updates and steps          --
--------------------------------

theorem Update.closedOver {Δ₀ : ChanCtx} {e} {ε ε' : Env} :
    ⊢[ε.chans] e ⦂Event → ⊢ ε ⦂Env → ε [e]⇒ ε' → Δ₀.ClosedOver ε.chans →
    Δ₀.ClosedOver ε'.chans := by
  intro I T R h
  cases R with
  | skip => exact h
  | adv _ R _ =>
      have h' := R.closedOver I T.tail_type h
      exact h'

theorem Updates.closedOver {Δ₀ : ChanCtx} {e} {ε ε' : Env} :
    ⊢[ε.chans] e ⦂Event → ⊢ ε ⦂Env → ε [e]⇒* ε' → Δ₀.ClosedOver ε.chans →
    Δ₀.ClosedOver ε'.chans := by
  intro I T Rs
  induction Rs with
  | nil => exact fun h => h
  | cons R _ ih =>
      exact fun h => ih (I.le R.incr_chans) (R.preserve I T) (R.closedOver I T h)

/-- **A reactive step allocates channels at closed types only.** -/
theorem ReactStep.closedOver {Δ₀ Δ Δ' : ChanCtx} {e} {v v' : MVal} {η η'} :
    ⊢[Δ] e ⦂Event → ⊢[Δ] η ⦂now → (v, η, Δ) [e]⟹ (v', η', Δ') → Δ₀.ClosedOver Δ →
    Δ₀.ClosedOver Δ' := by
  intro I T R h
  cases R with
  | react Rs =>
      exact Updates.closedOver I (IsEnv.start T) Rs h

/-- **The init step allocates channels at closed types only.** -/
theorem InitStep.closedOver {Δ Δ' : ChanCtx} {t A} {v : MVal} {η} :
    ⊢[Δ] t ⦂ A → (t, Δ) init⟹ (v, η, Δ') → Δ.ClosedOver Δ' := by
  intro T R
  cases R with
  | init R => exact R.closedOver (EvalType.empty T) (ChanCtx.ClosedOver.refl Δ)
