import Rizzo.Equality.Channels
import Rizzo.Equality.Allocation

/-!
The values of events up to a renaming of channels: two machines that allocate
channels name them independently, so each receives an event's value under its own
names. A term and its renaming are two instances of one open term (`Term.absChans`),
which relates them in the logical relation.
-/

open Term Typ

----------------------------------------
-- Channels replaced by variables     --
----------------------------------------

/-- `t` with every channel in `γ` replaced by the variable for its position in `γ`,
counted from `k` (the number of binders around `t`). -/
def Term.absChans (t : Term) (γ : List Term) (k : Nat) : Term :=
  match t with
  | chan κ => if Term.chan κ ∈ γ then var (k + γ.idxOf (Term.chan κ)) else chan κ
  | unit => unit
  | pair t1 t2 => pair (t1.absChans γ k) (t2.absChans γ k)
  | in1 t' => in1 (t'.absChans γ k)
  | in2 t' => in2 (t'.absChans γ k)
  | lam u => lam (u.absChans γ (k + 1))
  | app t1 t2 => app (t1.absChans γ k) (t2.absChans γ k)
  | case t1 t2 t3 => case (t1.absChans γ k) (t2.absChans γ (k + 1)) (t3.absChans γ (k + 1))
  | pr1 t' => pr1 (t'.absChans γ k)
  | pr2 t' => pr2 (t'.absChans γ k)
  | delay t' => delay (t'.absChans γ k)
  | never => never
  | wait t' => wait (t'.absChans γ k)
  | watch t' => watch (t'.absChans γ k)
  | newchan A => newchan A
  | select t1 t2 => select (t1.absChans γ k) (t2.absChans γ k)
  | appE t1 t2 => appE (t1.absChans γ k) (t2.absChans γ k)
  | appA t1 t2 => appA (t1.absChans γ k) (t2.absChans γ k)
  | head t' => head (t'.absChans γ k)
  | tail t' => tail (t'.absChans γ k)
  | sig A t1 t2 => sig A (t1.absChans γ k) (t2.absChans γ k)
  | cons A t' => cons A (t'.absChans γ k)
  | recur F B t1 t2 => recur F B (t1.absChans γ (k + 1)) (t2.absChans γ k)
  | var x => var x
  | loc l => loc l
  | fix u => fix (u.absChans γ (k + 1))

/-- Substituting the channels back gives the term. -/
theorem Term.subs_absChans {t : Term} {γ : List Term} :
    ∀ {k}, t.ClosedAt k → (t.absChans γ k).subs γ k = t := by
  induction t with
  | chan κ =>
      intro k _
      by_cases h : Term.chan κ ∈ γ
      · rw [Term.absChans, ite_eq_left h]
        exact Term.subs_var_add (List.getElem?_idxOf h)
      · rw [Term.absChans, ite_eq_right h]; rfl
  | _ => intro k C; simp_all [Term.ClosedAt, Term.subs, Term.absChans]

---------------------------------
-- A term and its renaming     --
---------------------------------

/-- `t` is `s` with every channel replaced by one that `ρ` pairs it with. As `Term.Ren`
relating no location, a term that refers to a signal has no renaming. -/
abbrev ChanRen.Renames (ρ : ChanRen) : Term → Term → Prop := Term.Ren (fun _ _ => False) ρ

namespace ChanRen.Renames

open Equality

variable {ρ ρ' : ChanRen} {s t u : Term}

/-- The renaming read from the other machine. -/
lemma swap : ρ.Renames s t → ρ.swap.Renames t s := fun h => Term.Ren.swap h

/-- A renaming under a composite of renamings goes through a term of the middle machine. -/
theorem split : (ρ.comp ρ').Renames s u → ∃ t, ρ.Renames s t ∧ ρ'.Renames t u := by
  intro h
  induction h with
  | loc h => exact h.elim
  | chan hb =>
      obtain ⟨κ, a, b⟩ := hb
      exact ⟨_, .chan a, .chan b⟩
  | _ =>
      try casesm* ∃ _, _, _ ∧ _
      exact ⟨_, by constructor <;> assumption, by constructor <;> assumption⟩

/-- A renaming has the term's type, in the other machine's channel context. -/
theorem typed {Δ₁ Δ₂} : Chans.Wf ⟨Δ₁, Δ₂, ρ⟩ → ρ.Renames s t →
    ∀ {Γ A}, (Γ ⊢[Δ₁] s ⦂ A) → (Γ ⊢[Δ₂] t ⦂ A) := by
  intro hC h
  induction h with
  | loc h => exact h.elim
  | chan hb =>
      intro Γ A T
      cases T with | chan hl =>
      obtain ⟨B, l₁, l₂⟩ := hC.typed hb
      obtain rfl : B = _ := Option.some.inj (l₁.symm.trans hl)
      exact .chan l₂
  | case _ _ _ ih₁ ih₂ ih₃ =>
      intro Γ A T
      cases T with | case W₁ W₂ T₁ T₂ T₃ => exact .case W₁ W₂ (ih₁ T₁) (ih₂ T₂) (ih₃ T₃)
  | _ =>
      intro Γ A T
      cases T
      constructor <;> first | assumption | (apply_assumption; assumption)

/-- A term mentioning only channels paired with themselves is its own renaming. -/
theorem refl {Δ Γ A} : Γ ⊢[Δ] t ⦂ A → (∀ κ, κ ∈ Δ → ρ κ κ) → ρ.Renames t t :=
  fun T hρ => T.ren_refl (fun _ h => by simp at h) hρ

end ChanRen.Renames

/-- `ρ` pairs every channel that `v` mentions (for event values, which refer to no
signal). -/
def ChanRen.Covers (ρ : ChanRen) (v : Term) : Prop := ∃ w, ρ.Renames v w

namespace Equality

/-- The renaming of an event of one machine is an event of the other. -/
lemma _root_.IsEvent.renames {Δ₁ Δ₂} {ρ : ChanRen} (hC : Chans.Wf ⟨Δ₁, Δ₂, ρ⟩) {e : Event} {κ v} :
    ⊢[Δ₁] e ⦂Event → ρ e.chan κ → ρ.Renames e.val v → ⊢[Δ₂] (κ ↦ v) ⦂Event := by
  intro h hb R
  obtain ⟨A, hA, T⟩ := h
  obtain ⟨B, l₁, l₂⟩ := hC.typed hb
  obtain rfl : B = A := Option.some.inj (l₁.symm.trans hA)
  exact ⟨B, l₂, R.typed hC T⟩

-------------------------------------------------
-- A term and its renaming as two instances    --
-------------------------------------------------

/-- The entries of two substitutions of related channels, at the position
of a channel of the first. -/
lemma Chans.Subs.get {C : Chans} {Γ : Ctx} {γ₁ γ₂ : List Term} : Chans.Subs C Γ γ₁ γ₂ →
    ∀ {i : Nat} {κ₁ : Chan}, γ₁[i]? = some (Term.chan κ₁) →
      ∃ κ₂ B, γ₂[i]? = some (Term.chan κ₂) ∧ Γ[i]? = some (Typ.chan B) ∧ C.ρ κ₁ κ₂ ∧
        C.Δ₁.lookup κ₁ = some B := by
  intro h
  induction h with
  | nil => intro i κ₁ hi; simp at hi
  | cons hb l₁ _ _ ih =>
      intro i κ₁ hi
      cases i with
      | zero =>
          obtain rfl : _ = κ₁ := by simpa using hi
          exact ⟨_, _, rfl, rfl, hb, l₁⟩
      | succ i => exact ih (by simpa using hi)

/-- The related channels of the left machine that `Δ` lacks, as two substitutions of
partners, typed in a closed context. -/
lemma Chans.Wf.enum {C : Chans} {Δ : ChanCtx} : C.Wf → Δ.ClosedOver C.Δ₁ →
    ∃ Γ γ₁ γ₂, Chans.Subs C Γ γ₁ γ₂ ∧ Ctx.Closed Γ ∧
      ∀ ⦃κ₁ κ₂ : Chan⦄, C.ρ κ₁ κ₂ → κ₁ ∉ Δ → Term.chan κ₁ ∈ γ₁ := by
  intro hC hcl
  have key : ∀ L : List Chan, ∃ Γ γ₁ γ₂, Chans.Subs C Γ γ₁ γ₂ ∧ Ctx.Closed Γ ∧
      ∀ κ₁ ∈ L, ∀ κ₂, C.ρ κ₁ κ₂ → κ₁ ∉ Δ → Term.chan κ₁ ∈ γ₁ := by
    intro L
    induction L with
    | nil => exact ⟨[], [], [], .nil, Ctx.Closed.nil, fun _ h => by simp at h⟩
    | cons κ L ih =>
        obtain ⟨Γ, γ₁, γ₂, hγ, hΓ, hcov⟩ := ih
        by_cases h : κ ∉ Δ ∧ ∃ κ₂, C.ρ κ κ₂
        · obtain ⟨hκ, κ₂, hb⟩ := h
          obtain ⟨B, l₁, l₂⟩ := hC.typed hb
          refine ⟨Typ.chan B :: Γ, Term.chan κ :: γ₁, Term.chan κ₂ :: γ₂, .cons hb l₁ l₂ hγ,
            Ctx.Closed.cons (.chan (hcl l₁ hκ)) hΓ, fun κ₁ hκ₁ κ₂' hb' hn => ?_⟩
          rcases List.mem_cons.mp hκ₁ with rfl | hκ₁
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hcov κ₁ hκ₁ κ₂' hb' hn)
        · refine ⟨Γ, γ₁, γ₂, hγ, hΓ, fun κ₁ hκ₁ κ₂' hb' hn => ?_⟩
          rcases List.mem_cons.mp hκ₁ with rfl | hκ₁
          · exact absurd ⟨hn, κ₂', hb'⟩ h
          · exact hcov κ₁ hκ₁ κ₂' hb' hn
  obtain ⟨Γ, γ₁, γ₂, hγ, hΓ, hcov⟩ := key C.Δ₁.keys
  refine ⟨Γ, γ₁, γ₂, hγ, hΓ, fun κ₁ κ₂ hb hn => hcov κ₁ ?_ κ₂ hb hn⟩
  exact AList.mem_keys.mp (hC.mem hb).1

/-- Substituting the partners of the abstracted channels gives the renaming. -/
lemma _root_.ChanRen.Renames.subs_absChans {ρ : ChanRen} {γ₁ γ₂ : List Term}
    (H : ∀ ⦃κ₁ κ₂ : Chan⦄, ρ κ₁ κ₂ →
      (Term.chan κ₁ ∈ γ₁ → γ₂[γ₁.idxOf (Term.chan κ₁)]? = some (Term.chan κ₂)) ∧
      (Term.chan κ₁ ∉ γ₁ → κ₁ = κ₂)) {s t : Term} : ρ.Renames s t →
    ∀ {k}, s.ClosedAt k → (s.absChans γ₁ k).subs γ₂ k = t := by
  intro h
  induction h with
  | @chan κ₁ κ₂ hb =>
      intro k _
      by_cases hm : Term.chan κ₁ ∈ γ₁
      · rw [Term.absChans, ite_eq_left hm]
        exact Term.subs_var_add ((H hb).1 hm)
      · rw [Term.absChans, ite_eq_right hm, (H hb).2 hm]; rfl
  | _ => intro k C; simp_all [Term.ClosedAt, Term.subs, Term.absChans]

/-- The term with channels abstracted is typed in the context of their types. -/
lemma _root_.ChanRen.Renames.absChans_typed {ρ : ChanRen} {Δ Δ₁ : ChanCtx} {Γ : Ctx}
    {γ₁ : List Term}
    (H : ∀ ⦃κ₁ κ₂ : Chan⦄ ⦃B : Typ⦄, ρ κ₁ κ₂ → Δ₁.lookup κ₁ = some B →
      (Term.chan κ₁ ∈ γ₁ → Γ[γ₁.idxOf (Term.chan κ₁)]? = some (Typ.chan B)) ∧
      (Term.chan κ₁ ∉ γ₁ → Δ.lookup κ₁ = some B)) {s t : Term} : ρ.Renames s t →
    ∀ {Γ' A}, (Γ' ⊢[Δ₁] s ⦂ A) → (Γ' ++ Γ ⊢[Δ] s.absChans γ₁ Γ'.length ⦂ A) := by
  intro h
  induction h with
  | @chan κ₁ κ₂ hb =>
      intro Γ' A T
      cases T with | chan hl =>
      by_cases hm : Term.chan κ₁ ∈ γ₁
      · rw [Term.absChans, ite_eq_left hm]
        refine .var ?_
        rw [List.getElem?_append_right (by omega)]
        simpa using (H hb hl).1 hm
      · rw [Term.absChans, ite_eq_right hm]
        exact .chan ((H hb hl).2 hm)
  | var =>
      intro Γ' A T
      cases T with | var hx =>
      refine .var ?_
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).1]
      exact hx
  | lam _ ih =>
      intro Γ' A T
      cases T with | lam W T => exact .lam W (ih (Γ' := _ :: Γ') T)
  | fix _ ih =>
      intro Γ' A T
      cases T with | fix W T => exact .fix W (ih (Γ' := _ :: Γ') T)
  | case _ _ _ ih₁ ih₂ ih₃ =>
      intro Γ' A T
      cases T with
      | case W₁ W₂ T₁ T₂ T₃ =>
          exact .case W₁ W₂ (ih₁ T₁) (ih₂ (Γ' := _ :: Γ') T₂) (ih₃ (Γ' := _ :: Γ') T₃)
  | recur _ _ ih₁ ih₂ =>
      intro Γ' A T
      cases T with
      | recur W₁ W₂ T₁ T₂ => exact .recur W₁ W₂ (ih₁ (Γ' := _ :: Γ') T₁) (ih₂ T₂)
  | _ =>
      intro Γ' A T
      cases T
      simp only [Term.absChans]
      constructor <;> first | assumption | (apply_assumption; assumption)

/-- A closed term and its renaming are two instances of one term typed with `Δ`: the
term with every channel `Δ` lacks abstracted. -/
theorem Chans.ValRel.of_renames {C : Chans} {Δ : ChanCtx} (hC : C.Wf) (hΔ : C.Over Δ)
    (hcl : Δ.ClosedOver C.Δ₁) {A v₁ v₂} : ⊢[C.Δ₁] v₁ ⦂ A → C.ρ.Renames v₁ v₂ →
    C.ValRel A v₁ v₂ := by
  intro T R
  obtain ⟨Γ, γ₁, γ₂, hγ, hΓ, hcov⟩ := hC.enum hcl
  have hin : ∀ ⦃κ₁ κ₂ : Chan⦄, C.ρ κ₁ κ₂ → Term.chan κ₁ ∉ γ₁ → κ₁ ∈ Δ :=
    fun κ₁ κ₂ hb hm => by_contra fun hn => hm (hcov hb hn)
  refine ⟨Δ, Γ, v₁.absChans γ₁ 0, γ₁, γ₂, hΔ, hΓ, hγ, ?_, (Term.subs_absChans T.closedAt).symm,
    (R.subs_absChans ?_ T.closedAt).symm⟩
  · refine R.absChans_typed (Γ' := []) (fun κ₁ κ₂ B hb hl => ⟨fun hm => ?_, fun hm => ?_⟩) T
    · obtain ⟨κ₂', B', -, hΓi, -, l₁⟩ := hγ.get (List.getElem?_idxOf hm)
      obtain rfl : B' = B := Option.some.inj (l₁.symm.trans hl)
      exact hΓi
    · rw [← AList.lookup_eq_of_le_mem hΔ.le₁ (hin hb hm)]
      exact hl
  · refine fun κ₁ κ₂ hb => ⟨fun hm => ?_, fun hm => ?_⟩
    · obtain ⟨κ₂', B', hγi, -, hb', -⟩ := hγ.get (List.getElem?_idxOf hm)
      obtain rfl : κ₂' = κ₂ := hC.func hb' hb
      exact hγi
    · exact hC.func (hΔ.bij κ₁ (hin hb hm)) hb

/-- Two events on related channels whose values are renamings of each other are related. -/
theorem Chans.EventRel.of_renames {C : Chans} {Δ : ChanCtx} (hC : C.Wf) (hΔ : C.Over Δ)
    (hcl : Δ.ClosedOver C.Δ₁) {e₁ e₂ : Event} : ⊢[C.Δ₁] e₁ ⦂Event → ⊢[C.Δ₂] e₂ ⦂Event →
    C.ρ e₁.chan e₂.chan → C.ρ.Renames e₁.val e₂.val → Chans.EventRel C e₁ e₂ := by
  intro h₁ h₂ hb R
  have ⟨A, l₁, T⟩ := h₁
  obtain ⟨A', l₁', l₂⟩ := hC.typed hb
  obtain rfl : A' = A := Option.some.inj (l₁'.symm.trans l₁)
  exact ⟨h₁, h₂, hb, A', l₁, l₂, .of_renames hC hΔ hcl T R⟩

end Equality
