import Rizzo.Deterministic

/-!
A frame property of the machine: evaluating (`Eval.ren`) or advancing
(`Adv.ren`) in a corresponding environment gives the same result up to a
renaming of locations and channels (`Term.Ren`). Allocation happens at the
first free location, so the renamings grow in lockstep (`Grows`, `GrowsC`)
and a one-to-one renaming stays one. At a value type the two values are equal.
-/

open Term

/-- A relation between the locations of two machines. -/
abbrev LocRel : Type := Loc → Loc → Prop

/-- A relation between the channels of two machines, left to right; the logical
relation asks it to be a renaming: one to one and typed (`Equality.Chans.Wf`). -/
abbrev ChanRen := Chan → Chan → Prop

/-- Inclusion of renamings. -/
def ChanRen.Le (ρ ρ' : ChanRen) : Prop := ∀ ⦃κ₁ κ₂ : Chan⦄, ρ κ₁ κ₂ → ρ' κ₁ κ₂

lemma ChanRen.Le.refl (ρ : ChanRen) : ρ.Le ρ := fun _ _ h => h

lemma ChanRen.Le.trans {ρ ρ' ρ'' : ChanRen} : ρ.Le ρ' → ρ'.Le ρ'' → ρ.Le ρ'' :=
  fun h h' _ _ hb => h' (h hb)

/-- The renaming seen from the right machine. -/
def ChanRen.swap (ρ : ChanRen) : ChanRen := fun κ₂ κ₁ => ρ κ₁ κ₂

/-- The identity on the channels of `Δ`. -/
def ChanRen.id (Δ : ChanCtx) : ChanRen := fun κ₁ κ₂ => κ₁ = κ₂ ∧ κ₁ ∈ Δ

/-- The composite of two renamings through a middle machine. -/
def ChanRen.comp (ρ ρ' : ChanRen) : ChanRen := fun κ₁ κ₃ => ∃ κ₂, ρ κ₁ κ₂ ∧ ρ' κ₂ κ₃

lemma ChanRen.Le.comp {ρ₁ ρ₁' ρ₂ ρ₂' : ChanRen} (h₁ : ρ₁.Le ρ₁') (h₂ : ρ₂.Le ρ₂') :
    (ρ₁.comp ρ₂).Le (ρ₁'.comp ρ₂') :=
  fun _ _ ⟨κ, a, b⟩ => ⟨κ, h₁ a, h₂ b⟩

/-- **Two terms equal up to a renaming** of locations by `φ` and channels by `ρ`. -/
inductive Term.Ren (φ : LocRel) (ρ : ChanRen) : Term → Term → Prop
  | unit : Ren φ ρ unit unit
  | pair {s₁ s₂ t₁ t₂ : Term} : Ren φ ρ s₁ s₂ → Ren φ ρ t₁ t₂ → Ren φ ρ (pair s₁ t₁) (pair s₂ t₂)
  | in1 {t₁ t₂ : Term} : Ren φ ρ t₁ t₂ → Ren φ ρ (in1 t₁) (in1 t₂)
  | in2 {t₁ t₂ : Term} : Ren φ ρ t₁ t₂ → Ren φ ρ (in2 t₁) (in2 t₂)
  | lam {t₁ t₂ : Term} : Ren φ ρ t₁ t₂ → Ren φ ρ (lam t₁) (lam t₂)
  | app {s₁ s₂ t₁ t₂ : Term} : Ren φ ρ s₁ s₂ → Ren φ ρ t₁ t₂ → Ren φ ρ (app s₁ t₁) (app s₂ t₂)
  | case {t₁ t₂ a₁ a₂ b₁ b₂ : Term} : Ren φ ρ t₁ t₂ → Ren φ ρ a₁ a₂ → Ren φ ρ b₁ b₂ →
      Ren φ ρ (case t₁ a₁ b₁) (case t₂ a₂ b₂)
  | pr1 {t₁ t₂ : Term} : Ren φ ρ t₁ t₂ → Ren φ ρ (pr1 t₁) (pr1 t₂)
  | pr2 {t₁ t₂ : Term} : Ren φ ρ t₁ t₂ → Ren φ ρ (pr2 t₁) (pr2 t₂)
  | var {x : Nat} : Ren φ ρ (var x) (var x)
  | delay {t₁ t₂ : Term} : Ren φ ρ t₁ t₂ → Ren φ ρ (delay t₁) (delay t₂)
  | never : Ren φ ρ never never
  | wait {t₁ t₂ : Term} : Ren φ ρ t₁ t₂ → Ren φ ρ (wait t₁) (wait t₂)
  | newchan {A : Typ} : Ren φ ρ (newchan A) (newchan A)
  | chan {κ₁ κ₂ : Chan} : ρ κ₁ κ₂ → Ren φ ρ (chan κ₁) (chan κ₂)
  | select {s₁ s₂ t₁ t₂ : Term} : Ren φ ρ s₁ s₂ → Ren φ ρ t₁ t₂ →
      Ren φ ρ (select s₁ t₁) (select s₂ t₂)
  | appE {s₁ s₂ t₁ t₂ : Term} : Ren φ ρ s₁ s₂ → Ren φ ρ t₁ t₂ → Ren φ ρ (appE s₁ t₁) (appE s₂ t₂)
  | appA {s₁ s₂ t₁ t₂ : Term} : Ren φ ρ s₁ s₂ → Ren φ ρ t₁ t₂ → Ren φ ρ (appA s₁ t₁) (appA s₂ t₂)
  | head {t₁ t₂ : Term} : Ren φ ρ t₁ t₂ → Ren φ ρ (head t₁) (head t₂)
  | tail {t₁ t₂ : Term} : Ren φ ρ t₁ t₂ → Ren φ ρ (tail t₁) (tail t₂)
  | sig {A : Typ} {s₁ s₂ t₁ t₂ : Term} : Ren φ ρ s₁ s₂ → Ren φ ρ t₁ t₂ →
      Ren φ ρ (sig A s₁ t₁) (sig A s₂ t₂)
  | cons {A : Typ} {t₁ t₂ : Term} : Ren φ ρ t₁ t₂ → Ren φ ρ (cons A t₁) (cons A t₂)
  | recur {F B : Typ} {s₁ s₂ t₁ t₂ : Term} : Ren φ ρ s₁ s₂ → Ren φ ρ t₁ t₂ →
      Ren φ ρ (recur F B s₁ t₁) (recur F B s₂ t₂)
  | loc {l₁ l₂ : Loc} : φ l₁ l₂ → Ren φ ρ (loc l₁) (loc l₂)
  | watch {t₁ t₂ : Term} : Ren φ ρ t₁ t₂ → Ren φ ρ (watch t₁) (watch t₂)
  | fix {t₁ t₂ : Term} : Ren φ ρ t₁ t₂ → Ren φ ρ (fix t₁) (fix t₂)

namespace Term.Ren

variable {φ φ' : LocRel} {ρ ρ' : ChanRen}

/-- A renaming holds under larger relations. -/
lemma mono (hφ : φ ≤ φ') (hρ : ρ ≤ ρ') {t₁ t₂ : Term}
    (h : Ren φ ρ t₁ t₂) : Ren φ' ρ' t₁ t₂ := by
  induction h with
  | loc h => exact .loc (hφ _ _ h)
  | chan h => exact .chan (hρ _ _ h)
  | _ => constructor <;> assumption

/-- The renaming read from the other side. -/
lemma swap {t₁ t₂ : Term} (h : Ren φ ρ t₁ t₂) : Ren (flip φ) (flip ρ) t₂ t₁ := by
  induction h with
  | loc h => exact .loc h
  | chan h => exact .chan h
  | _ => constructor <;> assumption

/-- Substitution respects the renaming. -/
lemma subs {t₁ t₂ : Term} (h : Ren φ ρ t₁ t₂) :
    ∀ {γ₁ γ₂ : List Term} {m : Nat}, List.Forall₂ (Ren φ ρ) γ₁ γ₂ →
      Ren φ ρ (t₁.subs γ₁ m) (t₂.subs γ₂ m) := by
  induction h with
  | @var x =>
      intro γ₁ γ₂ m hγ
      have hl := hγ.length_eq
      simp only [Term.subs]
      by_cases h₁ : x < m
      · simp only [h₁, dite_true]; exact .var
      · by_cases h₂ : x - m < γ₁.length
        · have h₂' : x - m < γ₂.length := hl ▸ h₂
          simp only [h₁, h₂, h₂', dite_false, dite_true]
          exact hγ.get h₂ h₂'
        · have h₂' : ¬ x - m < γ₂.length := hl ▸ h₂
          simp only [h₁, h₂, h₂', dite_false]
          exact .var
  | _ =>
      intro γ₁ γ₂ m hγ
      simp only [Term.subs]
      constructor <;> first | assumption | (apply_assumption; assumption)

lemma sub {t₁ t₂ u₁ u₂ : Term} (h : Ren φ ρ t₁ t₂) (hu : Ren φ ρ u₁ u₂) :
    Ren φ ρ (t₁.sub u₁) (t₂.sub u₂) :=
  h.subs (.cons hu .nil)

/-- A term equal up to the renaming to a machine value is one. -/
lemma isMValue {t₁ t₂ : Term} (h : Ren φ ρ t₁ t₂) (V : IsMValue t₁) : IsMValue t₂ := by
  induction V generalizing t₂ with
  | unit => cases h; exact .unit
  | loc => cases h; exact .loc
  | chan => cases h; exact .chan
  | lam => cases h; exact .lam
  | in1 _ ih => cases h with | in1 h => exact .in1 (ih h)
  | in2 _ ih => cases h with | in2 h => exact .in2 (ih h)
  | pair _ _ ih₁ ih₂ => cases h with | pair h₁ h₂ => exact .pair (ih₁ h₁) (ih₂ h₂)
  | wait => cases h with | wait h => cases h; exact .wait
  | appE _ _ ih₁ ih₂ => cases h with | appE h₁ h₂ => exact .appE (ih₁ h₁) (ih₂ h₂)
  | delay => cases h; exact .delay
  | never => cases h; exact .never
  | tail => cases h with | tail h => cases h; exact .tail
  | select _ _ ih₁ ih₂ => cases h with | select h₁ h₂ => exact .select (ih₁ h₁) (ih₂ h₂)
  | cons _ ih => cases h with | cons h => exact .cons (ih h)
  | watch => cases h with | watch h => cases h; exact .watch

/-! Inversion at the shapes of machine values. -/

lemma lam_inv {s : Term} {w : MVal} (h : Ren φ ρ (Term.lam s) w.val) :
    ∃ s', w = MVal.lam s' ∧ Ren φ ρ s s' := by
  obtain ⟨w, V⟩ := w
  cases h with | lam h => exact ⟨_, rfl, h⟩

lemma delay_inv {s : Term} {w : MVal} (h : Ren φ ρ (Term.delay s) w.val) :
    ∃ s', w = MVal.delay s' ∧ Ren φ ρ s s' := by
  obtain ⟨w, V⟩ := w
  cases h with | delay h => exact ⟨_, rfl, h⟩

lemma loc_inv {l : Loc} {w : MVal} (h : Ren φ ρ (Term.loc l) w.val) :
    ∃ l', w = MVal.loc l' ∧ φ l l' := by
  obtain ⟨w, V⟩ := w
  cases h with | loc h => exact ⟨_, rfl, h⟩

lemma chan_inv {κ : Chan} {w : MVal} (h : Ren φ ρ (Term.chan κ) w.val) :
    ∃ κ', w = MVal.chan κ' ∧ ρ κ κ' := by
  obtain ⟨w, V⟩ := w
  cases h with | chan h => exact ⟨_, rfl, h⟩

lemma in1_inv {s : Term} {w : MVal} (h : Ren φ ρ (Term.in1 s) w.val) :
    ∃ u : MVal, w = MVal.in1 u ∧ Ren φ ρ s u.val := by
  obtain ⟨w, V⟩ := w
  cases h with | in1 h => cases V with | in1 V => exact ⟨⟨_, V⟩, rfl, h⟩

lemma in2_inv {s : Term} {w : MVal} (h : Ren φ ρ (Term.in2 s) w.val) :
    ∃ u : MVal, w = MVal.in2 u ∧ Ren φ ρ s u.val := by
  obtain ⟨w, V⟩ := w
  cases h with | in2 h => cases V with | in2 V => exact ⟨⟨_, V⟩, rfl, h⟩

lemma pair_inv {a b : Term} {w : MVal} (h : Ren φ ρ (Term.pair a b) w.val) :
    ∃ a' b' : MVal, w = MVal.pair a' b' ∧ Ren φ ρ a a'.val ∧ Ren φ ρ b b'.val := by
  obtain ⟨w, V⟩ := w
  cases h with | pair h₁ h₂ => cases V with | pair V₁ V₂ => exact ⟨⟨_, V₁⟩, ⟨_, V₂⟩, rfl, h₁, h₂⟩

lemma cons_inv {A : Typ} {s : Term} {w : MVal} (h : Ren φ ρ (Term.cons A s) w.val) :
    ∃ u : MVal, w = MVal.cons A u ∧ Ren φ ρ s u.val := by
  obtain ⟨w, V⟩ := w
  cases h with | cons h => cases V with | cons V => exact ⟨⟨_, V⟩, rfl, h⟩

lemma appE_inv {a b : Term} {w : MVal} (h : Ren φ ρ (Term.appE a b) w.val) :
    ∃ a' b' : MVal, w = MVal.appE a' b' ∧ Ren φ ρ a a'.val ∧ Ren φ ρ b b'.val := by
  obtain ⟨w, V⟩ := w
  cases h with | appE h₁ h₂ => cases V with | appE V₁ V₂ => exact ⟨⟨_, V₁⟩, ⟨_, V₂⟩, rfl, h₁, h₂⟩

lemma select_inv {a b : Term} {w : MVal} (h : Ren φ ρ (Term.select a b) w.val) :
    ∃ a' b' : MVal, w = MVal.select a' b' ∧ Ren φ ρ a a'.val ∧ Ren φ ρ b b'.val := by
  obtain ⟨w, V⟩ := w
  cases h with | select h₁ h₂ => cases V with | select V₁ V₂ => exact ⟨⟨_, V₁⟩, ⟨_, V₂⟩, rfl, h₁, h₂⟩

lemma wait_inv {κ : Chan} {w : MVal} (h : Ren φ ρ (Term.wait (Term.chan κ)) w.val) :
    ∃ κ', w = MVal.wait κ' ∧ ρ κ κ' := by
  obtain ⟨w, V⟩ := w
  cases h with | wait h => cases h with | chan h => exact ⟨_, rfl, h⟩

lemma watch_inv {l : Loc} {w : MVal} (h : Ren φ ρ (Term.watch (Term.loc l)) w.val) :
    ∃ l', w = MVal.watch l' ∧ φ l l' := by
  obtain ⟨w, V⟩ := w
  cases h with | watch h => cases h with | loc h => exact ⟨_, rfl, h⟩

lemma tail_inv {l : Loc} {w : MVal} (h : Ren φ ρ (Term.tail (Term.loc l)) w.val) :
    ∃ l', w = MVal.tail l' ∧ φ l l' := by
  obtain ⟨w, V⟩ := w
  cases h with | tail h => cases h with | loc h => exact ⟨_, rfl, h⟩

/-- The renaming preserves `isSome`. -/
lemma isSome {t₁ t₂ : Term} (h : Ren φ ρ t₁ t₂) : t₁.isSome = t₂.isSome := by
  cases h <;> rfl

end Term.Ren

------------------------------------------
-- Terms that mention no location       --
------------------------------------------

/-- A term that mentions no location and no channel. -/
def Term.LocFree : Term → Prop
  | loc _ | chan _ => False
  | unit | var _ | never | newchan _ => True
  | pair s t | app s t | select s t | appE s t | appA s t | sig _ s t | recur _ _ s t =>
      s.LocFree ∧ t.LocFree
  | in1 t | in2 t | lam t | pr1 t | pr2 t | delay t | wait t | head t | tail t | cons _ t
  | watch t | fix t => t.LocFree
  | case t a b => t.LocFree ∧ a.LocFree ∧ b.LocFree

/-- A location- and channel-free term is related to itself by any renaming. -/
lemma Term.Ren.refl_of_locFree {φ : LocRel} {ρ : ChanRen} {t : Term} (h : t.LocFree) :
    Term.Ren φ ρ t t := by
  induction t with
  | loc | chan => exact absurd h id
  | unit => exact .unit
  | var => exact .var
  | never => exact .never
  | newchan => exact .newchan
  | case _ _ _ ih ih₁ ih₂ => exact .case (ih h.1) (ih₁ h.2.1) (ih₂ h.2.2)
  | pair _ _ ih₁ ih₂ | app _ _ ih₁ ih₂ | select _ _ ih₁ ih₂ | appE _ _ ih₁ ih₂
  | appA _ _ ih₁ ih₂ | sig _ _ _ ih₁ ih₂ | recur _ _ _ _ ih₁ ih₂ =>
      constructor
      · exact ih₁ h.1
      · exact ih₂ h.2
  | _ => constructor; apply_assumption; exact h

lemma Term.LocFree.nlam {t : Term} (h : t.LocFree) : ∀ n, (Term.nlam n t).LocFree
  | 0 => h
  | n + 1 => Term.LocFree.nlam h n

lemma Term.LocFree.apps : ∀ {as : List Term} {f : Term}, f.LocFree → (∀ a ∈ as, a.LocFree) →
    (Term.apps f as).LocFree
  | [], _, hf, _ => hf
  | a :: as, f, hf, has =>
      Term.LocFree.apps (as := as) (f := f.app a) ⟨hf, has a (by simp)⟩
        fun b hb => has b (by simp [hb])

lemma Term.LocFree.vars {m : Nat} {g : Nat → Nat} : ∀ a ∈ (List.range m).map (fun i => Term.var (g i)),
    a.LocFree := by
  intro a ha
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
  trivial

/-- `fmap` mentions no location and no channel. -/
lemma Term.fmap_locFree : ∀ {A : Typ} {Ss Cs : List Typ}, (Term.fmap A Ss Cs).LocFree := by
  intro A
  induction A with
  | var i =>
      intro Ss Cs
      rw [Term.fmap_var]
      refine Term.LocFree.nlam ?_ _
      simp only [Term.LocFree]
      split <;> trivial
  | unit | delayA | delayE | chan =>
      intro Ss Cs
      simp only [Term.fmap_unit, Term.fmap_delayA, Term.fmap_delayE, Term.fmap_chan]
      exact Term.LocFree.nlam (t := Term.lam x₀) trivial _
  | prod A₁ A₂ ih₁ ih₂ =>
      intro Ss Cs
      by_cases hcl : (A₁ ⨂ A₂).Closed
      · rw [Term.fmap_closed hcl]; exact Term.LocFree.nlam (t := Term.lam x₀) trivial _
      rw [Term.fmap_prod hcl]
      refine Term.LocFree.nlam ?_ _
      simp only [Term.LocFree]
      exact ⟨⟨Term.LocFree.apps ih₁ Term.LocFree.vars, trivial⟩,
        ⟨Term.LocFree.apps ih₂ Term.LocFree.vars, trivial⟩⟩
  | sum A₁ A₂ ih₁ ih₂ =>
      intro Ss Cs
      by_cases hcl : (A₁ ⨁ A₂).Closed
      · rw [Term.fmap_closed hcl]; exact Term.LocFree.nlam (t := Term.lam x₀) trivial _
      rw [Term.fmap_sum hcl]
      refine Term.LocFree.nlam ?_ _
      simp only [Term.LocFree]
      exact ⟨trivial, ⟨Term.LocFree.apps ih₁ Term.LocFree.vars, trivial⟩,
        ⟨Term.LocFree.apps ih₂ Term.LocFree.vars, trivial⟩⟩
  | arr A₁ A₂ _ ih₂ =>
      intro Ss Cs
      by_cases hcl : (A₁ ⟶ A₂).Closed
      · rw [Term.fmap_closed hcl]; exact Term.LocFree.nlam (t := Term.lam x₀) trivial _
      rw [Term.fmap_arr hcl]
      refine Term.LocFree.nlam ?_ _
      simp only [Term.LocFree]
      exact ⟨Term.LocFree.apps ih₂ Term.LocFree.vars, trivial, trivial⟩
  | sig A ih =>
      intro Ss Cs
      by_cases hcl : (Typ.sig A).Closed
      · rw [Term.fmap_closed hcl]; exact Term.LocFree.nlam (t := Term.lam x₀) trivial _
      rw [Term.fmap_sig hcl]
      refine Term.LocFree.nlam ?_ _
      refine ⟨⟨?_, Term.LocFree.apps ih Term.LocFree.vars⟩, trivial⟩
      simp [Term.smap, Term.LocFree]
  | mu A ih =>
      intro Ss Cs
      by_cases hcl : (μ A).Closed
      · rw [Term.fmap_closed hcl]; exact Term.LocFree.nlam (t := Term.lam x₀) trivial _
      rw [Term.fmap_mu hcl]
      refine Term.LocFree.nlam ?_ _
      simp only [Term.LocFree]
      refine ⟨⟨Term.LocFree.apps ih ?_, trivial⟩, trivial⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact trivial
      · exact Term.LocFree.vars a ha

------------------------------------------
-- Heaps equal up to a renaming         --
------------------------------------------

/-- Two signals of the same type and flag, heads and stored tails renamed. -/
def Sig.Ren (φ : LocRel) (ρ : ChanRen) (s₁ s₂ : Sig) : Prop :=
  s₁.type = s₂.type ∧ s₁.ticked = s₂.ticked ∧ Term.Ren φ ρ s₁.head.val s₂.head.val ∧
    Term.Ren φ ρ s₁.tail.val s₂.tail.val

lemma Sig.Ren.mono {φ φ' : LocRel} {ρ ρ' : ChanRen} (hφ : φ ≤ φ') (hρ : ρ ≤ ρ') {s₁ s₂ : Sig} (h : Sig.Ren φ ρ s₁ s₂) : Sig.Ren φ' ρ' s₁ s₂ :=
  ⟨h.1, h.2.1, h.2.2.1.mono hφ hρ, h.2.2.2.mono hφ hρ⟩

/-- **Two environments corresponding under a renaming**: related signals in the
first's now heap have related contents, and `φ` relates only locations of the
two stores (so fresh allocations are new to `φ`). -/
structure HeapRen (φ : LocRel) (ρ : ChanRen) (E F : Env) : Prop where
  look : ∀ ⦃l₁ l₂ : Loc⦄ ⦃s₁ : Sig⦄, φ l₁ l₂ → E.now.lookup l₁ = some s₁ →
    ∃ s₂, F.now.lookup l₂ = some s₂ ∧ Sig.Ren φ ρ s₁ s₂
  dom : ∀ ⦃l₁ l₂ : Loc⦄, φ l₁ l₂ → l₁ ∈ E.store
  rng : ∀ ⦃l₁ l₂ : Loc⦄, φ l₁ l₂ → l₂ ∈ F.store

/-- `HeapRen` ignores the channel contexts and is monotone in `ρ`. -/
lemma HeapRen.mono_chan {φ : LocRel} {ρ ρ' : ChanRen} {σ τ : Store} {Δ Θ Δ' Θ' : ChanCtx}
    (hρ : ρ ≤ ρ') (h : HeapRen φ ρ (σ ⧸ Δ) (τ ⧸ Θ)) : HeapRen φ ρ' (σ ⧸ Δ') (τ ⧸ Θ') :=
  ⟨fun _ _ _ hr hl => (h.look hr hl).imp fun _ ⟨l, r⟩ => ⟨l, r.mono le_rfl hρ⟩,
    h.dom, h.rng⟩

------------------------------------------
-- Allocation in lockstep               --
------------------------------------------

/-- A key of entries put on top of an association list is not in the list. -/
lemma AList.not_mem_of_entries_append {α} [DecidableEq α] {β : α → Type} {xs ys : AList β}
    {new : List (Sigma β)} (h : ys.entries = new ++ xs.entries) {k : α} (hk : k ∈ new.keys) :
    k ∉ xs := by
  have hnd : (new ++ xs.entries).NodupKeys := h ▸ ys.nodupKeys
  unfold List.NodupKeys at hnd
  rw [List.keys_append, List.nodup_append] at hnd
  exact fun hx => hnd.2.2 k hk k hx rfl

/-- The keys of an association list with entries put on top. -/
lemma AList.mem_iff_of_entries_append {α} [DecidableEq α] {β : α → Type} {xs ys : AList β}
    {new : List (Sigma β)} (h : ys.entries = new ++ xs.entries) {k : α} :
    k ∈ ys ↔ k ∈ new.keys ∨ k ∈ xs := by
  show k ∈ ys.entries.keys ↔ k ∈ new.keys ∨ k ∈ xs.entries.keys
  rw [h, List.keys_append, List.mem_append]

/-- **Two stores that allocate in lockstep**: both now heaps grow by paired new
signals, earlier heaps unchanged, and `φ'` is `φ` plus those pairs. -/
def Grows (φ φ' : LocRel) (σ σ' τ τ' : Store) : Prop :=
  ∃ ps : List ((Σ _ : Loc, Sig) × (Σ _ : Loc, Sig)),
    σ'.now.entries = ps.map Prod.fst ++ σ.now.entries ∧
    τ'.now.entries = ps.map Prod.snd ++ τ.now.entries ∧
    σ'.earlier = σ.earlier ∧ τ'.earlier = τ.earlier ∧
    ∀ l₁ l₂, φ' l₁ l₂ ↔ φ l₁ l₂ ∨ ∃ p ∈ ps, p.1.1 = l₁ ∧ p.2.1 = l₂

/-- **Two channel contexts that allocate in lockstep**, pairs of the same type. -/
def GrowsC (ρ ρ' : ChanRen) (Δ Δ' Θ Θ' : ChanCtx) : Prop :=
  ∃ cs : List (Chan × Chan × Typ),
    Δ'.entries = cs.map (fun c => ⟨c.1, c.2.2⟩) ++ Δ.entries ∧
    Θ'.entries = cs.map (fun c => ⟨c.2.1, c.2.2⟩) ++ Θ.entries ∧
    ∀ κ₁ κ₂, ρ' κ₁ κ₂ ↔ ρ κ₁ κ₂ ∨ ∃ A, (κ₁, κ₂, A) ∈ cs

namespace Grows

variable {φ φ' φ'' : LocRel} {σ σ' σ'' τ τ' τ'' : Store} {l l₁ l₂ : Loc}

lemma refl (φ : LocRel) (σ τ : Store) : Grows φ φ σ σ τ τ :=
  ⟨[], rfl, rfl, rfl, rfl, fun _ _ => by simp⟩

lemma trans : Grows φ φ' σ σ' τ τ' → Grows φ' φ'' σ' σ'' τ' τ'' → Grows φ φ'' σ σ'' τ τ'' := by
  rintro ⟨ps, h₁, h₂, h₃, h₄, h⟩ ⟨ps', h₁', h₂', h₃', h₄', h'⟩
  refine ⟨ps' ++ ps, by simp [h₁', h₁], by simp [h₂', h₂], h₃'.trans h₃, h₄'.trans h₄,
    fun l₁ l₂ => ?_⟩
  rw [h', h, or_assoc]
  simp only [List.mem_append, or_and_right, exists_or, or_comm]

/-- Allocating a signal on each side. -/
lemma insert {s₁ s₂ : Sig} :
    Grows φ (fun a b => φ a b ∨ (a = σ.alloc ∧ b = τ.alloc)) σ (σ.insert σ.alloc s₁ σ.alloc_fresh)
      τ (τ.insert τ.alloc s₂ τ.alloc_fresh) :=
  ⟨[(⟨σ.alloc, s₁⟩, ⟨τ.alloc, s₂⟩)], rfl, rfl, rfl, rfl, fun _ _ => by simp [eq_comm]⟩

lemma le : Grows φ φ' σ σ' τ τ' → φ ≤ φ' :=
  fun ⟨_, _, _, _, _, h⟩ l₁ l₂ hr => (h l₁ l₂).mpr (.inl hr)

lemma now_le₁ : Grows φ φ' σ σ' τ τ' → σ.now.le σ'.now :=
  fun ⟨_, h₁, _⟩ => by
    show σ.now.entries.Sublist σ'.now.entries
    rw [h₁]; exact List.sublist_append_right _ _

lemma now₂ : Grows φ φ' σ σ' τ τ' → l ∈ τ'.now → l ∈ τ → l ∈ τ.now := by
  rintro ⟨_, _, _, _, h₄, _⟩ hl (hm | hm)
  · exact hm
  · exact absurd (h₄ ▸ hm) (τ'.disjoint _ hl)

/-- A pair added by `Grows` is of two new signals of the now heaps. -/
lemma new : Grows φ φ' σ σ' τ τ' → φ' l₁ l₂ →
    φ l₁ l₂ ∨ (l₁ ∉ σ ∧ l₁ ∈ σ'.now ∧ l₂ ∉ τ ∧ l₂ ∈ τ'.now) := by
  rintro ⟨ps, h₁, h₂, h₃, h₄, h⟩ hr
  rcases (h l₁ l₂).mp hr with hr | ⟨p, hp, rfl, rfl⟩
  · exact .inl hr
  have k₁ : p.1.1 ∈ (ps.map Prod.fst).keys := by
    simp only [List.keys, List.map_map, List.mem_map]; exact ⟨p, hp, rfl⟩
  have k₂ : p.2.1 ∈ (ps.map Prod.snd).keys := by
    simp only [List.keys, List.map_map, List.mem_map]; exact ⟨p, hp, rfl⟩
  have m₁ : p.1.1 ∈ σ'.now := (AList.mem_iff_of_entries_append h₁).mpr (.inl k₁)
  have m₂ : p.2.1 ∈ τ'.now := (AList.mem_iff_of_entries_append h₂).mpr (.inl k₂)
  refine .inr ⟨?_, m₁, ?_, m₂⟩
  · rintro (hm | hm)
    · exact AList.not_mem_of_entries_append h₁ k₁ hm
    · exact σ'.disjoint _ m₁ (h₃ ▸ hm)
  · rintro (hm | hm)
    · exact AList.not_mem_of_entries_append h₂ k₂ hm
    · exact τ'.disjoint _ m₂ (h₄ ▸ hm)

/-- Now-heap signals on the right related only to now-heap signals on the left:
preserved by `Grows`. -/
lemma back : Grows φ φ' σ σ' τ τ' → (∀ ⦃l₁ l₂⦄, φ l₁ l₂ → l₂ ∈ τ) →
    (∀ ⦃l₁ l₂⦄, φ l₁ l₂ → l₂ ∈ τ.now → l₁ ∈ σ.now) →
    ∀ ⦃l₁ l₂⦄, φ' l₁ l₂ → l₂ ∈ τ'.now → l₁ ∈ σ'.now := by
  intro G rng hb l₁ l₂ hr hl
  rcases G.new hr with hr | ⟨-, m, -, -⟩
  · exact G.now_le₁.mem (hb hr (G.now₂ hl (rng hr)))
  · exact m

end Grows

namespace GrowsC

variable {ρ ρ' ρ'' : ChanRen} {Δ Δ' Δ'' Θ Θ' Θ'' : ChanCtx} {κ κ' κ₁ κ₂ : Chan}

lemma refl (ρ : ChanRen) (Δ Θ : ChanCtx) : GrowsC ρ ρ Δ Δ Θ Θ :=
  ⟨[], rfl, rfl, fun _ _ => by simp⟩

lemma trans : GrowsC ρ ρ' Δ Δ' Θ Θ' → GrowsC ρ' ρ'' Δ' Δ'' Θ' Θ'' → GrowsC ρ ρ'' Δ Δ'' Θ Θ'' := by
  rintro ⟨cs, h₁, h₂, h⟩ ⟨cs', h₁', h₂', h'⟩
  refine ⟨cs' ++ cs, by simp [h₁', h₁], by simp [h₂', h₂], fun κ₁ κ₂ => ?_⟩
  rw [h', h, or_assoc]
  simp only [List.mem_append, exists_or, or_comm]

/-- Allocating a channel of the same type on each side. -/
lemma cons {A : Typ} :
    GrowsC ρ (fun a b => ρ a b ∨ (a = Δ.alloc ∧ b = Θ.alloc)) Δ (Δ.cons Δ.alloc A Δ.alloc_fresh)
      Θ (Θ.cons Θ.alloc A Θ.alloc_fresh) :=
  ⟨[(Δ.alloc, Θ.alloc, A)], rfl, rfl, fun _ _ => by simp [eq_comm]⟩

lemma le : GrowsC ρ ρ' Δ Δ' Θ Θ' → ρ ≤ ρ' :=
  fun ⟨_, _, _, h⟩ κ₁ κ₂ hr => (h κ₁ κ₂).mpr (.inl hr)

lemma mem₁ : GrowsC ρ ρ' Δ Δ' Θ Θ' → κ ∈ Δ → κ ∈ Δ' :=
  fun ⟨_, h₁, _, _⟩ hκ => (AList.mem_iff_of_entries_append h₁).mpr (.inr hκ)

lemma mem₂ : GrowsC ρ ρ' Δ Δ' Θ Θ' → κ ∈ Θ → κ ∈ Θ' :=
  fun ⟨_, _, h₂, _⟩ hκ => (AList.mem_iff_of_entries_append h₂).mpr (.inr hκ)

/-- A pair added by `GrowsC` is of two new channels of the same type. -/
lemma new : GrowsC ρ ρ' Δ Δ' Θ Θ' → ρ' κ₁ κ₂ →
    ρ κ₁ κ₂ ∨ (κ₁ ∉ Δ ∧ κ₂ ∉ Θ ∧ ∃ A, Δ'.lookup κ₁ = some A ∧ Θ'.lookup κ₂ = some A) := by
  rintro ⟨cs, h₁, h₂, h⟩ hr
  rcases (h κ₁ κ₂).mp hr with hr | ⟨A, hc⟩
  · exact .inl hr
  have e₁ : (⟨κ₁, A⟩ : Σ _ : Chan, Typ) ∈ cs.map (fun c => ⟨c.1, c.2.2⟩) :=
    List.mem_map.mpr ⟨_, hc, rfl⟩
  have e₂ : (⟨κ₂, A⟩ : Σ _ : Chan, Typ) ∈ cs.map (fun c => ⟨c.2.1, c.2.2⟩) :=
    List.mem_map.mpr ⟨_, hc, rfl⟩
  refine .inr ⟨AList.not_mem_of_entries_append h₁ (List.mem_keys_of_mem e₁),
    AList.not_mem_of_entries_append h₂ (List.mem_keys_of_mem e₂), A, ?_, ?_⟩
  · exact AList.mem_lookup_iff.mpr (h₁ ▸ List.mem_append_left _ e₁)
  · exact AList.mem_lookup_iff.mpr (h₂ ▸ List.mem_append_left _ e₂)

/-- Channels `κ`, `κ'` paired only with each other stay so after `GrowsC`. -/
lemma fixes : GrowsC ρ ρ' Δ Δ' Θ Θ' → κ ∈ Δ → κ' ∈ Θ →
    (∀ ⦃κ₁ κ₂⦄, ρ κ₁ κ₂ → (κ₁ = κ ↔ κ₂ = κ')) → ∀ ⦃κ₁ κ₂⦄, ρ' κ₁ κ₂ → (κ₁ = κ ↔ κ₂ = κ') := by
  intro G h₁ h₂ hκ κ₁ κ₂ hr
  rcases G.new hr with hr | ⟨n₁, n₂, -⟩
  · exact hκ hr
  · exact ⟨fun e => absurd (e ▸ h₁) n₁, fun e => absurd (e ▸ h₂) n₂⟩

end GrowsC

------------------------------------------
-- Evaluation up to a renaming          --
------------------------------------------

/-- **Evaluation up to a renaming**: a renamed term in a corresponding environment
evaluates to a renamed value, the renamings growing in lockstep. -/
theorem Eval.ren : ∀ {C : Term × Env} {D : MVal × Env}, C ⇓ D →
    ∀ {φ : LocRel} {ρ : ChanRen} {t₂ : Term} {F : Env}, Term.Ren φ ρ C.1 t₂ → HeapRen φ ρ C.2 F →
    ∃ (φ' : LocRel) (ρ' : ChanRen) (w : MVal) (F' : Env),
      Grows φ φ' C.2.store D.2.store F.store F'.store ∧
      GrowsC ρ ρ' C.2.chans D.2.chans F.chans F'.chans ∧
      (t₂, F) ⇓ (w, F') ∧ Term.Ren φ' ρ' D.1.val w.val ∧ HeapRen φ' ρ' D.2 F' := by
  intro C D R
  induction R with
  | value V =>
      intro φ ρ t₂ F hr hh
      exact ⟨φ, ρ, ⟨t₂, hr.isMValue V⟩, F, .refl _ _ _, .refl _ _ _, .value _, hr, hh⟩
  | pair _ _ ih₁ ih₂ | appE _ _ ih₁ ih₂ | select _ _ ih₁ ih₂ =>
      intro φ ρ t₂ F hr hh
      cases hr; rename_i hs ht
      obtain ⟨φ₁, ρ₁, u₂, F₁, G₁, K₁, S₁, ru, hh₁⟩ := ih₁ hs hh
      obtain ⟨φ₂, ρ₂, v₂, F₂, G₂, K₂, S₂, rv, hh₂⟩ := ih₂ (ht.mono G₁.le K₁.le) hh₁
      have ru' := ru.mono G₂.le K₂.le
      exact ⟨φ₂, ρ₂, _, F₂, G₁.trans G₂, K₁.trans K₂, by constructor <;> assumption,
        by constructor <;> assumption, hh₂⟩
  | in1 _ ih | in2 _ ih | cons _ ih =>
      intro φ ρ t₂ F hr hh
      cases hr; rename_i h
      obtain ⟨φ₁, ρ₁, u₂, F₁, G₁, K₁, S₁, ru, hh₁⟩ := ih h hh
      exact ⟨φ₁, ρ₁, _, F₁, G₁, K₁, by constructor <;> assumption, by constructor; assumption, hh₁⟩
  | pr1 _ ih =>
      intro φ ρ t₂ F hr hh
      cases hr with
      | pr1 h =>
        obtain ⟨φ₁, ρ₁, w, F₁, G₁, K₁, S₁, rw, hh₁⟩ := ih h hh
        obtain ⟨a, b, rfl, ra, -⟩ := rw.pair_inv
        exact ⟨φ₁, ρ₁, a, F₁, G₁, K₁, .pr1 S₁, ra, hh₁⟩
  | pr2 _ ih =>
      intro φ ρ t₂ F hr hh
      cases hr with
      | pr2 h =>
        obtain ⟨φ₁, ρ₁, w, F₁, G₁, K₁, S₁, rw, hh₁⟩ := ih h hh
        obtain ⟨a, b, rfl, -, rb⟩ := rw.pair_inv
        exact ⟨φ₁, ρ₁, b, F₁, G₁, K₁, .pr2 S₁, rb, hh₁⟩
  | case1 _ _ ih₁ ih₂ =>
      intro φ ρ t₂ F hr hh
      cases hr with
      | case ht ha hb =>
        obtain ⟨φ₁, ρ₁, w, F₁, G₁, K₁, S₁, rw, hh₁⟩ := ih₁ ht hh
        obtain ⟨u₂, rfl, ru⟩ := rw.in1_inv
        obtain ⟨φ₂, ρ₂, v₂, F₂, G₂, K₂, S₂, rv, hh₂⟩ := ih₂ ((ha.mono G₁.le K₁.le).sub ru) hh₁
        exact ⟨φ₂, ρ₂, v₂, F₂, G₁.trans G₂,
          K₁.trans K₂, .case1 S₁ S₂, rv, hh₂⟩
  | case2 _ _ ih₁ ih₂ =>
      intro φ ρ t₂ F hr hh
      cases hr with
      | case ht ha hb =>
        obtain ⟨φ₁, ρ₁, w, F₁, G₁, K₁, S₁, rw, hh₁⟩ := ih₁ ht hh
        obtain ⟨u₂, rfl, ru⟩ := rw.in2_inv
        obtain ⟨φ₂, ρ₂, v₂, F₂, G₂, K₂, S₂, rv, hh₂⟩ := ih₂ ((hb.mono G₁.le K₁.le).sub ru) hh₁
        exact ⟨φ₂, ρ₂, v₂, F₂, G₁.trans G₂,
          K₁.trans K₂, .case2 S₁ S₂, rv, hh₂⟩
  | app _ _ _ ih₁ ih₂ ih₃ =>
      intro φ ρ t₂ F hr hh
      cases hr with
      | app hs ht =>
        obtain ⟨φ₁, ρ₁, w, F₁, G₁, K₁, S₁, rw, hh₁⟩ := ih₁ hs hh
        obtain ⟨s₂', rfl, rs⟩ := rw.lam_inv
        obtain ⟨φ₂, ρ₂, u₂, F₂, G₂, K₂, S₂, ru, hh₂⟩ := ih₂ (ht.mono G₁.le K₁.le) hh₁
        obtain ⟨φ₃, ρ₃, v₂, F₃, G₃, K₃, S₃, rv, hh₃⟩ := ih₃ ((rs.mono G₂.le K₂.le).sub ru) hh₂
        exact ⟨φ₃, ρ₃, v₂, F₃, (G₁.trans G₂).trans G₃,
          (K₁.trans K₂).trans K₃, .app S₁ S₂ S₃, rv, hh₃⟩
  | wait _ ih =>
      intro φ ρ t₂ F hr hh
      cases hr with
      | wait h =>
        obtain ⟨φ₁, ρ₁, w, F₁, G₁, K₁, S₁, rw, hh₁⟩ := ih h hh
        obtain ⟨κ₂, rfl, rκ⟩ := rw.chan_inv
        exact ⟨φ₁, ρ₁, MVal.wait κ₂, F₁, G₁, K₁, .wait S₁, .wait (.chan rκ), hh₁⟩
  | watch _ ih =>
      intro φ ρ t₂ F hr hh
      cases hr with
      | watch h =>
        obtain ⟨φ₁, ρ₁, w, F₁, G₁, K₁, S₁, rw, hh₁⟩ := ih h hh
        obtain ⟨l₂, rfl, rl⟩ := rw.loc_inv
        exact ⟨φ₁, ρ₁, MVal.watch l₂, F₁, G₁, K₁, .watch S₁, .watch (.loc rl), hh₁⟩
  | tail _ ih =>
      intro φ ρ t₂ F hr hh
      cases hr with
      | tail h =>
        obtain ⟨φ₁, ρ₁, w, F₁, G₁, K₁, S₁, rw, hh₁⟩ := ih h hh
        obtain ⟨l₂, rfl, rl⟩ := rw.loc_inv
        exact ⟨φ₁, ρ₁, MVal.tail l₂, F₁, G₁, K₁, .tail S₁, .tail (.loc rl), hh₁⟩
  | @head t ε l ε' s _ hs ih =>
      intro φ ρ t₂ F hr hh
      cases hr with
      | head h =>
        obtain ⟨φ₁, ρ₁, w, F₁, G₁, K₁, S₁, rw, hh₁⟩ := ih h hh
        obtain ⟨l₂, rfl, rl⟩ := rw.loc_inv
        obtain ⟨s₂, hs₂, rs⟩ := hh₁.look rl (Option.mem_def.mp hs)
        exact ⟨φ₁, ρ₁, s₂.head, F₁, G₁, K₁, .head S₁ (Option.mem_def.mpr hs₂), rs.2.2.1, hh₁⟩
  | @newchan A σ Δ =>
      intro φ ρ t₂ F hr hh
      cases hr
      obtain ⟨σ₂, Δ₂⟩ := F
      exact ⟨φ, fun a b => ρ a b ∨ (a = Δ.alloc ∧ b = Δ₂.alloc), MVal.chan Δ₂.alloc,
        σ₂ ⧸ Δ₂.cons Δ₂.alloc A Δ₂.alloc_fresh, .refl _ _ _, .cons, .newchan,
        .chan (.inr ⟨rfl, rfl⟩), hh.mono_chan fun _ _ => .inl⟩
  | @sig s ε v ε' t w σ Δ A _ _ ih₁ ih₂ =>
      intro φ ρ t₂ F hr hh
      cases hr with
      | sig hs ht =>
        obtain ⟨φ₁, ρ₁, v₂, F₁, G₁, K₁, S₁, rv, hh₁⟩ := ih₁ hs hh
        obtain ⟨φ₂, ρ₂, w₂, F₂, G₂, K₂, S₂, rw, hh₂⟩ := ih₂ (ht.mono G₁.le K₁.le) hh₁
        obtain ⟨σ₂, Δ₂⟩ := F₂
        let φ₃ : LocRel := fun a b => φ₂ a b ∨ (a = σ.alloc ∧ b = σ₂.alloc)
        have hφ₃ : φ₂ ≤ φ₃ := fun _ _ => .inl
        refine ⟨φ₃, ρ₂, MVal.loc σ₂.alloc, σ₂.insert σ₂.alloc ⟨A, v₂, false, w₂⟩ σ₂.alloc_fresh ⧸ Δ₂,
          (G₁.trans G₂).trans .insert, K₁.trans K₂, .sig S₁ S₂, .loc (.inr ⟨rfl, rfl⟩), ?_⟩
        refine ⟨fun l₁ l₂ s₁ hr' hl => ?_, fun l₁ l₂ hr' => ?_, fun l₁ l₂ hr' => ?_⟩
        · rcases hr' with hr' | ⟨rfl, rfl⟩
          · have n₁ : l₁ ≠ σ.alloc := Store.ne_alloc (hh₂.dom hr')
            have n₂ : l₂ ≠ σ₂.alloc := Store.ne_alloc (hh₂.rng hr')
            rw [show (σ.insert σ.alloc ⟨A, v, false, w⟩ σ.alloc_fresh ⧸ Δ).now = _ from rfl,
              Store.lookup_insert_ne σ.alloc_fresh n₁] at hl
            obtain ⟨s₂, hs₂, rs⟩ := hh₂.look hr' hl
            exact ⟨s₂, by rw [show (σ₂.insert σ₂.alloc ⟨A, v₂, false, w₂⟩ σ₂.alloc_fresh ⧸ Δ₂).now = _
              from rfl, Store.lookup_insert_ne σ₂.alloc_fresh n₂]; exact hs₂,
              rs.mono hφ₃ le_rfl⟩
          · have l₁' := Option.mem_def.mp (Store.lookup_insert σ.alloc ⟨A, v, false, w⟩ σ σ.alloc_fresh)
            rw [l₁', Option.some.injEq] at hl
            subst hl
            refine ⟨⟨A, v₂, false, w₂⟩,
              Option.mem_def.mp (Store.lookup_insert σ₂.alloc _ σ₂ σ₂.alloc_fresh), rfl, rfl,
              (rv.mono G₂.le K₂.le).mono hφ₃ le_rfl, rw.mono hφ₃ le_rfl⟩
        · rcases hr' with hr' | ⟨rfl, rfl⟩
          · exact Store.mem_insert σ.alloc_fresh (hh₂.dom hr')
          · exact Store.mem_insert_self σ.alloc_fresh
        · rcases hr' with hr' | ⟨rfl, rfl⟩
          · exact Store.mem_insert σ₂.alloc_fresh (hh₂.rng hr')
          · exact Store.mem_insert_self σ₂.alloc_fresh
  | fix _ ih =>
      intro φ ρ t₂ F hr hh
      cases hr with
      | fix h =>
        obtain ⟨φ₁, ρ₁, w, F₁, G₁, K₁, S₁, rw, hh₁⟩ := ih (h.sub (.delay (.fix h))) hh
        exact ⟨φ₁, ρ₁, w, F₁, G₁, K₁, .fix S₁, rw, hh₁⟩
  | appA _ _ ih₁ ih₂ =>
      intro φ ρ t₂ F hr hh
      cases hr with
      | appA hs ht =>
        obtain ⟨φ₁, ρ₁, w₁, F₁, G₁, K₁, S₁, r₁, hh₁⟩ := ih₁ hs hh
        obtain ⟨s₂', rfl, rs⟩ := r₁.delay_inv
        obtain ⟨φ₂, ρ₂, w₂, F₂, G₂, K₂, S₂, r₂, hh₂⟩ := ih₂ (ht.mono G₁.le K₁.le) hh₁
        obtain ⟨t₂', rfl, rt⟩ := r₂.delay_inv
        exact ⟨φ₂, ρ₂, MVal.delay (Term.app s₂' t₂'), F₂, G₁.trans G₂,
          K₁.trans K₂, .appA S₁ S₂, .delay (.app (rs.mono G₂.le K₂.le) rt), hh₂⟩
  | @recur t ε A v ε' B s w ε'' u ε''' _ _ _ ih₁ ih₂ ih₃ =>
      intro φ ρ t₂ F hr hh
      cases hr with
      | recur hs ht =>
        obtain ⟨φ₁, ρ₁, w₁, F₁, G₁, K₁, S₁, r₁, hh₁⟩ := ih₁ ht hh
        obtain ⟨v₂, rfl, rv⟩ := r₁.cons_inv
        have rf : Term.Ren φ₁ ρ₁
            (((Term.fmap₁ A (μ A) (μ A ⨂ B)).app
              (Term.lam (Term.pair (Term.var 0) (Term.recur A B s (Term.var 0))))).app v)
            (((Term.fmap₁ A (μ A) (μ A ⨂ B)).app
              (Term.lam (Term.pair (Term.var 0) (Term.recur A B _ (Term.var 0))))).app v₂) :=
          .app (.app (Term.Ren.refl_of_locFree Term.fmap_locFree)
            (.lam (.pair .var (.recur (hs.mono G₁.le K₁.le) .var)))) rv
        obtain ⟨φ₂, ρ₂, w₂, F₂, G₂, K₂, S₂, r₂, hh₂⟩ := ih₂ rf hh₁
        obtain ⟨φ₃, ρ₃, u₂, F₃, G₃, K₃, S₃, r₃, hh₃⟩ :=
          ih₃ (((hs.mono G₁.le K₁.le).mono G₂.le K₂.le).sub r₂) hh₂
        exact ⟨φ₃, ρ₃, u₂, F₃, (G₁.trans G₂).trans G₃,
          (K₁.trans K₂).trans K₃, .recur S₁ S₂ S₃, r₃, hh₃⟩

------------------------------------------
-- Advancing up to a renaming           --
------------------------------------------

/-- Two related locations hold related signals, or neither holds one. -/
lemma Sig.Ren.lookup {φ : LocRel} {ρ : ChanRen} {η₁ η₂ : Heap} {l₁ l₂ : Loc}
    (look : ∀ ⦃l₁ l₂ : Loc⦄ ⦃s₁ : Sig⦄, φ l₁ l₂ → η₁.lookup l₁ = some s₁ →
      ∃ s₂, η₂.lookup l₂ = some s₂ ∧ Sig.Ren φ ρ s₁ s₂)
    (back : ∀ ⦃l₁ l₂ : Loc⦄, φ l₁ l₂ → l₂ ∈ η₂ → l₁ ∈ η₁) (hr : φ l₁ l₂) :
    (η₁.lookup l₁ = none ∧ η₂.lookup l₂ = none) ∨
      ∃ s₁ s₂, η₁.lookup l₁ = some s₁ ∧ η₂.lookup l₂ = some s₂ ∧ Sig.Ren φ ρ s₁ s₂ := by
  cases h₁ : η₁.lookup l₁ with
  | some s₁ =>
      obtain ⟨s₂, h₂, rs⟩ := look hr h₁
      exact .inr ⟨s₁, s₂, rfl, h₂, rs⟩
  | none =>
      refine .inl ⟨rfl, AList.lookup_eq_none.mpr fun h => ?_⟩
      exact AList.lookup_eq_none.mp h₁ (back hr h)

/-- **Terms equal up to a renaming tick together** on channels paired only with
each other. -/
lemma Term.Ren.ticked {φ : LocRel} {ρ : ChanRen} {η₁ η₂ : Heap} {κ κ' : Chan}
    (look : ∀ ⦃l₁ l₂ : Loc⦄ ⦃s₁ : Sig⦄, φ l₁ l₂ → η₁.lookup l₁ = some s₁ →
      ∃ s₂, η₂.lookup l₂ = some s₂ ∧ Sig.Ren φ ρ s₁ s₂)
    (back : ∀ ⦃l₁ l₂ : Loc⦄, φ l₁ l₂ → l₂ ∈ η₂ → l₁ ∈ η₁)
    (hκ : ∀ ⦃κ₁ κ₂ : Chan⦄, ρ κ₁ κ₂ → (κ₁ = κ ↔ κ₂ = κ')) {p₁ p₂ : Term} :
    Term.Ren φ ρ p₁ p₂ → p₁.ticked η₁ κ = p₂.ticked η₂ κ' := by
  intro h
  induction h with
  | wait h =>
      cases h with
      | chan h =>
          simp only [Term.ticked]
          exact decide_eq_decide.mpr ⟨fun e => ((hκ h).mp e.symm).symm,
            fun e => ((hκ h).mpr e.symm).symm⟩
      | _ => rfl
  | watch h =>
      cases h with
      | loc h =>
          rcases Sig.Ren.lookup look back h with ⟨h₁, h₂⟩ | ⟨s₁, s₂, h₁, h₂, rs⟩
          · simp [Term.ticked, h₁, h₂]
          · simp [Term.ticked, h₁, h₂, rs.2.1, rs.2.2.1.isSome]
      | _ => rfl
  | tail h =>
      cases h with
      | loc h =>
          rcases Sig.Ren.lookup look back h with ⟨h₁, h₂⟩ | ⟨s₁, s₂, h₁, h₂, rs⟩
          · simp [Term.ticked, h₁, h₂]
          · simp [Term.ticked, h₁, h₂, rs.2.1]
      | _ => rfl
  | select _ _ ih₁ ih₂ => simp only [Term.ticked, ih₁, ih₂]
  | appE _ _ _ ih => simp only [Term.ticked, ih]
  | _ => rfl

/-- **Advancing up to a renaming**, on renamed events. Besides `Eval.ren`'s
premises: right now-heap signals are related only to left now-heap ones (so
related signals tick together), and the events' channels are paired only with
each other. -/
theorem Adv.ren : ∀ {C D : MVal × Env} {e : Event}, C [e]⇘ D →
    ∀ {φ : LocRel} {ρ : ChanRen} {v₂ : MVal} {F : Env} {e₂ : Event}, Term.Ren φ ρ C.1.val v₂.val →
      HeapRen φ ρ C.2 F → (∀ ⦃l₁ l₂ : Loc⦄, φ l₁ l₂ → l₂ ∈ F.now → l₁ ∈ C.2.now) →
      (∀ ⦃κ₁ κ₂ : Chan⦄, ρ κ₁ κ₂ → (κ₁ = e.chan ↔ κ₂ = e₂.chan)) → e.chan ∈ C.2.chans →
      e₂.chan ∈ F.chans → Term.Ren φ ρ e.val e₂.val →
    ∃ (φ' : LocRel) (ρ' : ChanRen) (w : MVal) (F' : Env),
      Grows φ φ' C.2.store D.2.store F.store F'.store ∧
      GrowsC ρ ρ' C.2.chans D.2.chans F.chans F'.chans ∧
      (v₂, F) [e₂]⇘ (w, F') ∧ Term.Ren φ' ρ' D.1.val w.val ∧ HeapRen φ' ρ' D.2 F' := by
  intro C D e R
  induction R with
  | appE _ E ih =>
      intro φ ρ v₂ F e₂ hr hh hb hκ m₁ m₂ he
      obtain ⟨a, b, rfl, ra, rb⟩ := hr.appE_inv
      obtain ⟨t₂, rfl, rt⟩ := ra.delay_inv
      obtain ⟨φ₁, ρ₁, u₂, F₁, G₁, K₁, S₁, ru, hh₁⟩ := ih rb hh hb hκ m₁ m₂ he
      obtain ⟨φ₂, ρ₂, w₂, F₂, G₂, K₂, S₂, rw, hh₂⟩ :=
        Eval.ren E (.app (rt.mono G₁.le K₁.le) ru) hh₁
      exact ⟨φ₂, ρ₂, w₂, F₂, G₁.trans G₂, K₁.trans K₂, .appE S₁ S₂, rw, hh₂⟩
  | wait E =>
      intro φ ρ v₂ F e₂ hr hh hb hκ m₁ m₂ he
      obtain ⟨κ₂, u₂⟩ := e₂
      obtain ⟨κ₂', rfl, rκ⟩ := hr.wait_inv
      obtain rfl := (hκ rκ).mp rfl
      obtain ⟨φ₁, ρ₁, w₂, F₁, G₁, K₁, S₁, rw, hh₁⟩ := Eval.ren E he hh
      exact ⟨φ₁, ρ₁, w₂, F₁, G₁, K₁, .wait S₁, rw, hh₁⟩
  | watch hs ht hv =>
      intro φ ρ v₂ F e₂ hr hh hb hκ m₁ m₂ he
      obtain ⟨l₂, rfl, rl⟩ := hr.watch_inv
      obtain ⟨s₂, hs₂, rs⟩ := hh.look rl (Option.mem_def.mp hs)
      have rh := rs.2.2.1
      rw [hv] at rh
      obtain ⟨u, hu, ru⟩ := rh.in1_inv
      exact ⟨φ, ρ, u, F, .refl _ _ _, .refl _ _ _,
        .watch (Option.mem_def.mpr hs₂) (rs.2.1 ▸ ht) hu, ru, hh⟩
  | select1 t₁ t₂ _ ih =>
      intro φ ρ v₂ F e₂ hr hh hb hκ m₁ m₂ he
      obtain ⟨a, b, rfl, ra, rb⟩ := hr.select_inv
      obtain ⟨φ₁, ρ₁, w₂, F₁, G₁, K₁, S₁, rw, hh₁⟩ := ih ra hh hb hκ m₁ m₂ he
      exact ⟨φ₁, ρ₁, _, F₁, G₁, K₁,
        .select1 ((ra.ticked hh.look hb hκ).symm.trans t₁)
          (fun h => t₂ ((rb.ticked hh.look hb hκ).trans h)) S₁, .in1 (.in1 rw), hh₁⟩
  | select2 t₂ t₁ _ ih =>
      intro φ ρ v₂ F e₂ hr hh hb hκ m₁ m₂ he
      obtain ⟨a, b, rfl, ra, rb⟩ := hr.select_inv
      obtain ⟨φ₁, ρ₁, w₂, F₁, G₁, K₁, S₁, rw, hh₁⟩ := ih rb hh hb hκ m₁ m₂ he
      exact ⟨φ₁, ρ₁, _, F₁, G₁, K₁,
        .select2 ((rb.ticked hh.look hb hκ).symm.trans t₂)
          (fun h => t₁ ((ra.ticked hh.look hb hκ).trans h)) S₁, .in1 (.in2 rw), hh₁⟩
  | select3 t₁ t₂ _ _ ih₁ ih₂ =>
      intro φ ρ v₂ F e₂ hr hh hb hκ m₁ m₂ he
      obtain ⟨a, b, rfl, ra, rb⟩ := hr.select_inv
      obtain ⟨φ₁, ρ₁, w₁, F₁, G₁, K₁, S₁, r₁, hh₁⟩ := ih₁ ra hh hb hκ m₁ m₂ he
      obtain ⟨φ₂, ρ₂, w₂, F₂, G₂, K₂, S₂, r₂, hh₂⟩ :=
        ih₂ (rb.mono G₁.le K₁.le) hh₁ (G₁.back hh.rng hb) (K₁.fixes m₁ m₂ hκ) (K₁.mem₁ m₁)
          (K₁.mem₂ m₂) (he.mono G₁.le K₁.le)
      exact ⟨φ₂, ρ₂, _, F₂, G₁.trans G₂, K₁.trans K₂,
        .select3 ((ra.ticked hh.look hb hκ).symm.trans t₁)
          ((rb.ticked hh.look hb hκ).symm.trans t₂) S₁ S₂,
        .in2 (.pair (r₁.mono G₂.le K₂.le) r₂), hh₂⟩
  | tail =>
      intro φ ρ v₂ F e₂ hr hh hb hκ m₁ m₂ he
      obtain ⟨l₂, rfl, rl⟩ := hr.tail_inv
      exact ⟨φ, ρ, MVal.loc l₂, F, .refl _ _ _, .refl _ _ _, .tail, .loc rl, hh⟩

------------------------------------------
-- At a value type                      --
------------------------------------------

/-- A well-typed term is related to itself by a renaming that is the identity on
its heap typing and channel context. -/
lemma HasType.ren_refl {H : HeapTy} {Δ : ChanCtx} {Γ : Ctx} {t : Term} {A : Typ}
    (T : Γ ⊢[Δ, H] t ⦂ A) {φ : LocRel} {ρ : ChanRen} (hφ : ∀ l, l ∈ H → φ l l)
    (hρ : ∀ κ ∈ Δ, ρ κ κ) : Term.Ren φ ρ t t := by
  induction T with
  | loc h => exact .loc (hφ _ (AList.mem_of_lookup_eq_some h))
  | chan h => exact .chan (hρ _ (AList.mem_of_lookup_eq_some h))
  | _ => constructor <;> assumption

/-- The identity on the signals of a heap. -/
def Heap.idRen (η : Heap) : LocRel := fun a b => a = b ∧ a ∈ η

/-- **An environment corresponds to a larger one under the identity** on its
well-typed now heap. -/
lemma HeapRen.id {Δ : ChanCtx} {E F : Env} (T : ⊢[Δ] E.now ⦂now) (hle : E.now.le F.now) :
    HeapRen E.now.idRen (fun a b => a = b) E F := by
  refine ⟨fun l₁ l₂ s₁ hr hl => ?_, fun l₁ l₂ hr => .inl hr.2, fun l₁ l₂ hr => ?_⟩
  · obtain ⟨rfl, -⟩ := hr
    have ST := T.lookup_SigType (Option.mem_def.mpr hl)
    have hφ : ∀ l, l ∈ E.now.type → E.now.idRen l l := fun l h => ⟨rfl, Heap.type_fresh.mp h⟩
    exact ⟨s₁, AList.le.lookup hle hl, rfl, rfl, HasType.ren_refl ST.head hφ (fun _ _ => rfl),
      HasType.ren_refl ST.tail hφ (fun _ _ => rfl)⟩
  · obtain ⟨rfl, hm⟩ := hr
    exact .inl (AList.le.mem hle hm)

/-- A machine value of a value type is the only term renamed to it. -/
lemma Term.Ren.eq_of_value {φ : LocRel} {ρ : ChanRen} {H : HeapTy} {Δ : ChanCtx} :
    ∀ {w : Term}, IsMValue w → ∀ {B : Typ}, (⊢[Δ, H] w ⦂ B) → B.IsValueType →
      ∀ {v : Term}, Term.Ren φ ρ v w → v = w := by
  intro w V
  induction V with
  | unit => intro B _ _ v h; cases h; rfl
  | loc | chan | lam | wait | appE | delay | never | tail | select | watch =>
      intro B T hD v h
      cases T
      exact absurd hD id
  | in1 _ ih =>
      intro B T hD v h
      cases T with | in1 _ T =>
      cases h with | in1 h => rw [ih T hD.1 h]
  | in2 _ ih =>
      intro B T hD v h
      cases T with | in2 _ T =>
      cases h with | in2 h => rw [ih T hD.2 h]
  | pair _ _ ih₁ ih₂ =>
      intro B T hD v h
      cases T with | pair T₁ T₂ =>
      cases h with | pair h₁ h₂ => rw [ih₁ T₁ hD.1 h₁, ih₂ T₂ hD.2 h₂]
  | cons _ ih =>
      intro B T hD v h
      cases T with | cons _ T =>
      cases h with | cons h => rw [ih T (Typ.IsValueType.sub hD hD) h]

/-- **At a value type, evaluating in a larger heap gives the same value**, for a
term mentioning only signals of `E`'s now heap (`ht`). -/
theorem Eval.frame_value {Δ Δ' : ChanCtx} {H : HeapTy} {E F E' F' : Env} {t : Term} {v w : MVal}
    {B : Typ} (hE : ⊢[Δ] E.now ⦂now) (hle : E.now.le F.now)
    (ht : Term.Ren E.now.idRen (fun a b => a = b) t t) (R₁ : (t, E) ⇓ (v, E'))
    (R₂ : (t, F) ⇓ (w, F')) (Tw : ⊢[Δ', H] w.val ⦂ B) (hB : B.IsValueType) : v = w := by
  obtain ⟨φ', ρ', w', F'', -, -, R₂', rw, -⟩ := Eval.ren R₁ ht (HeapRen.id hE hle)
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Eval.determ R₂' R₂)
  exact Subtype.ext (rw.eq_of_value w'.property Tw hB)
