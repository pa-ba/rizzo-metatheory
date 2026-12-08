import Rizzo.Semantics

/-!
Fuel-driven evaluators for `⇓` and `⇘`, proved sound, to run programs by reflection.
-/

open Term

namespace Reflect

-- `Eval` rules with the destructured value given by an equation `w.val = ctor …`
theorem Eval.pr1' {s ε w ε' a b} {ha : IsMValue a} :
    (s, ε) ⇓ (w, ε') → w.val = Term.pair a b → (pr1 s, ε) ⇓ (⟨a, ha⟩, ε') := by
  intro h1 hw
  obtain ⟨wt, wh⟩ := w; cases hw
  exact Eval.pr1 (u := ⟨a, ha⟩) (v := ⟨b, IsMValue.pair_snd wh⟩) h1

theorem Eval.pr2' {s ε w ε' a b} {hb : IsMValue b} :
    (s, ε) ⇓ (w, ε') → w.val = Term.pair a b → (pr2 s, ε) ⇓ (⟨b, hb⟩, ε') := by
  intro h1 hw
  obtain ⟨wt, wh⟩ := w; cases hw
  exact Eval.pr2 (u := ⟨a, IsMValue.pair_fst wh⟩) (v := ⟨b, hb⟩) h1

theorem Eval.case1' {t t1 t2} {ε w εt a v ε'} :
    (t, ε) ⇓ (w, εt) → w.val = Term.in1 a → (t1.sub a, εt) ⇓ (v, ε') →
    (Term.case t t1 t2, ε) ⇓ (v, ε') := by
  intro h1 hw h2
  obtain ⟨wt, wh⟩ := w; cases hw
  exact Eval.case1 (u := ⟨a, IsMValue.in1_inv wh⟩) h1 h2

theorem Eval.case2' {t t1 t2} {ε w εt a v ε'} :
    (t, ε) ⇓ (w, εt) → w.val = Term.in2 a → (t2.sub a, εt) ⇓ (v, ε') →
    (Term.case t t1 t2, ε) ⇓ (v, ε') := by
  intro h1 hw h2
  obtain ⟨wt, wh⟩ := w; cases hw
  exact Eval.case2 (u := ⟨a, IsMValue.in2_inv wh⟩) h1 h2

theorem Eval.recur' {F B s t ε w εt A vt w2 ε'' u ε'''} :
    (t, ε) ⇓ (w, εt) → w.val = Term.cons A vt → A = F →
    (((Term.fmap₁ F (μ F) (μ F ⨂ B)).app
        (Term.lam (pair (var 0) (recur F B s (var 0))))).app vt, εt) ⇓ (w2, ε'') →
    (s.sub w2.val, ε'') ⇓ (u, ε''') → (Term.recur F B s t, ε) ⇓ (u, ε''') := by
  intro h1 hw hA h2 h3
  subst hA
  obtain ⟨wt, wh⟩ := w; cases hw
  exact Eval.recur (v := ⟨vt, IsMValue.cons_inv wh⟩) h1 h2 h3

/-- A fuel-driven evaluator for `⇓`. -/
def evalF : Nat → Term → Env → Option (MVal × Env)
  | 0, _, _ => none
  | fuel+1, t, ε =>
    match t with
    | .unit       => some (MVal.unit, ε)
    | .loc l      => some (MVal.loc l, ε)
    | .chan κ     => some (MVal.chan κ, ε)
    | .lam s      => some (MVal.lam s, ε)
    | .delay s    => some (MVal.delay s, ε)
    | .never      => some (MVal.never, ε)
    | .var _      => none
    | .pair s t   =>
        match evalF fuel s ε with
        | some (u, ε') =>
          match evalF fuel t ε' with
          | some (v, ε'') => some (MVal.pair u v, ε'')
          | none => none
        | none => none
    | .in1 s      => match evalF fuel s ε with
                     | some (v, ε') => some (MVal.in1 v, ε') | none => none
    | .in2 s      => match evalF fuel s ε with
                     | some (v, ε') => some (MVal.in2 v, ε') | none => none
    | .wait s     => match evalF fuel s ε with
                     | some (⟨.chan κ, _⟩, ε') => some (MVal.wait κ, ε') | _ => none
    | .watch s    => match evalF fuel s ε with
                     | some (⟨.loc l, _⟩, ε') => some (MVal.watch l, ε') | _ => none
    | .tail s     => match evalF fuel s ε with
                     | some (⟨.loc l, _⟩, ε') => some (MVal.tail l, ε') | _ => none
    | .cons A s   => match evalF fuel s ε with
                     | some (v, ε') => some (MVal.cons A v, ε') | none => none
    | .appE s t   =>
        match evalF fuel s ε with
        | some (u, ε') =>
          match evalF fuel t ε' with
          | some (v, ε'') => some (MVal.appE u v, ε'')
          | none => none
        | none => none
    | .select s t   =>
        match evalF fuel s ε with
        | some (u, ε') =>
          match evalF fuel t ε' with
          | some (v, ε'') => some (MVal.select u v, ε'')
          | none => none
        | none => none
    | .pr1 s      =>
        match evalF fuel s ε with
        | some (⟨.pair a _, h⟩, ε') => some (⟨a, IsMValue.pair_fst h⟩, ε')
        | _ => none
    | .pr2 s      =>
        match evalF fuel s ε with
        | some (⟨.pair _ b, h⟩, ε') => some (⟨b, IsMValue.pair_snd h⟩, ε')
        | _ => none
    | .case t t1 t2 =>
        match evalF fuel t ε with
        | some (⟨.in1 a, _⟩, ε') => evalF fuel (t1.sub a) ε'
        | some (⟨.in2 a, _⟩, ε') => evalF fuel (t2.sub a) ε'
        | _ => none
    | .app s t =>
        match evalF fuel s ε with
        | some (⟨.lam body, _⟩, ε') =>
          match evalF fuel t ε' with
          | some (u, ε'') => evalF fuel (body.sub u.val) ε''
          | none => none
        | _ => none
    | .appA s t =>
        match evalF fuel s ε with
        | some (⟨.delay s', _⟩, ε') =>
          match evalF fuel t ε' with
          | some (⟨.delay t', _⟩, ε'') => some (MVal.delay (app s' t'), ε'')
          | _ => none
        | _ => none
    | .head s =>
        match evalF fuel s ε with
        | some (⟨.loc l, _⟩, ε') =>
          match ε'.store.now.lookup l with
          | some sg => some (sg.head, ε')
          | none => none
        | _ => none
    | .sig A s t =>
        match evalF fuel s ε with
        | some (v, ε') =>
          match evalF fuel t ε' with
          | some (w, σ ⧸ Δ) =>
              some (MVal.loc σ.alloc, σ.insert σ.alloc (mksig A v false w) σ.alloc_fresh ⧸ Δ)
          | none => none
        | none => none
    | .newchan A =>
        match ε with
        | σ ⧸ Δ => some (MVal.chan Δ.alloc, σ ⧸ Δ.cons Δ.alloc A Δ.alloc_fresh)
    | .fix t => evalF fuel (t.sub (.delay (fix t))) ε
    | .recur F B s t =>
        match evalF fuel t ε with
        | some (⟨.cons A vt, _⟩, ε') =>
          if A = F then
            match evalF fuel (((Term.fmap₁ F (μ F) (μ F ⨂ B)).app
                (Term.lam (pair (var 0) (recur F B s (var 0))))).app vt) ε' with
            | some (w, ε'') => evalF fuel (s.sub w.val) ε''
            | none => none
          else none
        | _ => none

set_option hygiene false in
/-- A case of `evalF_sound`: split the matches of `h`, close each branch by one of `rs`. -/
local macro "eval_case " rs:term,+ : tactic => do
  let mut alt ← `(tactic| fail "no rule applies")
  for r in rs.getElems.reverse do
    alt ← `(tactic| first
      | exact $r
      | (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact $r)
      | $alt:tactic)
  `(tactic| (simp only [evalF] at h; repeat' split at h
             all_goals first | simp only [reduceCtorEq] at h | $alt:tactic))

theorem evalF_sound : ∀ (n : Nat) (t : Term) (ε : Env) (v : MVal) (ε' : Env),
    evalF n t ε = some (v, ε') → (t, ε) ⇓ (v, ε') := by
  intro n
  induction n with
  | zero => intro t ε v ε' h; simp only [evalF, reduceCtorEq] at h
  | succ n IH =>
    intro t ε v ε' h
    cases t with
    | unit => eval_case Eval.value IsMValue.unit
    | loc l => eval_case Eval.value IsMValue.loc
    | chan κ => eval_case Eval.value IsMValue.chan
    | lam s => eval_case Eval.value IsMValue.lam
    | delay s => eval_case Eval.value IsMValue.delay
    | never => eval_case Eval.value IsMValue.never
    | var x => simp only [evalF, reduceCtorEq] at h
    | pair s t => eval_case Eval.pair (IH _ _ _ _ (by assumption)) (IH _ _ _ _ (by assumption))
    | appE s t => eval_case Eval.appE (IH _ _ _ _ (by assumption)) (IH _ _ _ _ (by assumption))
    | select s t => eval_case Eval.select (IH _ _ _ _ (by assumption)) (IH _ _ _ _ (by assumption))
    | in1 s => eval_case Eval.in1 (IH _ _ _ _ (by assumption))
    | in2 s => eval_case Eval.in2 (IH _ _ _ _ (by assumption))
    | wait s => eval_case Eval.wait (IH _ _ _ _ (by assumption))
    | watch s => eval_case Eval.watch (IH _ _ _ _ (by assumption))
    | tail s => eval_case Eval.tail (IH _ _ _ _ (by assumption))
    | cons A s => eval_case Eval.cons (IH _ _ _ _ (by assumption))
    | pr1 s => eval_case Eval.pr1' (IH _ _ _ _ (by assumption)) rfl
    | pr2 s => eval_case Eval.pr2' (IH _ _ _ _ (by assumption)) rfl
    | «case» t t1 t2 =>
      eval_case Eval.case1' (IH _ _ _ _ (by assumption)) rfl (IH _ _ _ _ h),
        Eval.case2' (IH _ _ _ _ (by assumption)) rfl (IH _ _ _ _ h)
    | app s t =>
      eval_case Eval.app (IH _ _ _ _ (by assumption)) (IH _ _ _ _ (by assumption)) (IH _ _ _ _ h)
    | appA s t => eval_case Eval.appA (IH _ _ _ _ (by assumption)) (IH _ _ _ _ (by assumption))
    | head s => eval_case Eval.head (IH _ _ _ _ (by assumption)) (by assumption)
    | sig A s t => eval_case Eval.sig (IH _ _ _ _ (by assumption)) (IH _ _ _ _ (by assumption))
    | newchan A =>
      obtain ⟨σ, Δ⟩ := ε
      eval_case Eval.newchan
    | fix t => eval_case Eval.fix (IH _ _ _ _ h)
    | recur F B s t =>
      eval_case Eval.recur' (IH _ _ _ _ (by assumption)) rfl (by assumption)
        (IH _ _ _ _ (by assumption)) (IH _ _ _ _ h)

theorem evalF_map_sound {β : Type} {fuel : Nat} {t : Term} {ε : Env} {f : MVal × Env → β} {b : β}
    (h : (evalF fuel t ε).map f = some b) : ∃ v ε', (t, ε) ⇓ (v, ε') ∧ f (v, ε') = b := by
  cases hc : evalF fuel t ε with
  | none => rw [hc] at h; exact absurd h (by simp)
  | some p =>
      rw [hc] at h
      exact ⟨p.1, p.2, evalF_sound _ _ _ _ _ hc, by simpa using h⟩

/-- A fuel-driven evaluator for `⇘`. -/
def advF : Nat → MVal → Event → Env → Option (MVal × Env)
  | 0, _, _, _ => none
  | fuel+1, ⟨vt, hv⟩, e, ε =>
    match vt, hv with
    | .appE (.delay t) v, hv =>
        match advF fuel ⟨v, IsMValue.appE_snd hv⟩ e ε with
        | some (v', ε') => evalF fuel (t.app v'.val) ε'
        | none => none
    | .wait (.chan κ), _ =>
        if e.chan = κ then evalF fuel e.val ε else none
    | .watch (.loc l), _ =>
        match ε.now.lookup l with
        | some s =>
            if s.ticked then
              match hh : s.head.val with
              | .in1 a => some (⟨a, IsMValue.in1_inv (hh ▸ s.head.property)⟩, ε)
              | _ => none
            else none
        | none => none
    | .tail v, hv => some (⟨v, IsMValue.tail_inv hv⟩, ε)
    | .select a b, hv =>
        if a.ticked ε.now e.chan then
          if b.ticked ε.now e.chan then
            match advF fuel ⟨a, IsMValue.select_fst hv⟩ e ε with
            | some (w1, ε') =>
                match advF fuel ⟨b, IsMValue.select_snd hv⟩ e ε' with
                | some (w2, ε'') => some (MVal.in2 (MVal.pair w1 w2), ε'')
                | none => none
            | none => none
          else
            match advF fuel ⟨a, IsMValue.select_fst hv⟩ e ε with
            | some (w, ε') => some (MVal.in1 (MVal.in1 w), ε')
            | none => none
        else
          if b.ticked ε.now e.chan then
            match advF fuel ⟨b, IsMValue.select_snd hv⟩ e ε with
            | some (w, ε') => some (MVal.in1 (MVal.in2 w), ε')
            | none => none
          else none
    | _, _ => none

-- `Adv` rules with the input value given by an equation `it = ctor …`, closed by `rfl`
theorem Adv.appE'' {tm} {x ε e v' ε' w ε''} {it} {ih : IsMValue it} :
    (x, ε) [e]⇘ (v', ε') → (tm.app v'.val, ε') ⇓ (w, ε'') →
    it = Term.appE (Term.delay tm) x.val → (⟨it, ih⟩, ε) [e]⇘ (w, ε'') := by
  intro h1 h2 hinp
  subst hinp; exact Adv.appE h1 h2

theorem Adv.wait' {κ ε ε'} {e} {v' it} {ih : IsMValue it} :
    (e.val, ε) ⇓ (v', ε') → e.chan = κ → it = Term.wait (Term.chan κ) →
    (⟨it, ih⟩, ε) [e]⇘ (v', ε') := by
  intro hev hκ hinp
  subst hinp; obtain ⟨ec, ev⟩ := e; cases hκ; exact Adv.wait hev

theorem Adv.tail'' {v} {ε e it} {ih : IsMValue it} :
    it = Term.tail v.val → (⟨it, ih⟩, ε) [e]⇘ (v, ε) := by
  intro hinp
  subst hinp
  obtain ⟨l, hl⟩ := IsMValue.tail_loc ih
  have hv : v = MVal.loc l := Subtype.ext hl
  subst hv; exact Adv.tail

theorem Adv.watch'' {l} {ε} {e s a} {ha : IsMValue a}
    {it} {ih : IsMValue it} :
    s ∈ ε.now.lookup l → s.ticked → s.head.val = Term.in1 a →
    it = Term.watch (Term.loc l) → (⟨it, ih⟩, ε) [e]⇘ (⟨a, ha⟩, ε) := by
  intro hl ht hh hinp
  subst hinp; exact Adv.watch hl ht (Subtype.ext hh)

theorem Adv.select1' {a b} {ε ε' e w it} {ih : IsMValue it}
    {ha : IsMValue a} :
    (⟨a, ha⟩, ε) [e]⇘ (w, ε') → a.ticked ε.now e.chan → ¬ b.ticked ε.now e.chan →
    it = Term.select a b → (⟨it, ih⟩, ε) [e]⇘ (MVal.in1 (MVal.in1 w), ε') := by
  intro h1 t1 t2 hinp
  subst hinp; exact Adv.select1 (v1 := ⟨a, ha⟩) (v2 := ⟨b, IsMValue.select_snd ih⟩) t1 t2 h1

theorem Adv.select2' {a b} {ε ε' e w it} {ih : IsMValue it}
    {hb : IsMValue b} :
    (⟨b, hb⟩, ε) [e]⇘ (w, ε') → b.ticked ε.now e.chan → ¬ a.ticked ε.now e.chan →
    it = Term.select a b → (⟨it, ih⟩, ε) [e]⇘ (MVal.in1 (MVal.in2 w), ε') := by
  intro h1 t2 t1 hinp
  subst hinp; exact Adv.select2 (v1 := ⟨a, IsMValue.select_fst ih⟩) (v2 := ⟨b, hb⟩) t2 t1 h1

theorem Adv.select3' {a b} {ε ε' ε'' e w1 w2 it} {ih : IsMValue it}
    {ha : IsMValue a} {hb : IsMValue b} :
    (⟨a, ha⟩, ε) [e]⇘ (w1, ε') → (⟨b, hb⟩, ε') [e]⇘ (w2, ε'') →
    a.ticked ε.now e.chan → b.ticked ε.now e.chan →
    it = Term.select a b → (⟨it, ih⟩, ε) [e]⇘ (MVal.in2 (MVal.pair w1 w2), ε'') := by
  intro h1 h2 t1 t2 hinp
  subst hinp; exact Adv.select3 (v1 := ⟨a, ha⟩) (v2 := ⟨b, hb⟩) t1 t2 h1 h2

theorem advF_sound (n : Nat) : ∀ (val : MVal) (e : Event) (ε : Env) (v' : MVal) (ε' : Env),
    advF n val e ε = some (v', ε') → (val, ε) [e]⇘ (v', ε') := by
  induction n with
  | zero => intro val e ε v' ε' h; simp only [advF, reduceCtorEq] at h
  | succ n IH =>
    intro val e ε v' ε' h
    obtain ⟨vt, hv⟩ := val
    simp only [advF] at h
    repeat' split at h
    all_goals first
      | exact Adv.appE'' (IH _ _ _ _ _ (by assumption)) (evalF_sound _ _ _ _ _ h) rfl
      | exact Adv.wait' (evalF_sound _ _ _ _ _ h) (by assumption) rfl
      | (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h;
         exact Adv.watch'' (by assumption) (by assumption) (by assumption) rfl)
      | (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h;
         exact Adv.tail'' rfl)
      -- `apply`, not `refine`: the intermediate env and value proofs come from the subgoals
      | (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h;
         apply Adv.select3' <;> first | rfl | exact IH _ _ _ _ _ (by assumption) | assumption)
      | (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h;
         apply Adv.select1' <;> first | rfl | exact IH _ _ _ _ _ (by assumption) | assumption)
      | (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h;
         apply Adv.select2' <;> first | rfl | exact IH _ _ _ _ _ (by assumption) | assumption)
      | simp only [reduceCtorEq] at h

end Reflect
