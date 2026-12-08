import AsyncRaTT.Embedding.Fundamental
import Rizzo.MainResults
import Rizzo.SimpleObservation

/-!
Adequacy of the Async RaTT → Rizzo translation, for programs with any number
of output signals (a product of signal types); the invariant is stated
componentwise in a single world shared by all outputs.
-/

namespace ToRizzo

--------------------------------------------
-- Reading a tuple of signals off `VRel`   --
--------------------------------------------

/-- The relation at a product of signal types, componentwise: each output
`into (v, l)` matches a location `L` with head `translate v` and tail related to `l`. -/
inductive SigComps (Δ : AsyncRaTT.ChanCtx) (n : Nat) (W : World) :
    List AsyncRaTT.Typ → List AsyncRaTT.Term → List AsyncRaTT.Loc → List Loc → Prop where
  | nil : SigComps Δ n W [] [] [] []
  | cons {A v l L sg} : A.IsValueType → W.ε.now.lookup L = some sg →
      sg.head.val = translate v → VRel Δ n (.later (.sig A)) W (.loc l) (MVal.tail L) →
      SigComps Δ n W As vs ls Ls → SigComps Δ n W (A :: As) (v :: vs) (l :: ls) (L :: Ls)

lemma SigComps.append {Δ n W As vs ls Ls As' vs' ls' Ls'} :
    SigComps Δ n W As vs ls Ls → SigComps Δ n W As' vs' ls' Ls' →
    SigComps Δ n W (As ++ As') (vs ++ vs') (ls ++ ls') (Ls ++ Ls') := by
  intro C
  induction C with
  | nil => exact id
  | cons hA hlook hhd hV _ ih => exact fun C' => .cons hA hlook hhd hV (ih C')

/-- The relation at a product of signal types decomposes componentwise. -/
lemma VRel.sigs {Δ n T As} : Δ.ValueTypes → T.IsSigs As →
    ∀ {W a} {r : MVal}, VRel Δ n T W a r →
      ∃ vs ls Ls, AsyncRaTT.SigsVal a vs ls ∧ SigLocs r.val Ls ∧ SigComps Δ n W As vs ls Ls := by
  intro hΔ h
  induction h with
  | unit =>
    intro W a r V
    obtain ⟨rfl, hr⟩ := VRel.unit_def.mp V
    exact ⟨[], [], [], .unit, hr ▸ .unit, .nil⟩
  | sig hA =>
    intro W a r V
    obtain ⟨A', v, b, L, sg, rfl, rfl, hlook, -, Vhd, Vtl⟩ := VRel.sig_def.mp V
    obtain ⟨l, rfl⟩ := Vtl.later_sig_loc hΔ
    exact ⟨[v], [l], [L], .sig, .loc,
      .cons hA hlook (VRel.valueType hA Vhd) Vtl .nil⟩
  | prod _ _ ih₁ ih₂ =>
    intro W a r V
    obtain ⟨a₁, a₂, r₁, r₂, rfl, rfl, V₁, V₂⟩ := VRel.prod_def.mp V
    obtain ⟨vs₁, ls₁, Ls₁, S₁, R₁, C₁⟩ := ih₁ V₁
    obtain ⟨vs₂, ls₂, Ls₂, S₂, R₂, C₂⟩ := ih₂ V₂
    exact ⟨_, _, _, .pair S₁ S₂, .pair R₁ R₂, C₁.append C₂⟩

--------------------------------------------
-- The invariant                           --
--------------------------------------------

/-- The invariant for one output: `l` is related to `tail L₀` in a base world
`Wb`, from which ticks irrelevant for `l`'s clock lead to `Wl`. -/
def AdeqComp (Δ : AsyncRaTT.ChanCtx) (A : AsyncRaTT.Typ) (n : Nat) (l : AsyncRaTT.Loc)
    (L₀ : Loc) (Wl : World) (v : AsyncRaTT.Term) (b : Bool) : Prop :=
  ∃ (Wb : World) (esb : List AsyncRaTT.Event) (sg : Sig),
    Wl.ε.now.lookup L₀ = some sg ∧ sg.head.val = translate v ∧ sg.ticked = b ∧
    VRel Δ n (.later (.sig A)) Wb (.loc l) (MVal.tail L₀) ∧
    Ticks Δ (Valid (Term.tail (Term.loc L₀))) Wb esb Wl ∧ (∀ e' ∈ esb, e'.chan ∉ l.clock)

/-- The invariant for all outputs, in a shared world `Wl`. -/
inductive AdeqComps (Δ : AsyncRaTT.ChanCtx) (n : Nat) (Wl : World) :
    List AsyncRaTT.Typ → List AsyncRaTT.Loc → List Loc →
    List AsyncRaTT.Term → List Bool → Prop where
  | nil : AdeqComps Δ n Wl [] [] [] [] []
  | cons {A l L₀ v b} : A.IsValueType → AdeqComp Δ A n l L₀ Wl v b →
      AdeqComps Δ n Wl As ls Ls vs bs →
      AdeqComps Δ n Wl (A :: As) (l :: ls) (L₀ :: Ls) (v :: vs) (b :: bs)

/-- The invariant relating the two machines after a prefix of the input. -/
def AdeqInv (Δ : AsyncRaTT.ChanCtx) (n : Nat) (As : List AsyncRaTT.Typ)
    (ls : List AsyncRaTT.Loc) (ηA : AsyncRaTT.Heap) (Ls : List Loc) (ηR : Heap)
    (Δr : ChanCtx) (vs : List AsyncRaTT.Term) (bs : List Bool) : Prop :=
  ∃ Wl : World, Wl.σ.gc = ηA ∧ Wl.ε.now = ηR ∧ Wl.ε.chans = Δr ∧
    AdeqComps Δ n Wl As ls Ls vs bs

/-- The observable part of the invariant. -/
lemma AdeqComps.out {Δ n Wl As ls Ls vs bs} : AdeqComps Δ n Wl As ls Ls vs bs →
    HeapOut Wl.ε.now Ls (vs.map translate) bs := by
  intro C
  induction C with
  | nil => exact .nil
  | cons _ I _ ih =>
    obtain ⟨-, -, sg, hlook, hhd, hflag, -, -, -⟩ := I
    rw [List.map_cons, ← hhd, ← hflag]
    exact .cons hlook ih

/-- At initialisation, with no signal ticked, the relation gives the invariant. -/
lemma SigComps.adeq {Δ n W As vs ls Ls} : SigComps Δ n W As vs ls Ls →
    (∀ L sg, W.ε.now.lookup L = some sg → sg.ticked = false) →
    AdeqComps Δ n W As ls Ls vs (List.replicate vs.length false) := by
  intro C hu
  induction C with
  | nil => exact .nil
  | cons hA hlook hhd hV _ ih =>
    exact .cons hA ⟨W, [], _, hlook, hhd, hu _ _ hlook, hV, .nil, by simp⟩ ih

--------------------------------------------
-- One step                                --
--------------------------------------------

/-- One time step for one output: both machines skip it or both advance it.
The store `σ` extends the tick store (outputs to the left are advanced), and
the result holds in any further extension (for outputs to the right). -/
lemma adeq_comp {Δ A n l L₀ ηR Δr ηR' Δr' v b} {D : (∅ : Heap).Disjoint ηR}
    {D' : ηR'.Disjoint (∅ : Heap)} {Wl : World} {e : AsyncRaTT.Event}
    {σ : AsyncRaTT.Store}
    (hΔ : Δ.ValueTypes) (hA : A.IsValueType)
    (Tη : ⊢[Δr] ηR ⦂now) (he : e.WellTyped Δ) (he' : ⊢[Δr] trEvent e ⦂Event)
    (U : ((∅ : Heap) ✓[D] ηR ⧸ Δr) [trEvent e]⇒* (ηR' ✓[D'] ∅ ⧸ Δr'))
    (hnow : Wl.ε.now = ηR) (hchans : Wl.ε.chans = Δr)
    (hσ : (Wl.σ.gc.tick e.chan e.val).le σ)
    (I : AdeqComp Δ A (n + 1) l L₀ Wl v b) :
    (e.chan ∉ l.clock ∧
      ∀ τ, σ.le τ → AdeqComp Δ A n l L₀ ⟨τ, ηR' ✓[D'] ∅ ⧸ Δr'⟩ v false) ∨
    (∃ A₄ v' l' σ₁, e.chan ∈ l.clock ∧
      AsyncRaTT.Eval (.adv (.loc l)) σ (.into A₄ (.pair v' (.loc l'))) σ₁ ∧
      ∀ τ, σ₁.le τ → AdeqComp Δ A n l' L₀ ⟨τ, ηR' ✓[D'] ∅ ⧸ Δr'⟩ v' true) := by
  obtain ⟨Wb, esb, sg, hlook, hhd, hflag, V, Ts, hes⟩ := I
  have hlookR : ηR.lookup L₀ = some sg := hnow ▸ hlook
  have hmem : ∀ l', l' ∈ ηR → l' ∈ ηR' := fun l' h => Updates.mem_now U rfl l' (Or.inr h)
  have hL₀ : L₀ ∈ ηR := AList.mem_of_lookup_eq_some hlookR
  have hvalidL : Valid (Term.tail (Term.loc L₀)) (ηR' ✓[D'] ∅ ⧸ Δr') := by
    intro l' hl'
    simp only [Term.locs, Finset.mem_singleton] at hl'
    exact hl' ▸ hmem L₀ hL₀
  have hTick : ∀ τ : AsyncRaTT.Store, (Wl.σ.gc.tick e.chan e.val).le τ →
      Tick Δ (Valid (Term.tail (Term.loc L₀))) Wl e ⟨τ, ηR' ✓[D'] ∅ ⧸ Δr'⟩ :=
    fun τ hτ => ⟨he, ⟨Wl.σ.gc, AList.refl _, hτ⟩,
      ⟨ηR, Δr, D, _, by rw [hnow], by rw [hchans], Tη, he', U, .done⟩, hvalidL⟩
  have hes' : ∀ e' ∈ esb, e'.chan ∉ (AsyncRaTT.Term.loc l).clockOf := by
    simpa [AsyncRaTT.Term.clockOf] using hes
  have hagree := V.later_ticked_after Ts (hTick σ hσ) hes'
  simp only [AsyncRaTT.Term.clockOf] at hagree
  by_cases hκ : e.chan ∈ l.clock
  · obtain ⟨a', σ₁, r₁, ε₁, RA, Advr, V'⟩ := V.later_adv_after Ts (hTick σ hσ) hes'
      (by simpa [AsyncRaTT.Term.clockOf] using hκ)
    obtain ⟨rfl, rfl⟩ := Adv.tail_inv Advr
    obtain ⟨A₄, v', b', L', s'', ha', hloc, hlook'', -, Vhd, Vtl⟩ := VRel.sig_def.mp V'
    simp only [MVal.loc, Subtype.mk.injEq, Term.loc.injEq] at hloc
    subst hloc
    obtain ⟨l'', rfl⟩ := Vtl.later_sig_loc hΔ
    have hflag' : s''.ticked = true := by
      simpa [MVal.ticked, MVal.tail, Term.ticked, hlook''] using hagree.mpr hκ
    refine Or.inr ⟨A₄, v', l'', σ₁, hκ, ha' ▸ RA, fun τ hτ => ?_⟩
    exact ⟨⟨τ, ηR' ✓[D'] ∅ ⧸ Δr'⟩, [], s'', hlook'', VRel.valueType hA Vhd, hflag',
      VRel.mono (A := .later (.sig A)) (W := ⟨σ₁, ηR' ✓[D'] ∅ ⧸ Δr'⟩)
        (W' := ⟨τ, ηR' ✓[D'] ∅ ⧸ Δr'⟩) ⟨hτ, AList.refl _, AList.refl _⟩ Vtl, .nil, by simp⟩
  -- not updated: kept, with its flag cleared
  · have hnt : (MVal.tail L₀).ticked ηR' e.chan = false := by
      rw [Bool.eq_false_iff]; exact fun h => hκ (hagree.mp h)
    obtain ⟨ηN, ηE, p, D₂, Δ₂, ε₂, -, -, -, -, -, Rupd, -, -, hlookup⟩ :=
      (hTick σ hσ).rizzo.processed hlook (hmem L₀ hL₀)
    have hkeep : ηR'.lookup L₀ = some { sg with ticked := false } := by
      rcases Update.processed_inv Rupd with ⟨-, hlook₂⟩ |
        ⟨-, l', ηN', D₃, Δ₃, s', -, -, hlook₂, -, -⟩
      · exact hlookup.trans hlook₂
      · have h : (MVal.tail L₀).ticked ηR' e.chan = true := by
          simp [MVal.ticked, MVal.tail, Term.ticked, hlookup.trans hlook₂, Sig.tickAt]
        rw [hnt] at h; cases h
    refine Or.inl ⟨hκ, fun τ hτ => ?_⟩
    refine ⟨Wb, esb ++ [e], { sg with ticked := false }, hkeep, hhd, rfl, V.down,
      Ts.snoc (hTick τ (hσ.trans hτ)), ?_⟩
    intro e' he'
    rcases List.mem_append.mp he' with he' | he'
    · exact hes e' he'
    · rcases List.mem_singleton.mp he' with rfl; exact hκ

/-- One time step for all outputs, from left to right. -/
lemma adeq_comps {Δ n ηR Δr ηR' Δr'} {D : (∅ : Heap).Disjoint ηR}
    {D' : ηR'.Disjoint (∅ : Heap)} {Wl : World} {e : AsyncRaTT.Event}
    (hΔ : Δ.ValueTypes)
    (Tη : ⊢[Δr] ηR ⦂now) (he : e.WellTyped Δ) (he' : ⊢[Δr] trEvent e ⦂Event)
    (U : ((∅ : Heap) ✓[D] ηR ⧸ Δr) [trEvent e]⇒* (ηR' ✓[D'] ∅ ⧸ Δr'))
    (hnow : Wl.ε.now = ηR) (hchans : Wl.ε.chans = Δr) :
    ∀ {As ls Ls vs bs}, AdeqComps Δ (n + 1) Wl As ls Ls vs bs →
      ∀ {σ : AsyncRaTT.Store}, (Wl.σ.gc.tick e.chan e.val).le σ →
      ∃ os ls' σ', AsyncRaTT.ReactSigs e.chan σ ls os ls' σ' ∧
        ∀ τ, σ'.le τ → AdeqComps Δ n ⟨τ, ηR' ✓[D'] ∅ ⧸ Δr'⟩ As ls' Ls
          (List.zipWith (fun o v => o.getD v) os vs) (os.map Option.isSome) := by
  intro As ls Ls vs bs C
  induction C with
  | nil => intro σ _; exact ⟨[], [], σ, .nil, fun _ _ => .nil⟩
  | cons hA I _ ih =>
    intro σ hσ
    rcases adeq_comp hΔ hA Tη he he' U hnow hchans hσ I with
      ⟨hno, hI⟩ | ⟨A₄, v', l', σ₁, hκ, E, hI⟩
    · obtain ⟨os, ls', σ', R, hC⟩ := ih hσ
      exact ⟨none :: os, _ :: ls', σ', .skip hno R,
        fun τ hτ => .cons hA (hI τ (R.incr.trans hτ)) (hC τ hτ)⟩
    · obtain ⟨os, ls', σ', R, hC⟩ := ih (hσ.trans E.incr)
      exact ⟨some v' :: os, l' :: ls', σ', .compute hκ E R,
        fun τ hτ => .cons hA (hI τ (R.incr.trans hτ)) (hC τ hτ)⟩

/-- One time step of the two machines. -/
lemma adeq_step {Δ n As ls ηA Ls ηR Δr vs bs} (hΔ : Δ.ValueTypes)
    (I : AdeqInv Δ (n + 1) As ls ηA Ls ηR Δr vs bs) (Tη : ⊢[Δr] ηR ⦂now) {e : AsyncRaTT.Event}
    (he : e.WellTyped Δ) (he' : ⊢[Δr] trEvent e ⦂Event) {r : MVal} {ηR' Δr'} :
    ReactStep (r, ηR, Δr) (trEvent e) (r, ηR', Δr') →
    ∃ os ls' ηA', AsyncRaTT.ReactStep (ls, ηA) e os (ls', ηA') ∧
      AdeqInv Δ n As ls' ηA' Ls ηR' Δr'
        (List.zipWith (fun o v => o.getD v) os vs) (os.map Option.isSome) := by
  intro R
  obtain ⟨Wl, hgc, hnow, hchans, C⟩ := I
  cases R with | react U =>
  have D₀ : ηR'.Disjoint (∅ : Heap) := by simp [AList.Disjoint]
  obtain ⟨os, ls', σ', RS, hC⟩ :=
    adeq_comps hΔ Tη he he' U hnow hchans C (σ := ηA.tick e.chan e.val)
      (by rw [hgc]; exact AsyncRaTT.Store.le.refl _)
  exact ⟨os, ls', σ'.gc, .react RS,
    ⟨⟨σ', ηR' ✓[D₀] ∅ ⧸ Δr'⟩, rfl, rfl, rfl, hC σ' (AsyncRaTT.Store.le.refl _)⟩⟩

--------------------------------------------
-- Adequacy                                --
--------------------------------------------

/-- A translated program's Rizzo machine accepts every well-typed input in
every reachable state. -/
lemma translate_productive {Δ T t} {e : AsyncRaTT.Event} {r : MVal} {ηR Δr τ} :
    ⊢[trChanCtx Δ] translate t ⦂ trTyp T → (translate t, trChanCtx Δ) [τ]⟹+ (r, ηR, Δr) →
    e.WellTyped Δ →
    (⊢[Δr] trEvent e ⦂Event) ∧ ∃ ηR' Δr', ReactStep (r, ηR, Δr) (trEvent e) (r, ηR', Δr') :=
  fun TT SR he => have hIsEvent : ⊢[Δr] trEvent e ⦂Event := IsEvent.le SR.incr_chans he.tr
  ⟨hIsEvent, Steps.productivity TT SR hIsEvent⟩

theorem adequacy_run {Δ T As t N} : Δ.ValueTypes → T.IsSigs As → AsyncRaTT.HasType Δ .nil t T →
    ∀ (es : List AsyncRaTT.Event), (∀ e ∈ es, e.WellTyped Δ) → es.length + 1 ≤ N →
    ∃ vs bs ls ηA, ∃ r : MVal, ∃ Ls ηR Δr,
      AsyncRaTT.Steps t es vs bs (ls, ηA) ∧
      (translate t, trChanCtx Δ) [es.map trEvent]⟹+ (r, ηR, Δr) ∧
      SigLocs r.val Ls ∧ AdeqInv Δ (N - es.length) As ls ηA Ls ηR Δr vs bs := by
  intro hΔ hSigs Ty
  have TT : ⊢[trChanCtx Δ] translate t ⦂ trTyp T := translate_typing Ty
  intro es
  induction es with
  | nil =>
    intro _ _
    obtain ⟨a', σ', r, ε', RA, RR, V⟩ := TRel_def.mp
      (fundamental_closed (m := N - 0) (W := ⟨.later ∅, (∅ : Store) ⧸ trChanCtx Δ⟩) Ty)
    obtain ⟨vs, ls, Ls, SV, SL, C⟩ := VRel.sigs hΔ hSigs V
    obtain ⟨⟨ηR, ηE, D⟩, Δr⟩ := ε'
    have hE : ηE = ∅ := (Eval.incr RR).store.earlier.symm
    subst hE
    have hu : ∀ L sg, (⟨σ', ηR ✓[D] ∅ ⧸ Δr⟩ : World).ε.now.lookup L = some sg →
        sg.ticked = false := by
      refine Eval.unticked RR (fun l s hs => ?_)
      rw [show AList.lookup l ((∅ ⧸ trChanCtx Δ).σN) = none from rfl] at hs
      cases hs
    refine ⟨vs, List.replicate vs.length false, ls, σ'.gc, r, Ls, ηR, Δr,
      .init (.init RA SV), .init (.init RR), SL,
      ⟨σ', ηR ✓[D] ∅ ⧸ Δr⟩, rfl, rfl, rfl, C.adeq hu⟩
  | cons e es' ih =>
    intro hes hlen
    simp only [List.length_cons] at hlen
    obtain ⟨vs, bs, ls, ηA, r, Ls, ηR, Δr, SA, SR, SL, I⟩ :=
      ih (fun e' h => hes e' (by simp [h])) (by omega)
    rw [show N - es'.length = (N - (e :: es').length) + 1 by simp; omega] at I
    obtain ⟨hIsEvent, ηR', Δr', RR⟩ := translate_productive TT SR (hes e (by simp))
    obtain ⟨os, ls', ηA', RAsync, I'⟩ :=
      adeq_step hΔ I (SR.preserve TT) (hes e (by simp)) hIsEvent RR
    exact ⟨_, _, ls', ηA', r, Ls, ηR', Δr', SA.react RAsync, SR.react hIsEvent RR, SL, I'⟩

/-- **Adequacy**: on well-typed inputs the Async RaTT machine does not get stuck,
and each Rizzo output carries the translation of the latest Async RaTT output
value, ticked exactly when Async RaTT produced one. -/
theorem translate_adequate {Δ T As t} {es : List AsyncRaTT.Event} : Δ.ValueTypes → T.IsSigs As →
    AsyncRaTT.HasType Δ .nil t T → (∀ e ∈ es, e.WellTyped Δ) →
    (∃ vs bs s, AsyncRaTT.Steps t es vs bs s) ∧
    ∀ vs bs s, AsyncRaTT.Steps t es vs bs s →
    ∀ (r : MVal) η Δ', (translate t, trChanCtx Δ) [es.map trEvent]⟹+ (r, η, Δ') →
      ∃ Ls, SigLocs r.val Ls ∧ HeapOut η Ls (vs.map translate) bs := by
  intro hΔ hSigs Ty hes
  obtain ⟨vs, bs, ls, ηA, r, Ls, ηR, Δr, SA, SR, SL, I⟩ :=
    adequacy_run (N := es.length + 1) hΔ hSigs Ty es hes (by omega)
  refine ⟨⟨vs, bs, (ls, ηA), SA⟩, ?_⟩
  intro vs' bs' s' SA' r' η Δ'' SR'
  obtain ⟨rfl, rfl, -⟩ := SA.determ SA'
  have hEq := SR.determ SR'
  simp only [Prod.mk.injEq] at hEq
  obtain ⟨rfl, rfl, rfl⟩ := hEq
  obtain ⟨Wl, -, hnow, -, C⟩ := I
  exact ⟨Ls, SL, hnow ▸ C.out⟩

/-- **Adequacy for runs**: each Rizzo output carries the latest Async RaTT output
on its channel, ticked exactly when the last output transition produced it. -/
theorem translate_run {Δ T As t es O Os s} : Δ.ValueTypes → T.IsSigs As →
    AsyncRaTT.HasType Δ .nil t T → (∀ e ∈ es, e.WellTyped Δ) → AsyncRaTT.Run t es (O :: Os) s →
    ∀ (r : MVal) η Δ', (translate t, trChanCtx Δ) [es.map trEvent]⟹+ (r, η, Δ') →
    ∃ Ls, SigLocs r.val Ls ∧ Ls.length = O.length ∧ ∀ i L, Ls[i]? = some L →
      ∃ sg, η.lookup L = some sg ∧
        (∀ v, es ≠ [] → O[i]? = some (some v) → sg.head.val = translate v ∧ sg.ticked = true) ∧
        (es = [] ∨ O[i]? = some none → ∃ v, AsyncRaTT.latestOut (O :: Os) i = some v ∧
          sg.head.val = translate v ∧ sg.ticked = false) := by
  intro hΔ hSigs Ty hes R r η Δ' SR
  obtain ⟨vs, bs, O', Os', St, hOs, hl, hbs⟩ := R.steps
  obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.mp hOs
  obtain ⟨Ls, SL, HO⟩ := (translate_adequate hΔ hSigs Ty hes).2 _ _ _ St r η Δ' SR
  obtain ⟨hLv, hLb⟩ := HO.length
  have hbO : bs.length = O.length := by split at hbs <;> simp [hbs]
  refine ⟨Ls, SL, hLb.symm.trans hbO, fun i L hL => ?_⟩
  have hiL := (List.getElem?_eq_some_iff.mp hL).1
  obtain ⟨sg, hlook, hhd, hfl⟩ := HO.getElem? hL
  have hiv : i < vs.length := by rw [← List.length_map (f := translate), hLv]; exact hiL
  rw [List.getElem?_map, ← hl i hiv, Option.map_eq_some_iff] at hhd
  obtain ⟨v, hv, hhd⟩ := hhd
  have hiO : i < O.length := by rw [← hbO, hLb]; exact hiL
  refine ⟨sg, hlook, fun v' hne hOv => ?_, fun hcase => ⟨v, hv, hhd.symm, ?_⟩⟩
  · obtain rfl : v = v' := by simpa [AsyncRaTT.latestOut, hOv] using hv.symm
    simp only [hne, ↓reduceIte] at hbs
    subst hbs
    exact ⟨hhd.symm, by simpa [hOv] using hfl.symm⟩
  · have hbi : bs[i]? = some false := by
      rcases hcase with rfl | hOn
      · simp [hbs, hiO]
      · have hOn : O[i] = none := by simpa [hiO] using hOn
        split at hbs <;> simp [hbs, hOn, hiO]
    rw [hbi, Option.some.injEq] at hfl
    exact hfl.symm

end ToRizzo
