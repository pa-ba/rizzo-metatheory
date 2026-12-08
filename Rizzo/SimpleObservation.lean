import Rizzo.Deterministic

/-!
Observing a Rizzo program whose value is a tuple of output signals, by
their heads and tick flags: Async RaTT's notion of output, used only by the
embedding of Async RaTT (`lean/AsyncRaTT`).
-/
------------
-- Traces --
------------

/-- A relation that determines its second argument determines the list it
relates pointwise. -/
private lemma forall₂_determ {α β} {R : α → β → Prop}
    (hR : ∀ a b b', R a b → R a b' → b = b') {l : List α} {bs bs' : List β} :
    List.Forall₂ R l bs → List.Forall₂ R l bs' → bs = bs' := by
  intro h
  induction h generalizing bs' with
  | nil => intro h'; cases h'; rfl
  | cons hab _ ih =>
    intro h'
    cases h' with
    | cons hab' htl' => rw [hR _ _ _ hab hab', ih htl']

/-- The observation `Obs` after every prefix of the input. Inputs and trace
are in reverse order (as in `Steps`), so prefixes are suffixes of `es`. -/
def Traces {E O} (Obs : List E → O → Prop) (es : List E) (os : List O) : Prop :=
  List.Forall₂ Obs es.tails os

lemma Traces.determ {E O} {Obs : List E → O → Prop}
    (hObs : ∀ es (o o' : O), Obs es o → Obs es o' → o = o') {es : List E} {os os' : List O} :
    Traces Obs es os → Traces Obs es os' → os = os' :=
  forall₂_determ (R := Obs) hObs

--------------------------------------------
-- The output signals of a machine value   --
--------------------------------------------

/-- The machine value `r` is a tuple of output signals at the locations `Ls`. -/
inductive SigLocs : Term → List Loc → Prop where
  | unit : SigLocs .unit []
  | loc : SigLocs (.loc L) [L]
  | pair : SigLocs r Ls → SigLocs r' Ls' → SigLocs (.pair r r') (Ls ++ Ls')

/-- The signals at `Ls` in `η` have heads `hs` and tick flags `bs`. -/
inductive HeapOut (η : Heap) : List Loc → List Term → List Bool → Prop where
  | nil : HeapOut η [] [] []
  | cons {L sg} : η.lookup L = some sg → HeapOut η Ls hs bs →
      HeapOut η (L :: Ls) (sg.head.val :: hs) (sg.ticked :: bs)

lemma SigLocs.determ {r : Term} {Ls Ls' : List Loc} :
    SigLocs r Ls → SigLocs r Ls' → Ls = Ls' := by
  intro h
  induction h generalizing Ls' with
  | unit | loc => intro h'; cases h'; rfl
  | pair _ _ ih₁ ih₂ =>
    intro h'
    cases h' with | pair h₁' h₂' => rw [ih₁ h₁', ih₂ h₂']

lemma HeapOut.determ {η : Heap} {Ls hs hs' bs bs'} :
    HeapOut η Ls hs bs → HeapOut η Ls hs' bs' → hs = hs' ∧ bs = bs' := by
  intro h
  induction h generalizing hs' bs' with
  | nil => intro h'; cases h'; exact ⟨rfl, rfl⟩
  | cons hl _ ih =>
    intro h'
    cases h' with
    | cons hl' h'' =>
      rw [hl] at hl'
      simp only [Option.some.injEq] at hl'
      subst hl'
      obtain ⟨rfl, rfl⟩ := ih h''
      exact ⟨rfl, rfl⟩

lemma HeapOut.length {η : Heap} {Ls hs bs} :
    HeapOut η Ls hs bs → hs.length = Ls.length ∧ bs.length = Ls.length := by
  intro h
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ ih => simp [ih.1, ih.2]

lemma HeapOut.getElem? {η : Heap} {Ls hs bs L} {i : Nat} : HeapOut η Ls hs bs → Ls[i]? = some L →
    ∃ sg, η.lookup L = some sg ∧ hs[i]? = some sg.head.val ∧ bs[i]? = some sg.ticked := by
  intro h
  induction h generalizing i with
  | nil => simp
  | cons hl _ ih =>
    cases i with
    | zero => intro hL; cases hL; exact ⟨_, hl, rfl, rfl⟩
    | succ i => exact ih

------------------------------------
-- Observations and output traces --
------------------------------------

/-- A run's observation: the heads and tick flags of its output signals. -/
def SigObserves (t : Term) (Δ : ChanCtx) (es : List Event)
    (o : List Term × List Bool) : Prop :=
  ∃ (r : MVal) (η : Heap) (Δ' : ChanCtx) (Ls : List Loc),
    (t, Δ) [es]⟹+ (r, η, Δ') ∧ SigLocs r.val Ls ∧ HeapOut η Ls o.1 o.2

lemma SigObserves.determ {t Δ es} {o o' : List Term × List Bool} :
    SigObserves t Δ es o → SigObserves t Δ es o' → o = o' := by
  rintro ⟨r, η, Δ', Ls, S, hL, hO⟩ ⟨r', η', Δ'', Ls', S', hL', hO'⟩
  have h := S.determ S'
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain rfl := hL.determ hL'
  obtain ⟨h₁, h₂⟩ := hO.determ hO'
  exact Prod.ext h₁ h₂

/-- The output trace of `t` on the input `es`. -/
def SigTrace (t : Term) (Δ : ChanCtx) : List Event → List (List Term × List Bool) → Prop :=
  Traces (SigObserves t Δ)

lemma SigTrace.determ {t Δ es} {os os' : List (List Term × List Bool)} :
    SigTrace t Δ es os → SigTrace t Δ es os' → os = os' :=
  Traces.determ (Obs := SigObserves t Δ) (fun _ _ _ => SigObserves.determ)
