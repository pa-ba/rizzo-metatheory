import Examples.Machine.HeadRuns
import Examples.Machine.TailSig
import Rizzo.Equality.Derived

/-!
Counterexamples to the unsound variants of `keep` and of the owned-equality
rule `keepS`. A variant under ownership is refuted through the signal
equation `false :: L = false :: R` (`EqJ.sig`). Most instances keep
`y := tail (true :: tT)` with `a := wait κ₂`: after the first event on `κ₁`
the kept `tail l` never fires again, but a signal allocated later does.
-/

open Term Typ RizzoNotation

/-- Types the sides of the refutations, unfolding the given definitions. -/
macro "keep_tc" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| heads_tc [$ts,*] using [HasType.fmapE, HasType.mapLeft])

/-- `(λ _ . b) Y`: the left-hand side of β at `Y`. -/
def Term.betaL (b Y : Term) : Term := app (lam b) Y

/-- `b[Y/y]`: the right-hand side of β at `Y`. -/
def Term.betaR (b Y : Term) : Term := b.inst 0 Y

lemma HasType.betaR {Γ Δ b Y A B} :
    (A :: Γ) ⊢[Δ] b ⦂ B → Γ ⊢[Δ] Y ⦂ A → Γ ⊢[Δ] Term.betaR b Y ⦂ B :=
  HasType.inst (Γ₁ := [])

-----------------------------
-- `keep` as an equation   --
-----------------------------

/-- The body of an instance of `keep`, at `a := wait κ₂` and `m := true :: y`. -/
def Term.keepEqB : Term :=
  [rz| y ⊢ (λ w . case w of
          left x . true ::{BoolT} y
        | right z . z
        | both _ v . v) ▹ select (wait (chan κ₂)) y]

/-- Its left-hand side, at `y := tail (true :: tT)`. -/
def Term.keepEqL : Term := Term.betaL Term.keepEqB Term.tailTrue

/-- Its right-hand side: a new `tail (true :: tT)` in the branch `left`. -/
def Term.keepEqR : Term := Term.betaR Term.keepEqB Term.tailTrue

/-- As stored tails the two sides are an instance of `keep_cont`, hence derivable. -/
theorem keepEq_stored :
    ⊢[Δ_heads] [rz| false ::{BoolT} ~Term.keepEqL] =
      [rz| false ::{BoolT} ~Term.keepEqR] ⦂ BoolT.sig := by
  refine Equality.EqJ.sig (.refl ?Th) (Equality.keep_cont (B := 𝟭) (.sum .unit .unit) .unit
    (.sig (.sum .unit .unit)) ?Ts ?Tt (.in1 .unit) (.appE .delay (.wait .chan)) ?Ta ?Tm ?Tr ?Tq ?Va ?Vm
    ?Vm₁ ?Vm₂ ?Vr₁ ?Vr₂ ?Vr₃ ?Vq₁ ?Vq₂)
  case Tt => heads_tc [Term.tailSigT]
  case Th | Ts | Ta | Tm | Tr | Tq => heads_tc
  all_goals usage_tac

/-- The program of `TailSig.lean` over a variable `e`: becomes `true :: e` at the first event on `κ₁`. -/
def Term.keepEqCtx : Term := Term.tailSigCtx (Term.var 0)

lemma HasType.keepEqCtx {Δ : ChanCtx} :
    𝟭 ∈ Δ.lookup κ₁ → [Ⓔ BoolT.sig] ⊢[Δ] Term.keepEqCtx ⦂ BoolT.sig := by
  intro hκ₁
  type_check [Term.keepEqCtx, Term.tailSigCtx]

/-- `keep` fails as an equation: the program waits on the event only after `tT` has ticked.
The left shows `true`, as the kept `tail l` follows `l`, which is updated only once; the
right `false`, as the signal allocated in `left` is updated at the last event. -/
theorem keepEq_not_derivable :
    Refuted Δ_heads [] Term.keepEqL Term.keepEqR (Ⓔ BoolT.sig) :=
  .of_heads (τ := τ_121) (h₁ := in1 unit) (h₂ := in2 unit)
    ⟨by keep_tc [Term.keepEqL, Term.keepEqB],
      .betaR (A := Ⓔ BoolT.sig) (by keep_tc [Term.keepEqB]) (by keep_tc [])⟩
    (HasType.keepEqCtx rfl)

-------------------------------------
-- `t` not stable                  --
-------------------------------------

/-- `tail (true :: t)` for a `t` that reads the context's signal `W`. -/
def Term.keepNonStableY : Term :=
  [rz| W ⊢ tail (true ::{BoolT} (case head W of in1 u . ~Term.tailSigT | in2 u . never))]

/-- The left-hand side of `keep` at that `t`. -/
def Term.keepNonStableL : Term := Term.betaL Term.keepEqB Term.keepNonStableY

/-- Its right-hand side, which evaluates `t` again in the branch `left`. -/
def Term.keepNonStableR : Term := Term.betaR Term.keepEqB Term.keepNonStableY

/-- Applies the hole to a signal that is `false` until the first event on `κ₁`, then `true`. -/
def Term.keepNonStableCtx : Term := [rz| h ⊢ h ~(flipSig (wait (chan κ₁)))]

lemma HasType.keepNonStableCtx {Δ : ChanCtx} :
    𝟭 ∈ Δ.lookup κ₁ → [BoolT.sig ⟶ BoolT.sig] ⊢[Δ] Term.keepNonStableCtx ⦂ BoolT.sig := by
  intro hκ₁
  type_check [Term.keepNonStableCtx] using [HasType.flipSig]

/-- `keep` needs `t` stable: the right-hand side re-evaluates `t` after its signal changed.
The left shows `true`, as `l` stores `never`, what `t` was at the start; the right `false`,
as `t` is `tT` in the branch `left`, fired by the last event. -/
theorem keepNonStable_not_derivable :
    Refuted Δ_heads [BoolT.sig] (sig BoolT (in2 unit) Term.keepNonStableL)
      (sig BoolT (in2 unit) Term.keepNonStableR) BoolT.sig :=
  .of_heads (τ := τ_121) (h₁ := in1 unit) (h₂ := in2 unit)
    ⟨by keep_tc [Term.keepNonStableL, Term.keepEqB, Term.keepNonStableY],
      .sig (.in2 .unit .unit) (.betaR (A := Ⓔ BoolT.sig) (by keep_tc [Term.keepEqB])
        (by keep_tc [Term.keepNonStableY]))⟩
    (HasType.keepNonStableCtx rfl)

---------------------------------------------
-- The copy in the branch where `y` fired  --
---------------------------------------------

/-- The body of `keep` with `true :: y` in the branch `right`, where `y` has fired. -/
def Term.keepFiredB : Term :=
  [rz| y ⊢ (λ w . case w of
          left x . false ::{BoolT} never
        | right z . true ::{BoolT} y
        | both _ z . z) ▹ select (wait (chan κ₂)) y]

def Term.keepFiredL : Term := Term.betaL Term.keepFiredB Term.tailTrue

/-- The right-hand side: a new `tail (true :: tT)` in the branch `right`. -/
def Term.keepFiredR : Term := Term.betaR Term.keepFiredB Term.tailTrue

/-- `keep` fails in the branch where `y` fired: a new `s :: t` does not follow the updated `l`.
The left shows `true`, as `tail l` follows `l`, updated to `false :: never` when `y` fired;
the right `false`, as the new signal waits for `tT` again, fired by the second event. -/
theorem keepFiredBranch_not_derivable :
    Refuted Δ_heads [] (sig BoolT (in2 unit) Term.keepFiredL)
      (sig BoolT (in2 unit) Term.keepFiredR) BoolT.sig :=
  .of_heads (k := Term.var 0) (τ := τ_two) (h₁ := in1 unit) (h₂ := in2 unit)
    ⟨by keep_tc [Term.keepFiredL, Term.keepFiredB],
      .sig (.in2 .unit .unit) (.betaR (A := Ⓔ BoolT.sig) (by keep_tc [Term.keepFiredB])
        (by keep_tc []))⟩ (.var rfl)

-------------------------
-- No `select`         --
-------------------------

/-- The continuation of `a := wait κ₂` alone, keeping `y` as the tail of `true :: y`. -/
def Term.keepNoSelB : Term := [rz| y ⊢ (λ _ . true ::{BoolT} y) ▹ wait (chan κ₂)]

def Term.keepNoSelL : Term := Term.betaL Term.keepNoSelB Term.tailTrue

/-- The right-hand side, with a new `tail (true :: tT)`. -/
def Term.keepNoSelR : Term := Term.betaR Term.keepNoSelB Term.tailTrue

/-- `keep` needs the `select`: without it `y` may fire before `a` does. The left shows
`true`, as `y` fired before `wait κ₂` and `l` is not updated again; the right `false`, as
the signal allocated at the event on `κ₂` is updated at the last event. -/
theorem keepNoSelect_not_derivable :
    Refuted Δ_heads [] (sig BoolT (in2 unit) Term.keepNoSelL)
      (sig BoolT (in2 unit) Term.keepNoSelR) BoolT.sig :=
  .of_heads (k := Term.var 0) (τ := τ_121) (h₁ := in1 unit) (h₂ := in2 unit)
    ⟨by keep_tc [Term.keepNoSelL, Term.keepNoSelB],
      .sig (.in2 .unit .unit) (.betaR (A := Ⓔ BoolT.sig) (by keep_tc [Term.keepNoSelB])
        (by keep_tc []))⟩ (.var rfl)

-----------------------------------------------
-- `t` in place of a new `tail (s :: t)`     --
-----------------------------------------------

/-- The body of `keep` with an `m` that uses `y` now but holds it until the next event on `κ₂`. -/
def Term.keepByTB : Term :=
  [rz| y ⊢ (λ w . case w of
          left x . (λ y' . true ::{BoolT}
                  (delay (λ _ . true ::{BoolT} y') ⧁ wait (chan κ₂))) y
        | right z . z
        | both _ z . z) ▹ select (wait (chan κ₂)) y]

def Term.keepByTL : Term := Term.betaL Term.keepByTB Term.tailTrue

/-- The right-hand side with `tT` itself for `y` in the branch `left`. -/
def Term.keepByTR : Term :=
  [rz| (λ w . case w of
          left x . (λ y' . true ::{BoolT}
                  (delay (λ _ . true ::{BoolT} y') ⧁ wait (chan κ₂))) ~Term.tailSigT
        | right z . z
        | both _ b . b) ▹ select (wait (chan κ₂)) ~Term.tailTrue]

/-- `κ₂`, `κ₁`, `κ₂`, `κ₁`. -/
abbrev τ_keepByT : Events := [tick κ₁, tick κ₂, tick κ₁, tick κ₂]

/-- `keep` needs a new `tail (s :: t)`, not `t`: `t` goes on firing where `tail l` stops.
The left shows `true`, as the tail becomes `tail l` after `l` was updated, and never fires;
the right `false`, as the tail becomes `tT`, which fires at the last event. -/
theorem keepByT_not_derivable :
    Refuted Δ_heads [] (sig BoolT (in2 unit) Term.keepByTL)
      (sig BoolT (in2 unit) Term.keepByTR) BoolT.sig :=
  .of_heads (k := Term.var 0) (τ := τ_keepByT) (h₁ := in1 unit) (h₂ := in2 unit)
    ⟨by keep_tc [Term.keepByTL, Term.keepByTB], by keep_tc [Term.keepByTR]⟩ (.var rfl)

---------------------------------------------
-- `y` used later in the branch `left`     --
---------------------------------------------

/-- The body of `keep` with an `m` that uses `y` only at the next event on `κ₂`. -/
def Term.keepLaterB : Term :=
  [rz| y ⊢ (λ w . case w of
          left x . true ::{BoolT} (delay (λ _ . true ::{BoolT} y) ⧁ wait (chan κ₂))
        | right z . z
        | both _ z . z) ▹ select (wait (chan κ₂)) y]

def Term.keepLaterL : Term := Term.betaL Term.keepLaterB Term.tailTrue

/-- Its right-hand side: `tail (true :: tT)` is evaluated only at that event. -/
def Term.keepLaterR : Term := Term.betaR Term.keepLaterB Term.tailTrue

/-- `keep` needs `y` used now in `left`: by a later tick `y` may have fired. The left shows
`true`, as the tail becomes `tail l` after `l` was updated; the right `false`, as the signal
allocated at the second event on `κ₂` is updated at the last. -/
theorem keepLater_not_derivable :
    Refuted Δ_heads [] (sig BoolT (in2 unit) Term.keepLaterL)
      (sig BoolT (in2 unit) Term.keepLaterR) BoolT.sig :=
  .of_heads (k := Term.var 0) (τ := τ_keepByT) (h₁ := in1 unit) (h₂ := in2 unit)
    ⟨by keep_tc [Term.keepLaterL, Term.keepLaterB],
      .sig (.in2 .unit .unit) (.betaR (A := Ⓔ BoolT.sig) (by keep_tc [Term.keepLaterB])
        (by keep_tc []))⟩ (.var rfl)

-------------------------
-- A relational rule   --
-------------------------

/-- `(λ y . k ▹ select (wait κ₂) y) Y`; in `left`, `y` is used now by a function that keeps it. -/
def Term.keepRel (Y : Term) : Term :=
  [rz| (λ y . (λ w . case w of
          left x . true ::{BoolT} (λ e . delay (λ _ . true ::{BoolT} e) ⧁ e) y
        | right z . z
        | both _ z . z) ▹ select (wait (chan κ₂)) y) ~Y]

/-- `κ₂`, `κ₁`, `κ₁`. -/
abbrev τ_keepRel : Events := [tick κ₁, tick κ₁, tick κ₂]

/-- A relational `keep` is unsound: from `tail (true :: tT) ≗ tT` it would give this equation.
With `tail (true :: tT)` the run shows `true`, as `y` becomes the tail and follows `l`; with
`tT` it shows `false`, as `tT` fires again at the second event on `κ₁`. -/
theorem keepRelational_not_derivable :
    Refuted Δ_heads [] (sig BoolT (in2 unit) (Term.keepRel Term.tailTrue))
      (sig BoolT (in2 unit) (Term.keepRel Term.tailSigT)) BoolT.sig :=
  .of_heads (k := Term.var 0) (τ := τ_keepRel) (h₁ := in1 unit) (h₂ := in2 unit)
    ⟨by keep_tc [Term.keepRel], by keep_tc [Term.keepRel]⟩ (.var rfl)

-----------------------------
-- The rule `keepS`        --
-----------------------------

/-- The body of an instance of `keepS`, at `a := wait κ₂` and `m := y`. -/
def Term.keepSB : Term :=
  [rz| y ⊢ (λ w . case w of
          left x . y
        | right z . z
        | both _ v . v) ▹ select (wait (chan κ₂)) (tail y)]

/-- Its left-hand side, at `y := true :: tT`. -/
def Term.keepSEqL : Term := Term.betaL Term.keepSB (sig BoolT (in1 unit) Term.tailSigT)

/-- Its right-hand side: a new `true :: tT` in the branch `left`. -/
def Term.keepSEqR : Term := Term.betaR Term.keepSB (sig BoolT (in1 unit) Term.tailSigT)

/-- `keepS` fails as an equation: the program waits on the event only after `tT` updated `l`.
The left shows `false`, as `l` was updated at the event on `κ₁`, before the program waited;
the right `true`, as the signal allocated in `left` holds `true`. -/
theorem keepSEq_not_derivable :
    Refuted Δ_heads [] Term.keepSEqL Term.keepSEqR (Ⓔ BoolT.sig) :=
  .of_heads (τ := τ_heads) (h₁ := in2 unit) (h₂ := in1 unit)
    ⟨by keep_tc [Term.keepSEqL, Term.keepSB],
      .betaR (A := BoolT.sig) (by keep_tc [Term.keepSB]) (by keep_tc [])⟩
    (HasType.keepEqCtx rfl)

/-- `head W :: never`, whose head reads the context's signal `W`. -/
def Term.keepSNonStableY : Term := [rz| W ⊢ head W ::{BoolT} never]

/-- The left-hand side of `keepS` at that signal. -/
def Term.keepSNonStableL : Term := Term.betaL Term.keepSB Term.keepSNonStableY

/-- Its right-hand side, which reads `head W` again in the branch `left`. -/
def Term.keepSNonStableR : Term := Term.betaR Term.keepSB Term.keepSNonStableY

/-- `keepS` needs `s` stable: the right-hand side re-reads a head that has changed. The left
shows `false`, `head W` read at the start; the right `true`, `head W` read after `W` became
`true`. -/
theorem keepSNonStable_not_derivable :
    Refuted Δ_heads [BoolT.sig] (sig BoolT (in2 unit) Term.keepSNonStableL)
      (sig BoolT (in2 unit) Term.keepSNonStableR) BoolT.sig :=
  .of_heads (τ := τ_heads) (h₁ := in2 unit) (h₂ := in1 unit)
    ⟨by keep_tc [Term.keepSNonStableL, Term.keepSB, Term.keepSNonStableY],
      .sig (.in2 .unit .unit) (.betaR (A := BoolT.sig) (by keep_tc [Term.keepSB])
        (by keep_tc [Term.keepSNonStableY]))⟩
    (HasType.keepNonStableCtx rfl)


--------------------------------------------
-- The rule `keepS` itself                --
--------------------------------------------

/-! The rule's instance at `f := λ a y . (a, y)` returns `left (a, y)` in the branch `left`;
`Term.keepSProj` takes the kept signal out again. The runs are those above. -/

/-- The pairing `λ a y . (a, y)`, for `f`. -/
def Term.keepSPair : Term := [rz| λ a y . (a, y)]

/-- What the `Ⓔ`-value of the instance delivers. -/
abbrev KeepSRes : Typ := ((𝟭 ⨂ BoolT.sig) ⨁ BoolT.sig) ⨁ (𝟭 ⨂ BoolT.sig)

/-- The signal the `Ⓔ`-value delivers: the kept one in `left`, otherwise what fired. -/
def Term.keepSProj : Term :=
  [rz| λ w . case w of left xy . pr2 xy | right z . z | both _ z . z]

lemma HasType.keepSProj {Γ Δ} : Γ ⊢[Δ] Term.keepSProj ⦂ (KeepSRes ⟶ BoolT.sig) := by
  type_check [Term.keepSProj]

/-- The rule's left-hand side at `u := wait κ₂`, `x := true` and `z := tT`. -/
def Term.keepSAxL : Term :=
  [rz| (λ y . mapLeft (λ a . ~Term.keepSPair a y) ▹ select (wait (chan κ₂)) (tail y))
    (true ::{BoolT} ~Term.tailSigT)]

/-- Its right-hand side: a new `true :: tT` in the branch `left`. -/
def Term.keepSAxR : Term :=
  [rz| mapLeft (λ a . ~Term.keepSPair a (true ::{BoolT} ~Term.tailSigT)) ▹
    select (wait (chan κ₂)) ~Term.tailSigT]

/-- Under ownership the two sides are an instance of `keepS` at the stable `true` and `tT`. -/
theorem keepSAxEq_own :
    ⊢[Δ_heads] Term.keepSAxL ≗ Term.keepSAxR ⦂ Ⓔ KeepSRes := by
  have hκ₂ : 𝟭 ∈ Δ_heads.lookup κ₂ := rfl
  exact Equality.EqJ.instantiate (Γ := [])
    (σ := [Term.tailSigT, in1 unit, wait (chan κ₂), Term.keepSPair])
    (Γ₀ := [Ⓔ BoolT.sig, BoolT, Ⓔ 𝟭, 𝟭 ⟶ BoolT.sig ⟶ (𝟭 ⨂ BoolT.sig)]) (Ctx.Closed.of_wfB rfl)
    (Equality.EqJ.keepS (f := Term.var 3) (u := Term.var 2) (x := 1) (z := 0) (by solve_wf) .unit
      (by solve_wf) (.var rfl) (.var rfl) (.var rfl) (.var rfl))
    (.stable (by type_check [Term.tailSigT]) (.of_dup rfl)
      (.stable (by type_check) (.of_dup rfl)
        (.stable (.wait (.chan hκ₂)) (.of_dup rfl)
          (.stable (by type_check [Term.keepSPair]) (.of_dup rfl) trivial))))

/-- The program of `TailSig.lean`, with the kept signal taken out of the hole's event. -/
def Term.keepSAxCtx : Term := Term.tailSigCtx [rz| h ⊢ ~Term.keepSProj ▹ h]

lemma HasType.keepSAxCtx {Δ : ChanCtx} : 𝟭 ∈ Δ.lookup κ₁ →
    [Ⓔ KeepSRes] ⊢[Δ] Term.keepSAxCtx ⦂ BoolT.sig := by
  intro hκ₁
  type_check [Term.keepSAxCtx, Term.tailSigCtx] using [HasType.fmapE, HasType.keepSProj]

/-- The rule `keepS` fails as an equation: the program waits on the event only after `tT`
updated `l`. The sides show `false` and `true`, as in `keepSEq_not_derivable`. -/
theorem keepSAxEq_not_derivable :
    Refuted Δ_heads [] Term.keepSAxL Term.keepSAxR (Ⓔ KeepSRes) :=
  .of_heads (τ := τ_heads) (h₁ := in2 unit) (h₂ := in1 unit)
    ⟨by keep_tc [Term.keepSAxL, Term.keepSPair], by keep_tc [Term.keepSAxR, Term.keepSPair]⟩
    (HasType.keepSAxCtx rfl)

/-- The rule's left-hand side under `keepSProj ▹`, at `x := head W` and `z := never`. -/
def Term.keepSAxNonStableL : Term :=
  [rz| W ⊢ false ::{BoolT} (~Term.keepSProj ▹
    ((λ y . mapLeft (λ a . ~Term.keepSPair a y) ▹ select (wait (chan κ₂)) (tail y))
      (head W ::{BoolT} never)))]

/-- Its right-hand side, which reads `head W` again in the branch `left`. -/
def Term.keepSAxNonStableR : Term :=
  [rz| W ⊢ false ::{BoolT} (~Term.keepSProj ▹
    (mapLeft (λ a . ~Term.keepSPair a (head W ::{BoolT} never)) ▹ select (wait (chan κ₂)) never))]

/-- The rule `keepS` needs `x` stable; the runs are those of `keepSNonStable_not_derivable`. -/
theorem keepSAxNonStable_not_derivable :
    Refuted Δ_heads [BoolT.sig] Term.keepSAxNonStableL Term.keepSAxNonStableR BoolT.sig :=
  .of_heads (τ := τ_heads) (h₁ := in2 unit) (h₂ := in1 unit)
    ⟨by keep_tc [Term.keepSAxNonStableL, Term.keepSPair, Term.keepSProj],
      by keep_tc [Term.keepSAxNonStableR, Term.keepSPair, Term.keepSProj]⟩
    (HasType.keepNonStableCtx rfl)
