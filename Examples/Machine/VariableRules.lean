import Examples.Machine.Newchan.Rules
import Examples.Machine.Keep

/-!
Counterexamples to rules stated at variables, at terms that `EqJ.subst` does not admit for
them. A rule that uses its variable more than once now holds at repeatable terms; at a term
that allocates a channel, the sides allocate a different number of times. A rule that uses
its variable at a later step holds at stable terms; at `head` of a signal that changes, the
sides read it at different steps.
-/

open Term Typ RizzoNotation

--------------------------------------------
-- A variable used twice now              --
--------------------------------------------

/-- `head_let` at `x := newchan`, with `c := (z, head xs)`: the right allocates twice. -/
theorem headLet_not_derivable :
    Refuted Δ_heads []
      [rz| (λ xs . (λ z . (z, head xs)) (head xs)) (newchan {𝟭} ::{ChanT} never)]
      [rz| (λ xs . (λ z . (z, head xs)) (newchan {𝟭})) (newchan {𝟭} ::{ChanT} never)] ChanT2 :=
  .of_shown (k := x₀) (p₁ := [0, 0]) (p₂ := [0, 1]) ⟨by eq_tc, by eq_tc⟩ (.var rfl)

/-- A pair of one new channel. -/
def Term.chanPair : Term := [rz| (λ c . (c, c)) (newchan {𝟭})]

/-- `prod_eta` at a pair of one new channel: the right allocates twice. -/
theorem prodEta_not_derivable :
    Refuted Δ_heads [] Term.chanPair [rz| (pr1 ~Term.chanPair, pr2 ~Term.chanPair)] ChanT2 :=
  .of_shown (k := x₀) (p₁ := [0, 0]) (p₂ := [0, 1])
    ⟨by heads_tc [Term.chanPair], by heads_tc [Term.chanPair]⟩ (.var rfl)

/-- A signal showing a new channel `c`, and `c` again from the first event on `κ₁` on. -/
def Term.chanSig : Term :=
  [rz| (λ c . c ::{ChanT} ((λ _ . c ::{ChanT} never) ▹ wait (chan κ₁))) (newchan {𝟭})]

/-- Shows the hole's first head next to its current one. -/
def Term.firstAndNowCtx : Term := [rz| h ⊢ (λ w . (head w ::{ChanT} never, w)) h]

/-- `sig_eta` at `chanSig`: on the right the head comes from one evaluation and the updates
from another, so after an event on `κ₁` the signal shows another channel. -/
theorem sigEta_not_derivable :
    Refuted Δ_heads [] Term.chanSig
      [rz| head ~Term.chanSig ::{ChanT} tail ~Term.chanSig] ChanT.sig :=
  .of_shown (k := Term.firstAndNowCtx) (τ := τ_one) (p₁ := [0, 0]) (p₂ := [0, 1])
    ⟨by heads_tc [Term.chanSig] using [HasType.fmapE],
      by heads_tc [Term.chanSig] using [HasType.fmapE]⟩
    (by heads_tc [Term.firstAndNowCtx])

/-- Shows `κ₂`, then `c` when the hole's `Ⓔ`-value fires with `c`. -/
def Term.showFiredCtx : Term := [rz| h ⊢ chan κ₂ ::{ChanT} ((λ c . c ::{ChanT} never) ▹ h)]

/-- `select_diag_fst` at `x := wait newchan`, with `f := λ _ . κ₁` and `g := λ _ . κ₂`. -/
def Term.selDiagFstL : Term :=
  .appE (.delay (Term.selFst [rz| λ _ . chan κ₁] [rz| λ _ . chan κ₂]))
    [rz| select (wait (newchan {𝟭})) (wait (newchan {𝟭}))]

def Term.selDiagFstR : Term := .appE (.delay [rz| λ _ . chan κ₂]) [rz| wait (newchan {𝟭})]

/-- An event on whichever of the left's two private channels is unpaired. -/
def selDiagFstStrategy : Strategy := .left 2 .stop fun _ => .left 3 .stop fun _ => .stop

/-- `select_diag_fst` at a term that allocates: the left waits on two private channels, the
right on one, so the environment can fire one of the left's alone, and `f` shows `κ₁`. -/
theorem selDiagFst_not_derivable :
    Refuted Δ_heads [] Term.selDiagFstL Term.selDiagFstR (Ⓔ ChanT) :=
  .of_game (k := Term.showFiredCtx) (σ := selDiagFstStrategy) (n := 1)
    ⟨by heads_tc [Term.selDiagFstL, Term.selFst], by heads_tc [Term.selDiagFstR]⟩
    (by heads_tc [Term.showFiredCtx] using [HasType.fmapE])

/-- Shows the channels of a pair of `in1`s, the hole bound first: a context substitutes the
term. -/
def Term.chanOfPairCtx : Term :=
  [rz| h ⊢ let p = h in
    (case pr1 p of in1 c . c | in2 _ . chan κ₁, case pr2 p of in1 c . c | in2 _ . chan κ₁)]

/-- `sum_eta` at `x := in1 newchan` and `t := (x, x)`: the left allocates twice. -/
theorem sumEtaDup_not_derivable :
    Refuted Δ_heads [] [rz| (in1 (newchan {𝟭}), in1 (newchan {𝟭}))]
      [rz| case in1 (newchan {𝟭}) of in1 y . (in1 y, in1 y) | in2 y . (in2 y, in2 y)]
      ((ChanT ⨁ 𝟭) ⨂ (ChanT ⨁ 𝟭)) :=
  .of_shown (k := Term.chanOfPairCtx) (p₁ := [0, 1]) (p₂ := [0, 0]) ⟨by eq_tc, by eq_tc⟩
    (by heads_tc [Term.chanOfPairCtx])

--------------------------------------------
-- A variable used at a later step        --
--------------------------------------------

/-- `κ₂`, then `κ₁`. -/
abbrev τ_21 : Events := [tick κ₁, tick κ₂]

/-- A signal of signals: its head is `s` until the first event on `κ₂`, then `false :: never`. -/
def Term.switchHead (s : Term) : Term :=
  [rz| ~s ::{BoolT.sig} ((λ _ . (false ::{BoolT} never) ::{BoolT.sig} never) ▹ wait (chan κ₂))]

/-- Binds the hole's signal of signals; shows the head of the signal that the hole's
`Ⓔ`-value delivers. -/
def Term.tailSelfHeadCtx : Term :=
  [rz| h ⊢ let xss = ~(Term.switchHead (Term.flipSig (wait (chan κ₁)))) in
    false ::{BoolT} ((λ s . head s ::{BoolT} never) ▹ h xss)]

lemma HasType.tailSelfHeadCtx {Δ : ChanCtx} : 𝟭 ∈ Δ.lookup κ₁ → 𝟭 ∈ Δ.lookup κ₂ →
    [BoolT.sig.sig ⟶ Ⓔ BoolT.sig] ⊢[Δ] Term.tailSelfHeadCtx ⦂ BoolT.sig := by
  intro hκ₁ hκ₂
  type_check [Term.tailSelfHeadCtx, Term.switchHead] using [HasType.flipSig, HasType.fmapE]

/-- `tail_self` at `x := head xss`, which is repeatable: the right reads `xss` when `tail`
fires, after `xss` changed its head. -/
theorem tailSelfHead_not_derivable :
    [xss : BoolT.sig.sig] ⊬[Δ_heads]
        tail (head xss) = delay (λ _ . head xss) ⧁ tail (head xss) ⦂ Ⓔ BoolT.sig :=
  .of_heads (τ := τ_21) (h₁ := in1 unit) (h₂ := in2 unit) ⟨by eq_tc, by eq_tc⟩
    (HasType.tailSelfHeadCtx rfl rfl)

/-- `xss` with head `true :: never` until the first event on `κ₂`. -/
def Term.trueThenFalse : Term := Term.switchHead [rz| true ::{BoolT} never]

/-- Binds the hole's function at the start and calls it at the first event on `κ₁`. -/
def Term.renewHeadCtx : Term :=
  [rz| h ⊢ let xss = ~Term.trueThenFalse in let g = h xss never in
    false ::{BoolT} ((λ _ . g unit ::{BoolT} never) ▹ wait (chan κ₁))]

/-- `renew_head` at `x := head xss`: the right reads `xss` when called. -/
theorem renewHead_not_derivable :
    [d : Ⓔ 𝟭, xss : BoolT.sig.sig] ⊬[Δ_heads]
        (λ w . λ u . head w) (~(Term.renew BoolT) (head xss) d) = λ u . head (head xss) ⦂
      𝟭 ⟶ BoolT :=
  .of_heads (k := Term.renewHeadCtx) (τ := τ_21) (h₁ := in1 unit) (h₂ := in2 unit)
    ⟨by type_check using [HasType.renew], by eq_tc⟩
    (by heads_tc [Term.renewHeadCtx, Term.trueThenFalse, Term.switchHead])

/-- The same for `zip`, with the head of `xss` as the first signal. -/
def Term.zipHeadLCtx : Term :=
  [rz| h ⊢ let xss = ~Term.trueThenFalse in let g = h xss (false ::{BoolT} never) in
    false ::{BoolT} ((λ _ . pr1 (g unit) ::{BoolT} never) ▹ wait (chan κ₁))]

/-- `zip_head` at `x := head xss`. -/
theorem zipHeadL_not_derivable :
    [ys : BoolT.sig, xss : BoolT.sig.sig] ⊬[Δ_heads]
        (λ w . λ u . head w) (~(Term.zip BoolT BoolT) (head xss) ys) =
          λ u . (head (head xss), head ys) ⦂ 𝟭 ⟶ BoolT ⨂ BoolT :=
  .of_heads (k := Term.zipHeadLCtx) (τ := τ_21) (h₁ := in1 unit) (h₂ := in2 unit)
    ⟨by type_check using [HasType.zip], by eq_tc⟩
    (by heads_tc [Term.zipHeadLCtx, Term.trueThenFalse, Term.switchHead])

/-- … and as the second. -/
def Term.zipHeadRCtx : Term :=
  [rz| h ⊢ let xss = ~Term.trueThenFalse in let g = h (false ::{BoolT} never) xss in
    false ::{BoolT} ((λ _ . pr2 (g unit) ::{BoolT} never) ▹ wait (chan κ₁))]

/-- `zip_head` at `y := head xss`. -/
theorem zipHeadR_not_derivable :
    [xss : BoolT.sig.sig, xs : BoolT.sig] ⊬[Δ_heads]
        (λ w . λ u . head w) (~(Term.zip BoolT BoolT) xs (head xss)) =
          λ u . (head xs, head (head xss)) ⦂ 𝟭 ⟶ BoolT ⨂ BoolT :=
  .of_heads (k := Term.zipHeadRCtx) (τ := τ_21) (h₁ := in1 unit) (h₂ := in2 unit)
    ⟨by type_check using [HasType.zip], by eq_tc⟩
    (by heads_tc [Term.zipHeadRCtx, Term.trueThenFalse, Term.switchHead])

/-- `keepS`'s left-hand side at `f := keepSPair`, `u := wait κ₂`, `x := true`,
`z := head es`. -/
def Term.keepSZL : Term :=
  [rz| es ⊢ (λ y . mapLeft (λ a . ~Term.keepSPair a y) ▹ select (wait (chan κ₂)) (tail y))
      (true ::{BoolT} head es)]

/-- Its right-hand side, which reads `head es` again in the branch `left`. -/
def Term.keepSZR : Term :=
  [rz| es ⊢ mapLeft (λ a . ~Term.keepSPair a (true ::{BoolT} head es)) ▹
      select (wait (chan κ₂)) (head es)]

/-- A side stored as the tail of `false :: _`, the kept signal taken out. -/
def Term.keepSStored (t : Term) : Term :=
  .sig BoolT (in2 unit) (.appE (.delay Term.keepSProj) t)

/-- `never`, and from the first event on `κ₁` on an `Ⓔ`-value that fires at the next event
on `κ₁` with `false :: never`. -/
def Term.keepSZEs : Term :=
  [rz| never ::{Ⓔ BoolT.sig}
    ((λ _ . ((λ _ . false ::{BoolT} never) ▹ wait (chan κ₁)) ::{Ⓔ BoolT.sig} never)
      ▹ wait (chan κ₁))]

def Term.keepSZCtx : Term := [rz| h ⊢ h ~Term.keepSZEs]

/-- The stored sides of `keepS` at `z := head es` differ: the left shows `true`, the right
`false`, as its new signal waits on the `Ⓔ`-value `es` holds at the event on `κ₂`. -/
theorem keepSZStored_not_derivable :
    Refuted Δ_heads [(Ⓔ BoolT.sig).sig] (Term.keepSStored Term.keepSZL)
      (Term.keepSStored Term.keepSZR) BoolT.sig :=
  .of_heads (k := Term.keepSZCtx) (τ := τ_121) (h₁ := in1 unit) (h₂ := in2 unit)
    ⟨by keep_tc [Term.keepSStored, Term.keepSZL, Term.keepSPair, Term.keepSProj],
      by keep_tc [Term.keepSStored, Term.keepSZR, Term.keepSPair, Term.keepSProj]⟩
    (by heads_tc [Term.keepSZCtx, Term.keepSZEs] using [HasType.fmapE])

/-- **`keepS` needs `z` stable**: at `z := head es` it fails even under ownership. -/
theorem keepSZ_not_owned :
    ¬ [(Ⓔ BoolT.sig).sig] ⊢[Δ_heads] Term.keepSZL ≗ Term.keepSZR ⦂ Ⓔ KeepSRes :=
  fun h => keepSZStored_not_derivable.not_derivable
    (Equality.EqJ.sig (.refl (.in2 .unit .unit)) (.own_appE (.delay HasType.keepSProj) h))

/-- Binds the hole's function at the start and calls it at the first event on `κ₁`. -/
def Term.sumEtaLaterCtx : Term :=
  [rz| h ⊢ let bs = ~(Term.flipSig (wait (chan κ₁))) in let g = h bs in
    false ::{BoolT} ((λ _ . g unit ::{BoolT} never) ▹ wait (chan κ₁))]

/-- `sum_eta` at `x := head bs` and `t := λ _ . x`: the left reads `bs` when called. -/
theorem sumEtaLater_not_derivable :
    [bs : BoolT.sig] ⊬[Δ_heads]
        λ _ . head bs = case head bs of in1 y . (λ _ . in1 y) | in2 y . (λ _ . in2 y) ⦂
      𝟭 ⟶ BoolT :=
  .of_heads (k := Term.sumEtaLaterCtx) (τ := τ_one) (h₁ := in1 unit) (h₂ := in2 unit)
    ⟨by eq_tc, by eq_tc⟩ (by heads_tc [Term.sumEtaLaterCtx] using [HasType.flipSig])
