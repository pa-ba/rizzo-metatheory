import Examples.Machine.Newchan.ChanRuns

/-!
Two programs that only an event whose value mentions an allocated
channel tells apart: they differ only when `select (wait x) (wait d)`
fires with `both`, i.e. when the environment sends the program's own
channel `d` back on `c` as `x`.
-/

open Term Typ RizzoNotation

/-- The channel `c`, the channel `d`, and a signal of channels. -/
abbrev SentBackT : Typ := Typ.chan ChanT ⨂ (ChanT ⨂ ChanT.sig)

/-- Allocates `c` and `d`; once `x` arrives on `c`, waits on
`select (wait x) (wait d)`, showing `Z d` on `both` and a new channel
otherwise. -/
def Term.sentBack (Z : Term) : Term :=
  [rz| let c = newchan {ChanT} in
       let d = newchan {𝟭} in
       (c, d, newchan {𝟭} ::{ChanT}
         ((λ x . newchan {𝟭} ::{ChanT}
            ((λ w . case w of left _ . newchan {𝟭} ::{ChanT} never
                            | right _ . newchan {𝟭} ::{ChanT} never
                            | both _ _ . ~Z d ::{ChanT} never)
              ▹ select (wait x) (wait d)))
          ▹ wait c))]

/-- Send `d` (`3`) on `c` (`2`), then an event on `3`. -/
def sentBackStrategy : Strategy := .send 2 2 3 3 (.both 3 3 .stop)

/-- The two programs are not equal: the environment sends `d` back on
`c`. -/
theorem sentBack_not_derivable :
    Refuted Δ_heads [] (Term.sentBack Term.sameFn)
      (Term.sentBack Term.freshFn) SentBackT :=
  .of_game (k := x₀) (σ := sentBackStrategy) (n := 2) ⟨by eq_tc, by eq_tc⟩ (.var rfl)

/-- Sending `κ₁` in place of `d` does not tell them apart… -/
theorem sentBack_other_chan :
    Reflect.gameF 1000 (.send 2 2 κ₁ κ₁ (.both 3 3 .stop)) 2
      (x₀.sub (Term.sentBack Term.sameFn)) (x₀.sub (Term.sentBack Term.freshFn)) Δ_heads =
      false := by
  rfl

/-- …nor does then sending the event on `κ₁`. -/
theorem sentBack_other_chan' :
    Reflect.gameF 1000 (.send 2 2 κ₁ κ₁ (.both κ₁ κ₁ .stop)) 2
      (x₀.sub (Term.sentBack Term.sameFn)) (x₀.sub (Term.sentBack Term.freshFn)) Δ_heads =
      false := by
  rfl
