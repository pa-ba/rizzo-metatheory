import Examples.WellTyped.SignalCombinators
import Examples.WellTyped.Simple

/-!
A small GUI program, well-typed in Rizzo's core calculus.
-/

open Term Typ RizzoNotation

variable {Γ : Ctx} {Δ : ChanCtx} {H : HeapTy} {A B : Typ}


----------------------------------------------------------------------
-- Layout = horizontal | vertical
----------------------------------------------------------------------

abbrev LayoutTy : Typ := 𝟭 ⨁ 𝟭

abbrev Term.horizontal : Term := in1 unit
abbrev Term.vertical : Term := in2 unit

lemma HasType.horizontal : Γ ⊢[Δ, H] horizontal ⦂ LayoutTy := by
  type_check [Term.horizontal]

lemma HasType.vertical : Γ ⊢[Δ, H] vertical ⦂ LayoutTy := by
  type_check [Term.vertical]

----------------------------------------------------------------------
-- Button = mkButton (Sig String) (Sig Colour) (Chan 1)
-- TF     = mkTF     (Sig String) (Sig Colour) (Chan String)
--   where  String = List Nat,  Colour = Nat,  Black = 0
----------------------------------------------------------------------

abbrev StringTy : Typ := ListTy NatTy
abbrev ColourTy : Typ := NatTy

abbrev ButtonTy : Typ := Typ.sig StringTy ⨂ Typ.sig ColourTy ⨂ Typ.chan 𝟭
abbrev TFTy : Typ := Typ.sig StringTy ⨂ Typ.sig ColourTy ⨂ Typ.chan StringTy

/-- simpleButton txt = mkButton (const txt) (const Black) chan -/
termdef Term.simpleButton : Term :=
  λ txt . (const {StringTy} txt,
           const {ColourTy} zero,
           newchan {𝟭})

lemma HasType.simpleButton : Γ ⊢[Δ, H] simpleButton ⦂ StringTy ⟶ ButtonTy := by
  type_check [Term.simpleButton] using [HasType.const]

/-- onClick (mkButton _ _ k) = mkSig (wait k)     (k = pr2 (pr2 btn)) -/
termdef Term.onClick : Term :=
  λ (_, _, k) . mkSig {𝟭} (wait k)

lemma HasType.onClick : Γ ⊢[Δ, H] onClick ⦂ ButtonTy ⟶ Ⓔ (Typ.sig 𝟭) := by
  type_check [Term.onClick] using [HasType.mkSig]

/-- simpleTF txt = let k = chan in mkTF (txt :: mkSig (wait k)) (const Black) k -/
termdef Term.simpleTF : Term :=
  λ txt . let k = newchan {StringTy} in
    (txt ::{StringTy} (mkSig {StringTy} (wait k)),
     const {ColourTy} zero, k)

lemma HasType.simpleTF : Γ ⊢[Δ, H] simpleTF ⦂ StringTy ⟶ TFTy := by
  type_check [Term.simpleTF] using [HasType.mkSig, HasType.const]

----------------------------------------------------------------------
-- colourButton : Button
--   colourButton = let c = chan in
--     mkButton (const "click me") (Black :: (const Red @ wait c)) c
----------------------------------------------------------------------

termdef Term.colourButton : Term :=
  let c = newchan {𝟭} in
    (const {StringTy} (consL {NatTy} zero (nilL NatTy)),
     zero ::{ColourTy}
       (const {ColourTy} (succ zero) @ wait c),
     c)

lemma HasType.colourButton : Γ ⊢[Δ, H] colourButton ⦂ ButtonTy := by
  type_check [Term.colourButton] using
    [HasType.atOp, HasType.const, HasType.consL, HasType.nilL]

----------------------------------------------------------------------
-- Widget = stack Layout (Sig (List Widget)) | button Button | textfield TF
----------------------------------------------------------------------

abbrev WidgetF : Typ :=
  (LayoutTy ⨂ Typ.sig (ListTy α₁)) ⨁ (ButtonTy ⨁ TFTy)

abbrev WidgetTy : Typ := μ WidgetF

termabbrev Term.stack : Term := λ layout children . cons {WidgetF} (in1 (layout, children))
termabbrev Term.button : Term := λ b . cons {WidgetF} (in2 (in1 b))
termabbrev Term.textfield : Term := λ tf . cons {WidgetF} (in2 (in2 tf))

lemma HasType.stack :
    Γ ⊢[Δ, H] stack ⦂ LayoutTy ⟶ (ListTy WidgetTy).sig ⟶ WidgetTy := by
  type_check [Term.stack]

lemma HasType.button : Γ ⊢[Δ, H] button ⦂ ButtonTy ⟶ WidgetTy := by
  type_check [Term.button]

lemma HasType.textfield : Γ ⊢[Δ, H] textfield ⦂ TFTy ⟶ WidgetTy := by
  type_check [Term.textfield]

----------------------------------------------------------------------
-- recW : (WidgetF[Widget × B] → B) → Widget → B, the recursor for widgets
----------------------------------------------------------------------

termdef Term.recW (B : Typ) : Term := λ s w . recur {WidgetF} {B} (p . s p) w

lemma HasType.recW : B.Closed →
    Γ ⊢[Δ, H] recW B ⦂ (WidgetF.sub (WidgetTy ⨂ B) ⟶ B) ⟶ WidgetTy ⟶ B := by
  intro hB; type_check [Term.recW]

----------------------------------------------------------------------
-- countW : Widget → Nat, the number of widgets currently shown
----------------------------------------------------------------------

termdef Term.countW : Term :=
  λ w . recur {WidgetF} {NatTy} (p .
    case p of in1 (_, chs) . succ (sumSnd {WidgetTy} (head chs)) | in2 _ . succ zero) w

lemma HasType.countW : Γ ⊢[Δ, H] countW ⦂ WidgetTy ⟶ NatTy := by
  type_check [Term.countW] using [HasType.sumSnd]

----------------------------------------------------------------------
-- newField : 1 → Widget
-- newField _ = textfield (simpleTF "")
----------------------------------------------------------------------

termdef Term.newField : Term := λ _ . textfield (simpleTF (nilL NatTy))

lemma HasType.newField : Γ ⊢[Δ, H] newField ⦂ 𝟭 ⟶ WidgetTy := by
  type_check [Term.newField] using [HasType.textfield, HasType.simpleTF, HasType.nilL]

----------------------------------------------------------------------
-- btn : Button
-- btn = simpleButton "Add"
--
-- newWidgets : Ⓔ (Sig Widget)
-- newWidgets = map newField |> onClick btn
--
-- allWidgets : Sig (List Widget)
-- allWidgets = scanAwait snoc [button btn] newWidgets
--
-- gui : Widget
-- gui = stack vertical allWidgets
--
-- The definitions are `let`s, so that `btn` is evaluated once: the
-- button shown is the button whose clicks add a text field.
----------------------------------------------------------------------

termdef Term.gui : Term :=
  let btn = simpleButton (consL {NatTy} zero (nilL NatTy)) in
  let newWidgets = map {WidgetTy} newField ▹ (onClick btn) in
  let allWidgets =
    scanAwait {ListTy WidgetTy} (snoc WidgetTy)
      (consL {WidgetTy} (button btn) (nilL WidgetTy)) newWidgets in
  stack vertical allWidgets

lemma HasType.gui : Γ ⊢[Δ, H] gui ⦂ WidgetTy := by
  type_check [Term.gui] using
    [HasType.stack, HasType.vertical, HasType.scanAwait, HasType.snoc, HasType.consL,
     HasType.button, HasType.nilL, HasType.fmapE, HasType.map, HasType.newField,
     HasType.onClick, HasType.simpleButton]

----------------------------------------------------------------------
-- Revised `newField`: a text field that can remove itself.
--   newField _ = let remove   = simpleButton "Remove" in
--                let tfAndBtn = [textfield (simpleTF ""), button remove]
--                in stack horizontal (tfAndBtn :: (const nil @ onClick remove))
----------------------------------------------------------------------

termdef Term.newField' : Term :=
  λ _ .
    let remove = simpleButton (consL {NatTy} zero (nilL NatTy)) in
    let tfAndBtn =
      consL {WidgetTy} (textfield (simpleTF (nilL NatTy)))
        (consL {WidgetTy} (button remove) (nilL WidgetTy)) in
    stack horizontal
      (tfAndBtn ::{ListTy WidgetTy}
        (const {ListTy WidgetTy} (nilL WidgetTy) @ onClick remove))

lemma HasType.newField' : Γ ⊢[Δ, H] newField' ⦂ 𝟭 ⟶ WidgetTy := by
  type_check [Term.newField'] using
    [HasType.stack, HasType.horizontal, HasType.button, HasType.textfield,
     HasType.simpleButton, HasType.simpleTF, HasType.onClick, HasType.atOp,
     HasType.const, HasType.consL, HasType.nilL]
