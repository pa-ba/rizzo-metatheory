/-!
The syntax of Async RaTT types (Fig. 2 of the Async RaTT paper), with
`Sig A` (`Fix α. A × Ⓔ α`) primitive instead of general `Fix α. A`.
-/

namespace AsyncRaTT

inductive Typ : Type where
  | unit : Typ
  | nat : Typ
  | prod : Typ → Typ → Typ
  | sum : Typ → Typ → Typ
  | arr : Typ → Typ → Typ
  /-- The existential later modality `Ⓔ`. -/
  | later : Typ → Typ
  /-- The universal later modality `Ⓐ`. -/
  | always : Typ → Typ
  /-- The stable modality `□`. -/
  | box : Typ → Typ
  /-- Signals, `Sig A ≅ A × Ⓔ (Sig A)`. -/
  | sig : Typ → Typ

@[match_pattern] scoped notation "𝟭" => Typ.unit
@[match_pattern] scoped notation "Ⓔ" => Typ.later
@[match_pattern] scoped notation "Ⓐ" => Typ.always
@[match_pattern] scoped notation "□" => Typ.box
@[match_pattern] scoped infixr:30 " ⟶ " => Typ.arr
@[match_pattern] scoped infixr:35 " ⨁ " => Typ.sum
@[match_pattern] scoped infixr:40 " ⨂ " => Typ.prod

/-- The result type of `select` for delayed computations of type `Ⓔ A`
and `Ⓔ B`. -/
abbrev Typ.selectTy (A B : Typ) : Typ := ((A ⨂ Ⓔ (B)) ⨁ (Ⓔ (A) ⨂ B)) ⨁ (A ⨂ B)

/-- Value types: the types of the values that can be received on input
channels and sent on output channels (T in Fig. 2). -/
def Typ.IsValueType : Typ → Prop
  | 𝟭 | .nat => True
  | A ⨂ B | A ⨁ B => A.IsValueType ∧ B.IsValueType
  | _ => False

/-- `A` is a (nested) product of the signal types `Sig A'`, `A' ∈ As`, over value
types: the paper's output type `Sigs Γout`. -/
inductive Typ.IsSigs : Typ → List Typ → Prop where
  /-- An empty output context. -/
  | unit : Typ.IsSigs 𝟭 []
  | sig : A.IsValueType → Typ.IsSigs (.sig A) [A]
  | prod : Typ.IsSigs A As → Typ.IsSigs B Bs → Typ.IsSigs (A ⨂ B) (As ++ Bs)

/-- Stable types: types whose values can be safely kept across ticks
(S in Fig. 2). -/
def Typ.Stable : Typ → Prop
  | 𝟭 | .nat | Ⓐ _ | □ _ => True
  | A ⨂ B | A ⨁ B => A.Stable ∧ B.Stable
  | _ ⟶ _ | Ⓔ _ | .sig _ => False

end AsyncRaTT
