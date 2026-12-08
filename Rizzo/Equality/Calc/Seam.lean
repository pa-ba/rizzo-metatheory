import Rizzo.Equality.Calc.Step

/-!
Uniqueness of guarded fixed points in calculations: `L = … = T₁ = { ih } T₂ = … = R`, the
seam `{ ih }` rewriting instances `L[σ]` under `delay`s to `R[σ]`. With `Λ_L`, `Λ_R` the sides
`λ`-abstracted over `Γ`, `T₁` gives a functional `Φ` with `Λ_L = Φ (delay Λ_L)` and
`Λ_R = Φ (delay Λ_R)`, so `EqJ.fix_unique` gives `Λ_L = Λ_R`. An owned law at `Ⓔ (Sig A)` is
proved as the equation `q :: L = q :: R` between the signals that store its sides.
-/

open Lean Meta Elab Tactic

namespace EqCalc

/-- What a seam knows besides its law: nothing, the functional (a term with variable `0` for
the hole) and its name, or the head `v ⦂ A` of the signals that store an owned law's sides. -/
inductive SeamKind where
  | plain
  | functional (Φ : _root_.Term) (fn : String)
  | owned (v : _root_.Term)

/-- The hypothesis `fix_unique` introduces: a marker for the seam, not an equation. -/
@[irreducible] def FixSeam (_ : ChanCtx) (_ : Ctx) (_ _ : _root_.Term) (_ : Typ) (_ : SeamKind) :
    Prop := True

theorem FixSeam.intro {Δ Γ L R A k} : FixSeam Δ Γ L R A k := by unfold FixSeam; trivial

/-- A `FixSeam` hypothesis. -/
def isSeamType (ty : Expr) : Bool := ty.isAppOfArity ``FixSeam 6

/-- `A` of the type `Ⓔ (Sig A)`. -/
def sigOfEvent? (T : Expr) : MetaM (Option Expr) := do
  let T ← whnfR (← instantiateMVars T)
  unless T.isAppOfArity ``Typ.delayE 1 do return none
  let S ← whnfR T.appArg!
  return if S.isAppOfArity ``Typ.sig 1 then some S.appArg! else none

/-- The head of the signals that store the sides of an owned law at `Ⓔ (Sig A)` in `Γ`, if
`fix_unique ih` names none: the one variable of type `A`. -/
def defaultHead (ih : Name) (Γ A : Expr) : MetaM Expr := do
  let some Γs ← listLit? Γ
    | throwError "fix_unique needs a context that lists all its variables{indentExpr Γ}"
  let js ← (List.range Γs.length).filterM fun j => isDefEq Γs[j]! A
  let [j] := js
    | throwError "fix_unique: the context has {js.length} variables of the type{indentExpr A}\nof the head of the signals that store the sides: give it by `fix_unique {ih} (head := v)`"
  return mkVar j

/-- Assert the hypothesis `ih : FixSeam … kind` of `fix_unique` on the goal `eg`. -/
def introSeam (g : MVarId) (ih : Name) (eg : EqGoal) (kind : Expr) : TacticM Unit := do
  let args := #[eg.Δ, eg.Γ, eg.s, eg.t, eg.A, kind]
  let g ← g.assert ih (mkAppN (mkConst ``FixSeam) args) (mkAppN (mkConst ``FixSeam.intro) args)
  let (_, g) ← g.intro1P
  replaceMainGoal [g]

/-- The seam hypothesis a hint names, if it does. -/
def seamHyp? (h : Hint) : TacticM (Option Expr) := do
  let .term stx := h | return none
  unless stx.raw.isIdent do return none
  let some d := (← getLCtx).findFromUserName? stx.raw.getId | return none
  let ty ← instantiateMVars d.type
  return if isSeamType ty then some ty else none

/-- A seam hypothesis about the equation `eg`. -/
def seamHypFor? (eg : EqGoal) : MetaM (Option LocalDecl) := do
  for d in ← getLCtx do
    let ty ← instantiateMVars d.type
    unless isSeamType ty do continue
    let a := ty.getAppArgs
    if ← isDefEq a[0]! eg.Δ <&&> isDefEq a[1]! eg.Γ <&&> isDefEq a[2]! eg.s <&&>
        isDefEq a[3]! eg.t <&&> isDefEq a[4]! eg.A then
      return some d
  return none

/-- The law of a seam: its sides `L`, `R` in the context `Γ'` of `n'` variables (`Γ` of
`n` variables, or `[𝟭]` if `Γ` is empty), abstracted as `ΛL`, `ΛR`. For an owned law,
`inner` is the law itself, of `n - 1` variables, whose sides `L`, `R` store. -/
structure SeamLaw where
  Γ' : Expr
  n : Nat
  n' : Nat
  L : Expr
  R : Expr
  ΛL : Expr
  ΛR : Expr
  names : List String
  inner : Option (Expr × Expr) := none

/-- `t` with a binder inserted at each `p` of `ps` (counting binders outwards from `t`). -/
def insertBinders (ps : List Nat) (t : Expr) : MetaM Expr :=
  (ps.mergeSort (· ≥ ·)).foldlM (fun t p => shiftE p t) t

/-- `σ` with `L[σ] = t₁` and `R[σ] = t₂` for a law of `n` variables, `none` at those
neither side uses. -/
def lawInstance? (n : Nat) (L R t₁ t₂ : Expr) : MetaM (Option (Array (Option Expr))) := do
  if n == 0 then
    return if t₁ == L && t₂ == R then some #[] else none
  let (ok, σ) ← (matchAux n L t₁ 0).run (Array.replicate n none)
  unless ok do return none
  let (ok, σ) ← (matchAux n R t₂ 0).run σ
  return if ok then some σ else none

/-- `σ` with `L[σ] = t₁` and `R[σ] = t₂`, at `d` binders below the top of `Γ`. -/
def SeamLaw.instanceAt? (sl : SeamLaw) (d : Nat) (t₁ t₂ : Expr) :
    MetaM (Option (Array Expr)) := do
  let some σ ← lawInstance? sl.n sl.L sl.R t₁ t₂ | return none
  -- a variable that neither side uses is instantiated by itself
  return some (σ.mapIdx fun j u => u.getD (mkVar (j + d)))

/-- The body of `Φ` from `t₁` (`t₂` across the seam), at `d` binders below the top of `Γ`;
`rs`: the binders `r` inserted above, by the binders of `t₁` between here and each. Also the
number of instances whose innermost `delay` is the one of `rs.head`. -/
partial def SeamLaw.functional (sl : SeamLaw) (d : Nat) (rs : List Nat) (t₁ t₂ : Expr) :
    MetaM (Expr × Nat) := do
  if t₁ == t₂ then return (← insertBinders rs t₁, 0)
  if let some σ ← sl.instanceAt? d t₁ t₂ then
    let some r := rs.head?
      | throwError "the hypothesis is used outside a delay, at{indentD (← ppTerm sl.names t₁)}"
    let args ← if sl.n == 0 then pure #[mkConst ``Term.unit]
      else σ.reverse.mapM (insertBinders rs)
    return (args.foldl appT (mkVar r), 1)
  if let some (L, R) := sl.inner then
    if (← lawInstance? (sl.n - 1) L R t₁ t₂).isSome then
      throwError "the hypothesis of an owned law is used outside the tail of a `::`, at{indentD (← ppTerm (namesAt d) t₁)}"
  if let (some #[b₁], some #[b₂]) := (ctorArgs? ``Term.delay t₁, ctorArgs? ``Term.delay t₂) then
    let (b', k) ← sl.functional d (0 :: rs) b₁ b₂
    if k > 0 then
      let m := mkVar (d + sl.n' + rs.length)
      return (mkApp2 (mkConst ``Term.appA) (mkApp (mkConst ``Term.delay) (lamT b')) m, 0)
  match termCtor? t₁, termCtor? t₂ with
  | some (c, xs), some (c', ys) =>
      if c == c' then
        let ks := (ctorArgs c).get!
        let mut out := #[]
        let mut k := 0
        for i in [:xs.size] do
          match ks[i]! with
          | .term b =>
              let (a, k') ← sl.functional (d + b) (rs.map (· + b)) xs[i]! ys[i]!
              out := out.push a
              k := k + k'
          | .other =>
              unless xs[i]! == ys[i]! || (← isDefEq xs[i]! ys[i]!) do differ
              out := out.push xs[i]!
        return (mkAppN (mkConst c) out, k)
      differ
  | _, _ => differ
where
  namesAt (d : Nat) : List String := (List.range d).map (fun j => s!"_{j}") ++ sl.names
  differ {α} : MetaM α := do
    let names := namesAt d
    throwError "the step changes{indentD (← ppTerm names t₁)}\ninto{indentD (← ppTerm names t₂)}\nwhich is not an instance of the hypothesis"

/-- The arguments of `Λ` in an application spine `Λ a₁ … aₖ`. -/
partial def spineArgs? (Λ e : Expr) (acc : List Expr := []) : Option (List Expr) :=
  if e == Λ then some acc
  else match ctorArgs? ``Term.app e with
    | some #[f, a] => spineArgs? Λ f (a :: acc)
    | _ => none

/-- `Γ ⊢[Δ] Λ a⃗ = t` by β, one argument at a time. -/
def betaChain (eg : EqGoal) (Λ : Expr) (args : List Expr) : EngineM Expr := do
  let mut steps := #[]
  let mut head := Λ
  let mut rest := args
  while !rest.isEmpty do
    let some #[b] := ctorArgs? ``Term.lam head | throwError "fix_unique: not a λ{indentExpr head}"
    head ← instE b 0 rest.head!
    rest := rest.tail!
    steps := steps.push (rest.foldl appT head, ``Equality.EqJ.beta)
  let s := args.foldl appT Λ
  unless chainEnd s steps == eg.t do
    throwError "fix_unique: β gives{indentD (← ppTerm (← read).names (chainEnd s steps))}"
  proveChain { eg with s } s steps

mutual

/-- Prove `Φ[delay Λ/m] = T` where the left side is evaluated (`hΛ : Γ' ⊢ Λ x⃗ = L`). -/
partial def bridge (sl : SeamLaw) (Λ L hΛ : Expr) (g : MVarId) : EngineM Unit := g.withContext do
  let (g, eg) ← evalGoal g false "fix_unique"
  let (s, t) := (eg.s, eg.t)
  if s == t then return ← reflBy g ``Equality.EqJ.refl
  -- `delay (λ r . B') ⊛ delay Λ = delay B`
  if let some #[d₁, d₂] := ctorArgs? ``Term.appA s then
    if let (some #[lb], some #[Λ'], some _) :=
        (ctorArgs? ``Term.delay d₁, ctorArgs? ``Term.delay d₂, ctorArgs? ``Term.delay t) then
      if let some #[b'] := ctorArgs? ``Term.lam lb then
        if Λ' == Λ then
          let mid := mkApp (mkConst ``Term.delay) (appT lb Λ)
          let red := mkApp (mkConst ``Term.delay) (← instE b' 0 Λ)
          let p₁ ← proveChain { eg with t := red } s
            #[(mid, ``Equality.EqJ.appA_delay), (red, ``Equality.EqJ.beta)]
          let p₂ ← mkFreshExprSyntheticOpaqueMVar { eg with s := red }.toExpr
          congr p₂.mvarId! ``Term.delay (some fun g' _ => bridge sl Λ L hΛ g')
          g.assign (← mkAppM ``Equality.EqJ.trans #[p₁, p₂])
          return
  -- `Λ σ⃗ = L[σ]`, an instance of `hΛ`
  if let some args := spineArgs? Λ s then
    if args.length == sl.n' then
      return ← instanceStep sl Λ L hΛ g eg args
  match termCtor? s, termCtor? t with
  | some (c, _), some (c', _) =>
      if c == c' && c != ``Term.var then
        return ← congr g c (some fun g' stored => do
          bridge sl Λ L hΛ (← if stored then ownEq g' else pure g'))
  | _, _ => pure ()
  throwError "fix_unique: cannot bridge{indentD (← ppTerm (← read).names s)}\nand{indentD (← ppTerm (← read).names t)}"

/-- `Λ σ⃗ = L[σ]` by instantiating `hΛ : Γ' ⊢ Λ x⃗ = L` (`EqJ.instantiate`). -/
partial def instanceStep (sl : SeamLaw) (Λ L hΛ : Expr) (g : MVarId) (eg : EqGoal)
    (args : List Expr) : EngineM Unit := do
  let σ := if sl.n == 0 then [mkConst ``Term.unit] else args.reverse
  let xs := (List.range sl.n').reverse.map mkVar
  let l := xs.foldl appT Λ
  let σE ← mkListLit (mkConst ``_root_.Term) σ
  let p ← try
      ruleInstanceSolved ``Equality.EqJ.instantiate [(`Δ, eg.Δ), (`m, modeE false),
        (`Γ, eg.Γ), (`Γ₀, sl.Γ'), (`σ, σE), (`A, eg.A), (`s, l), (`t, L)] hΛ (← read).names
    catch ex =>
      throwError "the instance{indentD (← ppTerm (← read).names eg.t)}\ncannot be bridged: {ex.toMessageData}"
  let some p ← castOrCheck eg p
    | throwError "fix_unique: the instance{indentD (← ppTerm (← read).names eg.t)}\ndoes not match"
  g.assign p

end

/-- `Γ ⊢[Δ] ΛL a⃗ = ΛR a⃗` from `hV : ⊢ ΛL = ΛR` (weakened to `Γ`). -/
partial def applyBoth (sl : SeamLaw) (hV : Expr) (g : MVarId) : EngineM Unit := g.withContext do
  let some eg := parseRel? false (← instantiateMVars (← g.getType)) | throwError "fix_unique: not an equation"
  if eg.s == eg.t then return ← reflBy g ``Equality.EqJ.refl
  if eg.s == sl.ΛL && eg.t == sl.ΛR then
    g.assign hV
    return
  congr g ``Term.app (some fun g' _ => applyBoth sl hV g')

/-- The proof of the law from the chains `P₁ : L = T₁` and `P₂ : T₂ = R` around the seam;
`inner` as in `SeamLaw`. -/
def proveSeam (Δ Γ L R A T₁ T₂ P₁ P₂ : Expr) (names : List String)
    (inner : Option (Expr × Expr) := none) : TacticM Expr := do
  let some Γs ← listLit? Γ
    | throwError "fix_unique needs a context that lists all its variables{indentExpr Γ}"
  let n := Γs.length
  let n' := max n 1
  let Γ' ← if n == 0 then mkListLit (mkConst ``Typ) [mkConst ``Typ.unit] else pure Γ
  let Γ's := if n == 0 then [mkConst ``Typ.unit] else Γs
  let L ← evalT L
  let R ← evalT R
  let T₁ ← evalT T₁
  let T₂ ← evalT T₂
  let nlam (t : Expr) : Expr := (List.range n').foldl (fun t _ => lamT t) t
  let Λty := Γ's.foldl (fun B C => mkApp2 (mkConst ``Typ.arr) C B) A
  let names' := if n == 0 then ["_"] else names
  let sl : SeamLaw := { Γ', n, n', L, R, ΛL := nlam L, ΛR := nlam R, names := names', inner }
  let (body, _) ← sl.functional 0 [] T₁ T₂
  let Φ := nlam body
  let xs := (List.range n').reverse.map mkVar
  let eg' : EqGoal := { Δ, Γ := Γ', s := L, t := L, A }
  let empty ← mkListLit (mkConst ``Typ) []
  let weakenTo (Γ₂ : Expr) (Γ₁ : Expr) (s t B p : Expr) : Expr :=
    mkAppN (mkConst ``Equality.EqJ.weaken) #[Δ, modeE false, Γ₁, s, t, B, Γ₂, p]
  let P₁ := if n == 0 then weakenTo Γ' empty L T₁ A P₁ else P₁
  let P₂ := if n == 0 then weakenTo Γ' empty T₂ R A P₂ else P₂
  let hΓ' ← mkFreshExprMVar (mkApp (mkConst ``Ctx.Closed) Γ')
  solveSide [hΓ'.mvarId!] names
  runEngine names' do
    -- `Λ = fix Φ` for each side, from its side of the chain
    let side (Λ X : Expr) (P : Expr) (fwd : Bool) : EngineM Expr := do
      let hΛ ← betaChain { eg' with t := X } Λ xs
      let TΛ ← evalT (← instE body n' (mkApp (mkConst ``Term.delay) Λ))
      let other := if fwd then T₁ else T₂
      let b ← mkFreshExprSyntheticOpaqueMVar { eg' with s := TΛ, t := other }.toExpr
      bridge sl Λ X hΛ b.mvarId!
      -- `X = TΛ`
      let e ← if fwd then mkAppM ``Equality.EqJ.trans #[P, ← mkAppM ``Equality.EqJ.sym #[b]]
        else mkAppM ``Equality.EqJ.sym #[← mkAppM ``Equality.EqJ.trans #[b, P]]
      let N := mkAppN (mkConst ``Equality.EqJ.nlam) #[Δ, Γ', X, TΛ, A, hΓ', e]
      let Pred ← withLocalDeclD `x (mkConst ``_root_.Term) fun x =>
        mkLambdaFVars #[x] (mkAppN (mkConst ``Equality.EqJ) #[Δ, modeE false, empty, Λ, x, Λty])
      let inst := mkApp3 (mkConst ``Term.inst) Φ (mkNatLit 0) (mkApp (mkConst ``Term.delay) Λ)
      let N ← castArg Pred inst (nlam TΛ) N
      ruleInstanceSolved ``Equality.EqJ.fix_unique
        [(`Δ, Δ), (`Γ, empty), (`A, Λty), (`t, Φ), (`u, Λ)] N []
    let UL ← side sl.ΛL L P₁ true
    let UR ← side sl.ΛR R P₂ false
    let V ← mkAppM ``Equality.EqJ.trans #[UL, ← mkAppM ``Equality.EqJ.sym #[UR]]
    -- back in `Γ`: `L = ΛL a⃗ = ΛR a⃗ = R`
    let as := if n == 0 then [mkConst ``Term.unit] else xs
    let eg : EqGoal := { Δ, Γ, s := L, t := L, A }
    let hL ← betaChain { eg with t := L } sl.ΛL as
    let hR ← betaChain { eg with t := R } sl.ΛR as
    let W ← mkFreshExprSyntheticOpaqueMVar
      { eg with s := as.foldl appT sl.ΛL, t := as.foldl appT sl.ΛR }.toExpr
    applyBoth sl (weakenTo Γ empty sl.ΛL sl.ΛR Λty V) W.mvarId!
    mkAppM ``Equality.EqJ.trans #[← mkAppM ``Equality.EqJ.sym #[hL],
      ← mkAppM ``Equality.EqJ.trans #[W, hR]]

/-- The proof of the owned law `L ≗ R ⦂ Ⓔ (Sig A)` from the chains `P₁ : L ≗ T₁` and
`P₂ : T₂ ≗ R` around the seam: `q :: L = q :: R` for `q ⦂ A` added at the end of `Γ`
(`proveSeam`), at `q := v`, then Tail by Cons as in `EqJ.own_of_sig`. -/
def proveSeamOwn (Δ Γ L R A T₁ T₂ P₁ P₂ v : Expr) (names : List String) : TacticM Expr := do
  let some A₀ ← sigOfEvent? A | throwError "fix_unique: an owned law not at `Ⓔ (Sig A)`{indentExpr A}"
  let some Γs ← listLit? Γ
    | throwError "fix_unique needs a context that lists all its variables{indentExpr Γ}"
  let n := Γs.length
  let Γ' ← mkListLit (mkConst ``Typ) (Γs ++ [A₀])
  let S := mkApp (mkConst ``Typ.sig) A₀
  let cons (h t : Expr) : Expr := mkApp3 (mkConst ``Term.sig) A₀ h t
  let q := mkVar n
  let L ← evalT L
  let R ← evalT R
  let names' := names ++ ["_"]
  -- `P : s ≗ t` in `Γ` as `q :: s = q :: t` in `Γ'`
  let lift (s t P : Expr) : TacticM Expr := do
    let P := mkAppN (mkConst ``Equality.EqJ.weaken)
      #[Δ, modeE true, Γ, s, t, A, ← mkListLit (mkConst ``Typ) [A₀], P]
    let P ← mkExpectedTypeHint P { Δ, stored := true, Γ := Γ', s, t, A : EqGoal }.toExpr
    let hq ← mkFreshExprSyntheticOpaqueMVar { Δ, Γ := Γ', s := q, t := q, A := A₀ : EqGoal }.toExpr
    runEngine names' (reflBy hq.mvarId! ``Equality.EqJ.refl)
    mkAppM ``Equality.EqJ.sig #[hq, P]
  let T₁ ← evalT T₁
  let T₂ ← evalT T₂
  let V ← proveSeam Δ Γ' (cons q L) (cons q R) S (cons q T₁) (cons q T₂) (← lift L T₁ P₁)
    (← lift T₂ R P₂) names' (inner := some (L, R))
  runEngine names do
    let σ ← mkListLit (mkConst ``_root_.Term) ((List.range n).map mkVar ++ [v])
    let p ← ruleInstanceSolved ``Equality.EqJ.instantiate [(`Δ, Δ), (`m, modeE false),
      (`Γ, Γ), (`Γ₀, Γ'), (`σ, σ), (`A, S), (`s, cons q L), (`t, cons q R)] V names
    let some p ← castOrCheck { Δ, Γ, s := cons v L, t := cons v R, A := S } p
      | throwError "fix_unique: the law at the head{indentD (← ppTerm names v)}\ndoes not match"
    -- `L ≗ tail (v :: L) ≗ tail (v :: R) ≗ R`, as `EqJ.own_of_sig`
    let tailSig (X : Expr) : TacticM Expr :=
      ruleInstanceSolved ``Equality.EqJ.tail_sig [(`Δ, Δ), (`Γ, Γ), (`A, A₀), (`s, v), (`t, X)] p
        names
    let hT ← mkAppM ``Equality.EqJ.own_eq #[← mkAppM ``Equality.EqJ.tail #[p]]
    mkAppM ``Equality.EqJ.trans #[← mkAppM ``Equality.EqJ.sym #[← tailSig L],
      ← mkAppM ``Equality.EqJ.trans #[hT, ← tailSig R]]

/-- The proof of the law from the chains around the seam and the given functional `Φ`:
`T₁ = Φ[delay L/m]`, `T₂ = Φ[delay R/m]` by the engine, then `EqJ.fix_unique` in `Γ`. -/
def proveSeamWith (Δ Γ L R A T₁ T₂ P₁ P₂ Φ : Expr) (fn : String) (names : List String) :
    TacticM Expr := do
  let L ← evalT L
  let R ← evalT R
  runEngine names do
    -- `X = fix Φ`, from `P : X = T` (or `T = X` if not `fwd`)
    let side (X T P : Expr) (fwd : Bool) (which : String) : EngineM Expr := do
      let inst := mkApp3 (mkConst ``Term.inst) Φ (mkNatLit 0) (mkApp (mkConst ``Term.delay) X)
      let TX ← evalT inst
      let T ← evalT T
      let eg : EqGoal := { Δ, Γ, s := T, t := TX, A }
      let b ← mkFreshExprSyntheticOpaqueMVar eg.toExpr
      let before := (← get).size
      try withReader (fun c => { c with normalise := true }) (proveEq b.mvarId!)
      catch ex =>
        let fs ← get
        set (fs.extract 0 before)
        let why ← if fs.size == before then pure ex.toMessageData
          else report (fs.extract before fs.size)
        let place := if fwd then "before" else "after"
        throwError "fix_unique: {fn} at `delay` of the {which} side is{indentD (← ppTerm names TX)}\nnot the term {place} the seam{indentD (← ppTerm names T)}\n{why}"
      let e ← if fwd then mkAppM ``Equality.EqJ.trans #[P, b]
        else mkAppM ``Equality.EqJ.trans #[← mkAppM ``Equality.EqJ.sym #[P], b]
      let Pred ← withLocalDeclD `x (mkConst ``_root_.Term) fun x =>
        mkLambdaFVars #[x] (mkAppN (mkConst ``Equality.EqJ) #[Δ, modeE false, Γ, X, x, A])
      let N ← castArg Pred inst TX e
      ruleInstanceSolved ``Equality.EqJ.fix_unique [(`Δ, Δ), (`Γ, Γ), (`A, A), (`t, Φ), (`u, X)] N
        names
    let UL ← side L T₁ P₁ true "left"
    let UR ← side R T₂ P₂ false "right"
    mkAppM ``Equality.EqJ.trans #[UL, ← mkAppM ``Equality.EqJ.sym #[UR]]

end EqCalc
