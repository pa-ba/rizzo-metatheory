import Rizzo.Equality.Properties

/-!
Worlds in which one machine has moved on alone, and joins of results.

Rules whose two sides do work in different orders pair the left machine at
one point with the right at another. Since evaluation allocates channels,
two results of one world need not agree on what they pair; a join exists
when each result adds only what the other has not seen.
-/

open Typ Term

namespace Equality

/-- The world in which the left machine has moved on alone, to `ε`. -/
def World.onlyL (W : World) (ε : Env) : World := ⟨ε.store, W.σ₂, ⟨ε.chans, W.Δ₂, W.ρ⟩, W.isl⟩

/-- The world in which the right machine has moved on alone, to `ε`. -/
def World.onlyR (W : World) (ε : Env) : World := ⟨W.σ₁, ε.store, ⟨W.Δ₁, ε.chans, W.ρ⟩, W.isl⟩

@[simp] lemma World.onlyL_ε₁ {W : World} {ε} : (W.onlyL ε).ε₁ = ε := rfl
@[simp] lemma World.onlyR_ε₁ {W : World} {ε} : (W.onlyR ε).ε₁ = W.ε₁ := rfl
@[simp] lemma World.onlyR_ε₂ {W : World} {ε} : (W.onlyR ε).ε₂ = ε := rfl
@[simp] lemma World.onlyL_isl {W : World} {ε} : (W.onlyL ε).isl = W.isl := rfl

/-- A machine moved on to where it already is has not moved. -/
lemma World.onlyL_self (W : World) : W.onlyL W.ε₁ = W := by cases W; rfl

lemma World.onlyR_self (W : World) : W.onlyR W.ε₂ = W := by cases W; rfl

/-- The left machine, moved on further, is in a future world. -/
lemma World.onlyL_le {W : World} {E E' : Env} : E.le E' → (W.onlyL E).le (W.onlyL E') :=
  fun h => ⟨h.store.now, AList.refl _, h.chans, AList.refl _, ChanRen.Le.refl _, fun _ h => h⟩

/-- The left machine moved on alone, to a well-typed larger environment, gives a result. -/
lemma World.Ext.onlyL_of' {i} {W : World} {ε : Env} : W.Wf i → W.ε₁.now.le ε.now →
    W.ε₁.chans.le ε.chans → ⊢ ε ⦂Env → World.Ext i W (W.onlyL ε) := by
  intro hW hn hc hε
  have h : W.le (W.onlyL ε) :=
    ⟨hn, AList.refl _, hc, AList.refl _, ChanRen.Le.refl _, fun _ h => h⟩
  refine ⟨h, ⟨fun _ _ hb => .inl hb, fun _ hι => .inl hι⟩, ?_⟩
  refine World.WfAt.of_le hW h hε hW.env₂ ⟨fun κ₁ κ₂ hb => ?_, hW.ch.func, hW.ch.inj⟩
    (fun _ hι => hι)
  obtain ⟨B, h₁, h₂⟩ := hW.ch.typed hb
  exact ⟨B, AList.le.lookup hc h₁, h₂⟩

/-- …and likewise the right machine. -/
lemma World.Ext.onlyR_of' {i} {W : World} {ε : Env} : W.Wf i → W.ε₂.now.le ε.now →
    W.ε₂.chans.le ε.chans → ⊢ ε ⦂Env → World.Ext i W (W.onlyR ε) := by
  intro hW hn hc hε
  have h : W.le (W.onlyR ε) :=
    ⟨AList.refl _, hn, AList.refl _, hc, ChanRen.Le.refl _, fun _ h => h⟩
  refine ⟨h, ⟨fun _ _ hb => .inl hb, fun _ hι => .inl hι⟩, ?_⟩
  refine World.WfAt.of_le hW h hW.env₁ hε ⟨fun κ₁ κ₂ hb => ?_, hW.ch.func, hW.ch.inj⟩
    (fun _ hι => hι)
  obtain ⟨B, h₁, h₂⟩ := hW.ch.typed hb
  exact ⟨B, h₁, AList.le.lookup hc h₂⟩

/-- The left machine moved on alone, by allocation, gives a result. -/
lemma World.Ext.onlyL_of {i} {W : World} {ε} : W.Wf i → W.ε₁.le ε → ⊢ ε ⦂Env →
    World.Ext i W (W.onlyL ε) :=
  fun hW hle hε => World.Ext.onlyL_of' hW hle.store.now hle.chans hε

/-- …and likewise the right machine. -/
lemma World.Ext.onlyR_of {i} {W : World} {ε} : W.Wf i → W.ε₂.le ε → ⊢ ε ⦂Env →
    World.Ext i W (W.onlyR ε) :=
  fun hW hle hε => World.Ext.onlyR_of' hW hle.store.now hle.chans hε

/-- **The left machine evaluates alone.** -/
lemma World.Ext.onlyL {i} {W : World} {A t} {v : MVal} {ε} : W.Wf i → ⊢{W.ε₁} t ⦂ A →
    (t, W.ε₁) ⇓ (v, ε) → World.Ext i W (W.onlyL ε) :=
  fun hW T R => World.Ext.onlyL_of hW R.incr (IsEnv.eval hW.env₁ T R)

/-- **The right machine evaluates alone.** -/
lemma World.Ext.onlyR {i} {W : World} {A t} {v : MVal} {ε} : W.Wf i → ⊢{W.ε₂} t ⦂ A →
    (t, W.ε₂) ⇓ (v, ε) → World.Ext i W (W.onlyR ε) :=
  fun hW T R => World.Ext.onlyR_of hW R.incr (IsEnv.eval hW.env₂ T R)

/-- **The left machine advances alone**, on an event of its own. -/
lemma World.Ext.advL {i} {W : World} {A} {u w : MVal} {e ε} : W.Wf i → ⊢[W.Δ₁] e ⦂Event →
    ⊢{W.ε₁} u.val ⦂ Ⓔ A → (u, W.ε₁) [e]⇘ (w, ε) → World.Ext i W (W.onlyL ε) :=
  fun hW he T R => World.Ext.onlyL_of hW R.incr (IsEnv.adv hW.env₁ he T R)

/-- **The right machine advances alone**, on an event of its own. -/
lemma World.Ext.advR {i} {W : World} {A} {u w : MVal} {e ε} : W.Wf i → ⊢[W.Δ₂] e ⦂Event →
    ⊢{W.ε₂} u.val ⦂ Ⓔ A → (u, W.ε₂) [e]⇘ (w, ε) → World.Ext i W (W.onlyR ε) :=
  fun hW he T R => World.Ext.onlyR_of hW R.incr (IsEnv.adv hW.env₂ he T R)

/-- Each machine evaluates a term of its own. -/
lemma World.Ext.only₂ {i} {W : World} {A B s t} {v w : MVal} {ε₁ ε₂} : W.Wf i → ⊢{W.ε₁} s ⦂ A →
    ⊢{W.ε₂} t ⦂ B → (s, W.ε₁) ⇓ (v, ε₁) → (t, W.ε₂) ⇓ (w, ε₂) →
    World.Ext i W ((W.onlyL ε₁).onlyR ε₂) :=
  fun hW Ts Tt R₁ R₂ => let X := World.Ext.onlyL hW Ts R₁
  X.trans (World.Ext.onlyR (W := W.onlyL ε₁) X.wf Tt R₂)

/-- A result that allocated nothing is below the world it started from: it pairs
nothing new and adds no island. -/
lemma World.Ext.le_of_env_eq {i} {W W' : World} : World.Ext i W W' → W'.ε₁ = W.ε₁ → W'.ε₂ = W.ε₂ →
    W'.le W := by
  intro X e₁ e₂
  have n₁ : W'.ε₁.now = W.ε₁.now := by rw [e₁]
  have n₂ : W'.ε₂.now = W.ε₂.now := by rw [e₂]
  have c₁ : W'.Δ₁ = W.Δ₁ := congrArg Env.chans e₁
  have c₂ : W'.Δ₂ = W.Δ₂ := congrArg Env.chans e₂
  refine ⟨by rw [n₁], by rw [n₂], by rw [c₁], by rw [c₂], fun κ₁ κ₂ hb => ?_, fun ι hι => ?_⟩
  · rcases X.fresh.chan hb with hb' | ⟨n, -⟩
    · exact hb'
    · exact absurd (c₁ ▸ (X.wf.ch.mem hb).1) n
  · rcases X.fresh.isl ι hι with hι' | ⟨n, -⟩
    · exact hι'
    · exact absurd (n₁ ▸ (X.wf.mem ι hι).1) (n _ ι.h₁_mem)

/-- The union of two worlds at the environments `E₁` and `E₂`: it pairs
what either pairs, and has the islands of both. -/
def World.union (X Y : World) (E₁ E₂ : Env) : World :=
  ⟨E₁.store, E₂.store, ⟨E₁.chans, E₂.chans, fun c₁ c₂ => X.ρ c₁ c₂ ∨ Y.ρ c₁ c₂⟩, X.isl ++ Y.isl⟩

/-- The union of two well-formed worlds is well formed and above both, when the
renamings are one to one together and islands of the two are disjoint. -/
theorem World.union_wf {k} {X Y : World} {E₁ E₂ : Env} (hX : X.Wf k) (hY : Y.Wf k)
    (x₁ : X.ε₁.now.le E₁.now) (x₂ : X.ε₂.now.le E₂.now) (xc₁ : X.Δ₁.le E₁.chans)
    (xc₂ : X.Δ₂.le E₂.chans) (y₁ : Y.ε₁.now.le E₁.now) (y₂ : Y.ε₂.now.le E₂.now)
    (yc₁ : Y.Δ₁.le E₁.chans) (yc₂ : Y.Δ₂.le E₂.chans) (hE₁ : ⊢ E₁ ⦂Env) (hE₂ : ⊢ E₂ ⦂Env)
    (func : ∀ ⦃c₁ c₂ c₂'⦄, X.ρ c₁ c₂ → Y.ρ c₁ c₂' → c₂ = c₂')
    (inj : ∀ ⦃c₁ c₁' c₂⦄, X.ρ c₁ c₂ → Y.ρ c₁' c₂ → c₁ = c₁')
    (sep₁ : ∀ ι ∈ X.isl, ∀ κ ∈ Y.isl, ∀ x ∈ ι.locs₁, x ∈ κ.locs₁ → ι = κ)
    (sep₂ : ∀ ι ∈ X.isl, ∀ κ ∈ Y.isl, ∀ x ∈ ι.locs₂, x ∈ κ.locs₂ → ι = κ) :
    X.le (X.union Y E₁ E₂) ∧ Y.le (X.union Y E₁ E₂) ∧ (X.union Y E₁ E₂).Wf k := by
  have hXJ : X.le (X.union Y E₁ E₂) :=
    ⟨x₁, x₂, xc₁, xc₂, fun _ _ h => .inl h, fun ι hι => List.mem_append_left _ hι⟩
  have hYJ : Y.le (X.union Y E₁ E₂) :=
    ⟨y₁, y₂, yc₁, yc₂, fun _ _ h => .inr h, fun ι hι => List.mem_append_right _ hι⟩
  refine ⟨hXJ, hYJ, hE₁, hE₂, ⟨fun c₁ c₂ hb => ?_, fun c₁ c₂ c₂' hb hb' => ?_,
    fun c₁ c₁' c₂ hb hb' => ?_⟩, fun ι hι κ hκ x hx hx' => ?_, fun ι hι κ hκ x hx hx' => ?_,
    fun ι hι => ?_, fun ι hι => ?_⟩
  · rcases hb with hb | hb
    · obtain ⟨C, h₁, h₂⟩ := hX.ch.typed hb
      exact ⟨C, AList.le.lookup xc₁ h₁, AList.le.lookup xc₂ h₂⟩
    · obtain ⟨C, h₁, h₂⟩ := hY.ch.typed hb
      exact ⟨C, AList.le.lookup yc₁ h₁, AList.le.lookup yc₂ h₂⟩
  · rcases hb with hb | hb <;> rcases hb' with hb' | hb'
    exacts [hX.ch.func hb hb', func hb hb', (func hb' hb).symm, hY.ch.func hb hb']
  · rcases hb with hb | hb <;> rcases hb' with hb' | hb'
    exacts [hX.ch.inj hb hb', inj hb hb', (inj hb' hb).symm, hY.ch.inj hb hb']
  · rcases List.mem_append.mp hι with hι | hι <;> rcases List.mem_append.mp hκ with hκ | hκ
    exacts [hX.locs₁ ι hι κ hκ x hx hx', sep₁ ι hι κ hκ x hx hx',
      (sep₁ κ hκ ι hι x hx' hx).symm, hY.locs₁ ι hι κ hκ x hx hx']
  · rcases List.mem_append.mp hι with hι | hι <;> rcases List.mem_append.mp hκ with hκ | hκ
    exacts [hX.locs₂ ι hι κ hκ x hx hx', sep₂ ι hι κ hκ x hx hx',
      (sep₂ κ hκ ι hι x hx' hx).symm, hY.locs₂ ι hι κ hκ x hx hx']
  · rcases List.mem_append.mp hι with hι | hι
    exacts [(hX.just ι hι).mono hXJ, (hY.just ι hι).mono hYJ]
  · rcases List.mem_append.mp hι with hι | hι
    exacts [hX.base ι hι, hY.base ι hι]

/-- **The join of two results** `A` and `B`, each started from `P` with the other
machine already where the other result leaves it: a result of `P` above both. -/
theorem World.Ext.cross {i} {P A B : World} : World.Ext i (P.onlyR B.ε₂) A →
    World.Ext i (P.onlyL A.ε₁) B →
    ∃ J : World, J.ε₁ = B.ε₁ ∧ J.ε₂ = A.ε₂ ∧ A.le J ∧ B.le J ∧ World.Ext i P J := by
  intro hA hB
  let J : World := A.union B B.ε₁ A.ε₂
  have a₁ : P.ε₁.now.le A.ε₁.now := hA.now₁
  have a₂ : B.ε₂.now.le A.ε₂.now := hA.now₂
  have ac₁ : P.Δ₁.le A.Δ₁ := hA.chans₁
  have ac₂ : B.Δ₂.le A.Δ₂ := hA.chans₂
  have ab : P.ρ.Le A.ρ := hA.bij
  have ai : ∀ ι ∈ P.isl, ι ∈ A.isl := hA.isl
  have b₁ : A.ε₁.now.le B.ε₁.now := hB.now₁
  have b₂ : P.ε₂.now.le B.ε₂.now := hB.now₂
  have bc₁ : A.Δ₁.le B.Δ₁ := hB.chans₁
  have bc₂ : P.Δ₂.le B.Δ₂ := hB.chans₂
  have bb : P.ρ.Le B.ρ := hB.bij
  have bi : ∀ ι ∈ P.isl, ι ∈ B.isl := hB.isl
  have af : ∀ ⦃κ₁ κ₂ : Chan⦄, A.ρ κ₁ κ₂ → P.ρ κ₁ κ₂ ∨ (κ₁ ∉ P.Δ₁ ∧ κ₂ ∉ B.Δ₂) := hA.fresh.chan
  have bf : ∀ ⦃κ₁ κ₂ : Chan⦄, B.ρ κ₁ κ₂ → P.ρ κ₁ κ₂ ∨ (κ₁ ∉ A.Δ₁ ∧ κ₂ ∉ P.Δ₂) := hB.fresh.chan
  have afi : ∀ ι ∈ A.isl, ι ∈ P.isl ∨
      ((∀ x ∈ ι.locs₁, x ∉ P.ε₁.now) ∧ (∀ x ∈ ι.locs₂, x ∉ B.ε₂.now)) := hA.fresh.isl
  have bfi : ∀ ι ∈ B.isl, ι ∈ P.isl ∨
      ((∀ x ∈ ι.locs₁, x ∉ A.ε₁.now) ∧ (∀ x ∈ ι.locs₂, x ∉ P.ε₂.now)) := hB.fresh.isl
  have mA₁ : ∀ {κ₁ κ₂}, A.ρ κ₁ κ₂ → κ₁ ∈ A.Δ₁ := fun hb =>
    (hA.wf.ch.mem hb).1
  have mB₂ : ∀ {κ₁ κ₂}, B.ρ κ₁ κ₂ → κ₂ ∈ B.Δ₂ := fun hb =>
    (hB.wf.ch.mem hb).2
  obtain ⟨hAJ, hBJ, hwf⟩ := World.union_wf hA.wf hB.wf b₁ (AList.refl _) bc₁ (AList.refl _)
    (AList.refl _) a₂ (AList.refl _) ac₂ hB.wf.env₁ hA.wf.env₂
    (fun _ _ _ hb hb' => by
      rcases bf hb' with hp | ⟨n, -⟩
      exacts [hA.wf.ch.func hb (ab hp), absurd (mA₁ hb) n])
    (fun _ _ _ hb hb' => by
      rcases af hb with hp | ⟨-, n⟩
      exacts [hB.wf.ch.inj (bb hp) hb', absurd (mB₂ hb') n])
    (fun ι hι κ hκ x hx hx' => by
      rcases bfi κ hκ with hp | ⟨n, -⟩
      exacts [hA.wf.locs₁ ι hι κ (ai κ hp) x hx hx', absurd (hA.wf.mem_locs₁ ι hι x hx) (n x hx')])
    (fun ι hι κ hκ x hx hx' => by
      rcases afi ι hι with hp | ⟨-, n⟩
      exacts [hB.wf.locs₂ ι (bi ι hp) κ hκ x hx hx', absurd (hB.wf.mem_locs₂ κ hκ x hx') (n x hx)])
  have hPJ : P.le J :=
    ⟨a₁.trans b₁, b₂.trans a₂, ac₁.trans bc₁, bc₂.trans ac₂, fun _ _ h => .inl (ab h),
      fun ι hι => List.mem_append_left _ (ai ι hι)⟩
  refine ⟨J, rfl, rfl, hAJ, hBJ, hPJ, ⟨fun κ₁ κ₂ hb => ?_, fun ι hι => ?_⟩, hwf⟩
  · rcases hb with hb | hb
    · rcases af hb with hp | ⟨n₁, n₂⟩
      · exact .inl hp
      · exact .inr ⟨n₁, fun m => n₂ (AList.le.mem bc₂ m)⟩
    · rcases bf hb with hp | ⟨n₁, n₂⟩
      · exact .inl hp
      · exact .inr ⟨fun m => n₁ (AList.le.mem ac₁ m), n₂⟩
  · rcases List.mem_append.mp hι with hι | hι
    · rcases afi ι hι with hp | ⟨n₁, n₂⟩
      · exact .inl hp
      · exact .inr ⟨n₁, fun x hx m => n₂ x hx (AList.le.mem b₂ m)⟩
    · rcases bfi ι hι with hp | ⟨n₁, n₂⟩
      · exact .inl hp
      · exact .inr ⟨fun x hx m => n₁ x hx (AList.le.mem a₁ m), n₂⟩

/-- **The join of `P` with a result `Y` of an earlier world `M₀ ≤ P`**, when `P`
has not seen what `Y` adds to `M₀` (no renaming, no island over it). -/
theorem World.merge {k : Nat} {P M₀ Y : World} {E₁ E₂ : Env} (hP : P.Wf k) (hM : M₀.le P)
    (XY : World.Ext k M₀ Y)
    (p₁ : P.ε₁.now.le E₁.now) (p₂ : P.ε₂.now.le E₂.now)
    (pc₁ : P.Δ₁.le E₁.chans) (pc₂ : P.Δ₂.le E₂.chans)
    (y₁ : Y.ε₁.now.le E₁.now) (y₂ : Y.ε₂.now.le E₂.now)
    (yc₁ : Y.Δ₁.le E₁.chans) (yc₂ : Y.Δ₂.le E₂.chans)
    (hE₁ : ⊢ E₁ ⦂Env) (hE₂ : ⊢ E₂ ⦂Env)
    (sC₁ : ∀ ⦃c₁ c₂ : Chan⦄, P.ρ c₁ c₂ → c₁ ∈ Y.Δ₁ → c₁ ∈ M₀.Δ₁)
    (sC₂ : ∀ ⦃c₁ c₂ : Chan⦄, P.ρ c₁ c₂ → c₂ ∈ Y.Δ₂ → c₂ ∈ M₀.Δ₂)
    (sL₁ : ∀ ι ∈ P.isl, ∀ x ∈ ι.locs₁, x ∈ Y.ε₁.now → x ∈ M₀.ε₁.now)
    (sL₂ : ∀ ι ∈ P.isl, ∀ x ∈ ι.locs₂, x ∈ Y.ε₂.now → x ∈ M₀.ε₂.now) :
    ∃ J : World, J.ε₁ = E₁ ∧ J.ε₂ = E₂ ∧ P.le J ∧ Y.le J ∧ J.Wf k ∧
      (∀ c₁ c₂, J.ρ c₁ c₂ ↔ P.ρ c₁ c₂ ∨ Y.ρ c₁ c₂) ∧ (∀ ι, ι ∈ J.isl ↔ ι ∈ P.isl ∨ ι ∈ Y.isl) := by
  have mY₁ : ∀ {c₁ c₂}, Y.ρ c₁ c₂ → c₁ ∈ Y.Δ₁ := fun hb =>
    (XY.wf.ch.mem hb).1
  have mY₂ : ∀ {c₁ c₂}, Y.ρ c₁ c₂ → c₂ ∈ Y.Δ₂ := fun hb =>
    (XY.wf.ch.mem hb).2
  obtain ⟨hPJ, hYJ, hwf⟩ := World.union_wf hP XY.wf p₁ p₂ pc₁ pc₂ y₁ y₂ yc₁ yc₂ hE₁ hE₂
    (fun _ _ _ hb hb' => by
      rcases XY.fresh.chan hb' with hm | ⟨n, -⟩
      exacts [hP.ch.func hb (hM.bij hm), absurd (sC₁ hb (mY₁ hb')) n])
    (fun _ _ _ hb hb' => by
      rcases XY.fresh.chan hb' with hm | ⟨-, n⟩
      exacts [hP.ch.inj hb (hM.bij hm), absurd (sC₂ hb (mY₂ hb')) n])
    (fun ι hι κ hκ x hx hx' => by
      rcases XY.fresh.isl κ hκ with hm | ⟨n, -⟩
      exacts [hP.locs₁ ι hι κ (hM.isl κ hm) x hx hx',
        absurd (sL₁ ι hι x hx (XY.wf.mem_locs₁ κ hκ x hx')) (n x hx')])
    (fun ι hι κ hκ x hx hx' => by
      rcases XY.fresh.isl κ hκ with hm | ⟨-, n⟩
      exacts [hP.locs₂ ι hι κ (hM.isl κ hm) x hx hx',
        absurd (sL₂ ι hι x hx (XY.wf.mem_locs₂ κ hκ x hx')) (n x hx')])
  exact ⟨_, rfl, rfl, hPJ, hYJ, hwf, fun _ _ => Iff.rfl, fun _ => List.mem_append⟩


--------------------------------
-- Terms run by one machine   --
--------------------------------

/-- Each machine evaluates its term alone, from `W`, to values `R` relates in the
world where each has moved on alone. -/
def Rel.alone (R : Rel) (i : Nat) (W : World) (s t : Term) : Prop :=
  ∃ (v₁ : MVal) (E₁ : Env) (v₂ : MVal) (E₂ : Env),
    (s, W.ε₁) ⇓ (v₁, E₁) ∧ (t, W.ε₂) ⇓ (v₂, E₂) ∧
    World.Ext i W ((W.onlyL E₁).onlyR E₂) ∧ R i ((W.onlyL E₁).onlyR E₂) v₁ v₂

/-- `Rel.alone` is `Rel.term` at a result that pairs nothing new and keeps the islands. -/
lemma Rel.alone_iff {R : Rel} {i W s t} :
    Rel.alone R i W s t ↔ Rel.term Frame.std
      (fun i W' v₁ v₂ => (W'.ρ = W.ρ ∧ W'.isl = W.isl) ∧ R i W' v₁ v₂) i W s t := by
  constructor
  · rintro ⟨v₁, E₁, v₂, E₂, R₁, R₂, X, V⟩
    exact ⟨v₁, v₂, (W.onlyL E₁).onlyR E₂, R₁, R₂, X, ⟨rfl, rfl⟩, V⟩
  · rintro ⟨v₁, v₂, W', R₁, R₂, X, ⟨hρ, hisl⟩, V⟩
    have e : (W.onlyL W'.ε₁).onlyR W'.ε₂ = W' := by
      obtain ⟨σ₁, σ₂, ⟨Δ₁, Δ₂, ρ⟩, isl⟩ := W'
      cases W
      simp only [World.ρ] at hρ
      simp only at hisl
      subst hρ hisl
      rfl
    exact ⟨v₁, W'.ε₁, v₂, W'.ε₂, R₁, R₂, e ▸ X, e ▸ V⟩

/-- Values evaluate to themselves, and neither machine moves. -/
lemma Rel.alone.value {R : Rel} {j W} {v₁ v₂ : MVal} : W.Wf j → R j W v₁ v₂ →
    Rel.alone R j W v₁.val v₂.val := by
  intro hW V
  refine ⟨v₁, W.ε₁, v₂, W.ε₂, .value v₁.property, .value v₂.property, ?_, ?_⟩ <;>
    rw [World.onlyL_self, World.onlyR_self]
  · exact World.ExtW.refl hW
  · exact V


/-- The right evaluates `t₂` alone to a value `R` relates to the left's `v₁`. -/
def Rel.runR (R : Rel) (k : Nat) (W : World) (v₁ : MVal) (t₂ : Term) : Prop :=
  ∃ (v₂ : MVal) (E₂ : Env), (t₂, W.ε₂) ⇓ (v₂, E₂) ∧ World.Ext k W (W.onlyR E₂) ∧
    R k (W.onlyR E₂) v₁ v₂

/-- A value evaluates to itself, and the right does not move. -/
lemma Rel.runR.value {R : Rel} {k W} {v₁ v₂ : MVal} : W.Wf k → R k W v₁ v₂ →
    Rel.runR R k W v₁ v₂.val := by
  intro hW V
  refine ⟨v₂, W.ε₂, .value v₂.property, ?_, ?_⟩ <;> rw [World.onlyR_self]
  · exact World.ExtW.refl hW
  · exact V

lemma Rel.runR.imp {R R' : Rel} {k W v₁ t₂} : (∀ W' v₂, R k W' v₁ v₂ → R' k W' v₁ v₂) →
    Rel.runR R k W v₁ t₂ → Rel.runR R' k W v₁ t₂ := by
  intro h H
  obtain ⟨v₂, E₂, R₂, X, V⟩ := H
  exact ⟨v₂, E₂, R₂, X, h _ _ V⟩

/-- `runR` gives related terms, the left's being a value. -/
lemma Rel.runR.toTRel {A k W} {v₁ : MVal} {t₂} : Rel.runR (VRel · A) k W v₁ t₂ →
    TRel k A W v₁.val t₂ := by
  intro H
  obtain ⟨v₂, E₂, R₂, X, V⟩ := H
  exact TRel.intro (W' := W.onlyR E₂) (.value v₁.property) R₂ X V

end Equality
