import AsyncRaTT.Types
import AsyncRaTT.Terms
import AsyncRaTT.Context
import AsyncRaTT.Typing
import AsyncRaTT.Substitution
import AsyncRaTT.Semantics
import AsyncRaTT.Deterministic
import AsyncRaTT.ToRizzo
import AsyncRaTT.Embedding.AuxTerms
import AsyncRaTT.Embedding.Worlds
import AsyncRaTT.Embedding.LogicalRelation
import AsyncRaTT.Embedding.Properties
import AsyncRaTT.Embedding.Tail
import AsyncRaTT.Embedding.Compat
import AsyncRaTT.Embedding.Delay
import AsyncRaTT.Embedding.Fundamental
import AsyncRaTT.Embedding.Adequacy
import AsyncRaTT.Embedding.Trace
import AsyncRaTT.Embedding.Bisimulation
import AsyncRaTT.Examples

/-!
Async RaTT (Bahr & Møgelberg, JFP 2026) without pull channels and with
signals as the only guarded recursive type, and its translation into
Rizzo, which preserves types and the operational semantics.

Design decisions and deviations from the paper:

* `Sig A` is a primitive type (no type variables, no pull channels);
  `into`/`out` are specialised to signals.
* `into` and `recNat` carry type annotations, which the translation needs.
* `Term`/`ClockExp` and `HasType`/`ClockTy` are mutually inductive; use
  `induction T using HasType.rec (motive_2 := ...)`.
* `Γ^□` is represented by a lock: `Γ, 🔒, Γ'` behaves like `Γ^□, Γ'`.
* The semantics substitutes closed values; locations carry their clock, so
  allocation is deterministic.
* A program has any number of output signals (a product, `Typ.IsSigs`); a
  `ReactStep` advances, left to right, the outputs whose clock has the input.
* The translation binds each tick's value to a variable replacing the
  consuming `adv`/`select`, so it also covers `delay`s with any clock.
* The logical relation relates an Async RaTT tail to `tail L`, not to the
  tail `L` stores, since `L` may later point to another signal's tail.
* `□ A` becomes `𝟭 ⟶ A`: erasing `□` breaks the semantics, as Async RaTT
  re-evaluates at each `unbox` (see `AsyncRaTT.boxCex`).
-/
