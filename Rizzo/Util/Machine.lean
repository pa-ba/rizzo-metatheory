import Rizzo.Util.Notation
import Rizzo.Util.ReflectSteps

/-!
Tactics for running concrete programs on the machine by reflection.
-/

open Term

---------------------------------------------------
-- Side-condition tactics shared by the examples --
---------------------------------------------------

/-- Discharge a `l ∉ η` freshness side condition for a concrete heap. -/
macro "fresh_loc" : tactic =>
  `(tactic| simp [AList.mem_keys, AList.keys, AList.concat, List.keys])

----------------------------------------------------------------------
-- Proof-by-reflection drivers for the operational/update semantics --
----------------------------------------------------------------------

/-- Close a freshness/disjointness/`ticked` side goal for a concrete heap. -/
macro "side" : tactic =>
  `(tactic|
    first
      | rfl
      | decide
      | (simp only [AList.Disjoint, AList.mem_keys, AList.keys, List.keys,
            AList.cons, AList.concat, Store.insert, Store.alloc, AList.alloc,
            Store.empty_now, Store.empty_earlier]; decide))

/-- Close a concrete evaluation goal `(t, ε) ⇓ (v, ε')` by reflection. -/
macro "eval_refl" : tactic =>
  `(tactic| exact Reflect.evalF_sound 100000 _ _ _ _ (by rfl))

/-- Close a concrete advance goal `(s, ε) [e]⇘ (v, ε')` by reflection. -/
macro "adv_refl" : tactic =>
  `(tactic| exact Reflect.advF_sound 100000 _ _ _ _ _ (by rfl))

/-- One update step that skips the processed signal (its tail has not ticked). -/
macro "update_skip" : tactic =>
  `(tactic| (apply Update.skip <;> side))

-- One update step that advances the processed signal (its tail has ticked).
macro "update_adv_refl" : tactic =>
  `(tactic|
    (apply Reflect.Update.adv_L
     all_goals (try (adv_refl; done))
     all_goals (try (first | exact Store.lookup_insert _ _ _ _ | rfl))
     all_goals side))

-- Drive an `[e]⇒*` (update sequence) by reflection
macro "update_tac_refl" : tactic =>
  `(tactic|
    repeat (first
      | apply Updates.nil
      | (apply Updates.cons; focus (first | update_adv_refl | update_skip))))

/-- A reaction step `(v, η, Δ) [e]⟹ (v, η', Δ)` by reflection, unfolding the heap `η`. -/
macro "react_refl " η:ident : tactic =>
  `(tactic|
    (apply ReactStep.react
     case D => side
     case D' => side
     simp only [$η:ident]
     update_tac_refl))
