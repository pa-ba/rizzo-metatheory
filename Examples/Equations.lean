import Examples.Equations.Map
import Examples.Equations.Definitions
import Examples.Equations.CalcTests
import Examples.Equations.Switch
import Examples.Equations.Join
import Examples.Equations.Scan
import Examples.Equations.Zip
import Examples.Equations.Sample
import Examples.Equations.Filter
import Examples.Equations.Interleave
import Examples.Equations.Alternate
import Examples.Equations.Newchan
import Examples.Equations.Applicative

/-!
Derivations of signal laws in the equational theory, as calculations.
-/

namespace Equality

/-! ### The derivations use Derived.lean's wrappers, not the constructors with variable premises -/

open Lean in
#guard_msgs in
run_meta do
  let rules := #[``EqJ.appE_id, ``EqJ.appE_comp, ``EqJ.select_neverL, ``EqJ.select_neverR,
    ``EqJ.select_appE, ``EqJ.select_diag_tail, ``EqJ.select_diag_fst,
    ``EqJ.select_comm, ``EqJ.select_assoc, ``EqJ.tail_self]
  let env ← getEnv
  for (m, d) in env.header.moduleNames.zip env.header.moduleData do
    unless (`Examples.Equations).isPrefixOf m do continue
    for ci in d.constants do
      let some v := (match ci with
        | .thmInfo t => some t.value
        | .defnInfo t => some t.value
        | _ => none) | continue
      for r in v.getUsedConstants do
        if rules.contains r then logInfo m!"{ci.name} uses {r}"

end Equality
