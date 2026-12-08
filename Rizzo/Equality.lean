import Rizzo.Equality.Syntax
import Rizzo.Equality.Shift
import Rizzo.Equality.Usage
import Rizzo.Equality.DupSpine
import Rizzo.Equality.Theory
import Rizzo.Equality.Instantiate
import Rizzo.Equality.Conv
import Rizzo.Equality.Channels
import Rizzo.Equality.Allocation
import Rizzo.Equality.Renaming
import Rizzo.Equality.Worlds
import Rizzo.Equality.Ownership
import Rizzo.Equality.Relation
import Rizzo.Equality.Causality
import Rizzo.Equality.Properties
import Rizzo.Equality.Subst
import Rizzo.Equality.Signals
import Rizzo.Equality.Compat
import Rizzo.Equality.MuMachine
import Rizzo.Equality.Mu
import Rizzo.Equality.MuModes
import Rizzo.Equality.MuStable
import Rizzo.Equality.Reflexivity
import Rizzo.Equality.Symmetry
import Rizzo.Equality.Owned
import Rizzo.Equality.WorldSwap
import Rizzo.Equality.Chains
import Rizzo.Equality.Join
import Rizzo.Equality.Moments
import Rizzo.Equality.TickWorlds
import Rizzo.Equality.Laws
import Rizzo.Equality.Never
import Rizzo.Equality.Watch
import Rizzo.Equality.WatchUnit
import Rizzo.Equality.Select
import Rizzo.Equality.SelectAssoc
import Rizzo.Equality.BetaStable
import Rizzo.Equality.Congr
import Rizzo.Equality.Beta
import Rizzo.Equality.BetaAffine
import Rizzo.Equality.BetaNow
import Rizzo.Equality.BetaChain
import Rizzo.Equality.StoredTails
import Rizzo.Equality.Keep
import Rizzo.Equality.Renew
import Rizzo.Equality.WatchMap
import Rizzo.Equality.Validity
import Rizzo.Equality.Contexts
import Rizzo.Equality.Observation
import Rizzo.Equality.Adequacy
import Rizzo.Equality.Calc
import Rizzo.Equality.Refutation
import Rizzo.Equality.Derived

/-!
An equational theory for Rizzo and its soundness for contextual equivalence.
Names live in `Equality` (the unary relation owns the root `VRel`, `TRel`, `CRel`),
except the `Term.*`/`Typ.*` extensions and `Usage`. Suffixes `₁`/`₂` and `L`/`R`
name a machine's side; in rule names `L`/`R` give the argument position.
-/
