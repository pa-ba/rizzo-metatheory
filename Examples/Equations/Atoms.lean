import Examples.WellTyped.SignalCombinators
import Rizzo.Equality.Derived

/-!
The `eq_atom` registrations of the signal combinators.
-/

-- kept folded in calculations; each registration generates the closedness/usage/substitution and unfolding lemmas
eq_atom Term.map using HasType.map

eq_atom Term.const using HasType.const

eq_atom Term.switch using HasType.switch

eq_atom Term.switchS using HasType.switchS
eq_atom Term.switchR using HasType.switchR

eq_atom Term.switchAt using HasType.switchAt

eq_atom Term.joinS using HasType.joinS

eq_atom Term.scan using HasType.scan
eq_atom Term.scanMap using HasType.scanMap

eq_atom Term.scanAwait using HasType.scanAwait

eq_atom Term.sample using HasType.sample
eq_atom Term.sampleWith using HasType.sampleWith

eq_atom Term.zip using HasType.zip
eq_atom Term.zipWith using HasType.zipWith

eq_atom Term.mapMaybe using HasType.mapMaybe
eq_atom Term.filter using HasType.filter
eq_atom Term.filterMap using HasType.filterMap
eq_atom Term.filterSig using HasType.filterSig

eq_atom Term.interleave using HasType.interleave
