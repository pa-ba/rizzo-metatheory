# Lean formalisation of Rizzo

This repository contains the Lean formalisation of Rizzo as presented
in the paper [Simple Modal Types for Functional Reactive Programming](paper.pdf).
This file maps the paper to the formalisation and lists its files; each
file starts with a module doc that says what it is about.

## How to check this formalisation

To check the formalisation, you can build this project by issuing
the command `lake build`. Alternatively, you can open the file
[Rizzo.lean](Rizzo.lean) in VS Code. The embedding of Async RaTT can be
checked on its own with `lake build AsyncRaTT`.

## The paper in Lean

### Theorems and lemmas

- [Theorem 4.1 (i)](Rizzo/MainResults.lean#L11)
- [Theorem 4.1 (ii)](Rizzo/MainResults.lean#L31)
- [Theorem 4.2 (part 1)](Rizzo/MainResults.lean#L123)
- [Theorem 4.2 (part 2)](Rizzo/MainResults.lean#L132)
- [Corollary 4.3 (i)](Rizzo/MainResults.lean#L93)
- [Corollary 4.3 (ii)](Rizzo/MainResults.lean#L106)
- [Corollary 4.4](Rizzo/MainResults.lean#L76)
- [Theorem 4.5](Rizzo/MainResults.lean#L142)

- Sect. 5.1, the calculations: `map id = id` and
  `map f ∘ map g = map (f ∘ g)` in [Map](Examples/Equations/Map.lean)
  (`map_id`, `map_map`), `sample (map π₁ (zip xs ys)) = sample xs` in
  [Zip](Examples/Equations/Zip.lean#L1451) (`sample_map_fst_zip`), and
  the non-law `map π₁ (zip xs ys) ≠ xs` in
  [Clocks](Examples/Machine/Clocks.lean#L33) (`mapFstZip_not_derivable`)
- [Theorem 5.1](Rizzo/Equality/Adequacy.lean#L582) (`EqJ.sound_ctx`;
  restated in Appendix C)
- [Theorem 6.1](AsyncRaTT/ToRizzo.lean#L333)
  (`ToRizzo.translate_typing`; for open terms `ToRizzo.tr_typing`;
  restated in Appendix E)
- [Theorem 6.2](AsyncRaTT/Embedding/Adequacy.lean#L295)
  (`ToRizzo.translate_run`; runs of the reactive semantics of Async RaTT
  are `AsyncRaTT.Run`; restated in Appendix E)

### Definitions

- [Fig. 1, events](Rizzo/Env.lean#L16)
- [Fig. 1, terms](Rizzo/Terms.lean#L10)
- [Fig. 1, values](Rizzo/Terms.lean#L269)
- [Fig. 1, types](Rizzo/Types.lean#L6)
- [Fig. 2](Rizzo/Types.lean#L37)
- [Fig. 3](Rizzo/Typing.lean#L15) (These are in fact the typing rules
  for the generalised typing judgement from sect. 4.3. Fig. 3 is the
  special case for when H is empty.)
- [Sect. 2.2, clock of a delayed computation](Rizzo/Clocks.lean#L660)
- [Fig. 5, FRP library](Examples/WellTyped/SignalCombinators.lean)
  (`map`, `mkSig` and `zip` in [Combinators](Rizzo/Util/Combinators.lean))
- [Fig. 6 and sect. 3.2, GUI library and application](Examples/WellTyped/GUI.lean)
- [Sect. 4, machine values](Rizzo/Terms.lean#L75)
- [Fig. 7, evaluation semantics](Rizzo/Semantics.lean#L13)
- [Fig. 7, fmap](Rizzo/Terms.lean#L148)
- [Fig. 8, advance semantics](Rizzo/Semantics.lean#L66)
- [Fig. 8, update semantics](Rizzo/Semantics.lean#L84)
- [Fig. 8, step semantics (reactive step)](Rizzo/Semantics.lean#L114)
- [Fig. 8, step semantics (init step)](Rizzo/Semantics.lean#L127)
- [Fig. 8, reactive evaluation semantics](Rizzo/Semantics.lean#L153)
- [Fig. 8, event typing judgement](Rizzo/Typing.lean#L104)
- [Fig. 8, ticked predicate](Rizzo/Env.lean#L337)
- [Fig. 8, tail reference stored by an update (`Heap.tailOf`)](Rizzo/Env.lean#L263)
- [Sect. 4.4.4, clock of a delayed computation (in the machine)](Rizzo/Clocks.lean#L37)
- [Fig. 9, 'now' heap typing judgement](Rizzo/Typing.lean#L70)
- [Fig. 9, 'earlier' heap typing judgement](Rizzo/Typing.lean#L116)
- [Fig. 9, environment typing judgement](Rizzo/Typing.lean#L134)
- [Fig. 10, selected computation rules](Rizzo/Equality/Theory.lean#L151):
  constructors of `EqJ`, (E1) `beta`, (E2) `case_in1` and `case_in2`,
  (E3) `sum_eta`, (E4) `eta`, (E5) `pr1_beta` and `pr2_beta`,
  (E6) `prod_eta`, (E7) `unit_eta`, (E8) `fix_unfold`, (E9) `sig_eta`,
  (E11) `tail_sig` (an owned equation), (E12) `appE_id`, (E13) `appE_comp`,
  (E14) `appA_id`, (E15) `appA_comp`, (E16) `appA_delay`,
  (E17) `appA_interchange`, (E18) `select_appE`, (E19) `select_comm`,
  (E20) `select_assoc`, (E21) `appE_never`, (E22) `select_neverR`,
  (E23) `watch_never`; (E10) is derived, `EqJ.head_sig` in
  [Instantiate](Rizzo/Equality/Instantiate.lean#L150)
- [Fig. 11, selected structural rules](Rizzo/Equality/Theory.lean#L151):
  (E24) is derived, [`EqJ.subst`](Rizzo/Equality/Theory.lean#L727);
  constructors of `EqJ`, (E25) `eq_of_own`, (E26) `sig`, (E27) `own_eq`,
  (E28) `fix_unique`
- Sect. 5.2, observational equality up to a renaming of channels
  (`ObsEqρ` in [Observation](Rizzo/Equality/Observation.lean#L27)) and the
  typing of one-hole contexts (`TermCtx.Typed` in
  [Contexts](Rizzo/Equality/Contexts.lean#L87))
- Sect. 6.3, the translation of Async RaTT into Rizzo
  (`ToRizzo.trTyp`, `ToRizzo.trChanCtx` and `ToRizzo.translate` in
  [ToRizzo](AsyncRaTT/ToRizzo.lean#L24))

### Appendices

Appendix A, operational properties:

- [Lemma A.1 (i)](Rizzo/Deterministic.lean#L248)
- [Lemma A.1 (ii)](Rizzo/Deterministic.lean#L235)
- [Proposition A.2 (i)](Rizzo/Preservation.lean#L37)
- [Proposition A.2 (ii)](Rizzo/Preservation.lean#L158)
- [Proposition A.2 (iii)](Rizzo/Preservation.lean#L262)
- [Proposition A.2 (iv) part 1](Rizzo/Preservation.lean#L379)
- [Proposition A.2 (iv) part 2](Rizzo/Preservation.lean#L386)
- [Proposition A.2 (v)](Rizzo/Preservation.lean#L299)
- [Lemma A.3](Rizzo/Typing.lean#L508)
- [Lemma A.4 (part 1)](Rizzo/Preservation.lean#L343)
- [Lemma A.4 (part 2)](Rizzo/Preservation.lean#L357)
- [Proposition A.5 (i)](Rizzo/Progress.lean#L9)
- [Proposition A.5 (ii)](Rizzo/Progress.lean#L19)
- [Proposition A.5 (iii)](Rizzo/Progress.lean#L111)
- [Proposition A.5 (iv)](Rizzo/Progress.lean#L187)
- [Proposition A.5 (v)](Rizzo/Progress.lean#L176)
- [Lemma A.6](Rizzo/Semantics.lean#L198)
- [Proposition A.7](Rizzo/FundamentalProperty.lean#L13)
- [Lemma A.8 (part 1)](Rizzo/LogicalRelation/Properties.lean#L372)
- [Lemma A.8 (part 2)](Rizzo/LogicalRelation/Properties.lean#L379)
- [Lemma A.8 (part 3)](Rizzo/LogicalRelation/Properties.lean#L568)
- [Corollary A.9](Rizzo/FundamentalProperty.lean#L288)
- [Proposition A.10](Rizzo/Clocks.lean#L636)
- [Proposition A.11](Rizzo/Clocks.lean#L928)
- [Fig. 12, value logical relation](Rizzo/LogicalRelation/Core.lean#L13)
- [Fig. 12, term logical relation](Rizzo/LogicalRelation/Core.lean#L42)
- [Fig. 12, context logical relation](Rizzo/LogicalRelation/Core.lean#L88)
- [Fig. 12, heap logical relation](Rizzo/LogicalRelation/Properties.lean#L542)

Appendix B, example runs of the machine:

- [The runs](Examples/Machine.lean):
  [`sample_run`](Examples/Machine/Sample.lean#L97),
  [`filter_run`](Examples/Machine/Filter.lean#L79),
  [`switch_run`](Examples/Machine/Switch.lean#L102)

Appendix C, the equational theory:

- [Proposition C.1](Rizzo/Equality/Theory.lean#L457)
  (`EqJ.presupposition`)
- [Figs. 13 and 14, usage and duplicability](Rizzo/Equality/Syntax.lean)
  (`Term.usage`, `Term.dup`, `Term.dupAt`; the duplicability by the head
  of an application in [DupSpine](Rizzo/Equality/DupSpine.lean))
- [Figs. 15–18, the rules of the judgements](Rizzo/Equality/Theory.lean)
  (`EqJ`, with the uniqueness of fixed points as the constructor
  `EqJ.fix_unique`); a rule takes terms where `EqJ.subst` admits any term
  for its variables, and variables only where it restricts them; the rules
  of `Ⓔ` and `select` in their `▹` forms in
  [Derived](Rizzo/Equality/Derived.lean) (`fmapE_comp`, `select_fmapE`, …)
- [Proposition C.2](Rizzo/Equality/Derived.lean#L294)
  (`EqJ.own_of_sig_never`, `EqJ.sig_never_of_own`; at `Ⓔ (Sig A)`
  `EqJ.own_of_sig`, `EqJ.sig_of_own`)
- Fig. 19, derived rules: Subst and Fun-Ext in
  [Theory](Rizzo/Equality/Theory.lean) (`EqJ.subst` and
  `EqJ.funext_stable`, both for `=` and `≗`), Head in
  [Instantiate](Rizzo/Equality/Instantiate.lean#L150) (`EqJ.head_sig`),
  Select-Never-L in [Derived](Rizzo/Equality/Derived.lean#L239)
  (`EqJ.select_neverL`)
- [Fig. 20, signal combinators](Examples/WellTyped/SignalCombinators.lean)
  (`renew` and `zip` in [Combinators](Rizzo/Util/Combinators.lean), since
  rules name them)
- Figs. 21–25, the laws: [Map](Examples/Equations/Map.lean),
  [Switch](Examples/Equations/Switch.lean) and
  [Join](Examples/Equations/Join.lean) (Fig. 21),
  [Interleave](Examples/Equations/Interleave.lean) (Fig. 22),
  [Sample](Examples/Equations/Sample.lean) and
  [Scan](Examples/Equations/Scan.lean) (Fig. 23),
  [Zip](Examples/Equations/Zip.lean) (Fig. 24),
  [Filter](Examples/Equations/Filter.lean) (Fig. 25)
- [Fig. 26, equations that are not derivable](Examples/Machine.lean)
  (`*_not_derivable`, and `*_not_own_congr` for the congruences of `≗` at
  binding positions)
- [Proposition C.3, the defining equations](Examples/Equations/Definitions.lean)
  (`map_sig`, `scan_sig`, `switch_sig`, `sample_sig`, `renew_sig`; `joinS_sig` in
  [Join](Examples/Equations/Join.lean), `filterSig_sig` in
  [Filter](Examples/Equations/Filter.lean), `zipWith_sig`, `zip_sig` in
  [Zip](Examples/Equations/Zip.lean))
- [Sect. C.7, contexts and their typing](Rizzo/Equality/Contexts.lean#L14)
  (`TermCtx`, `TermCtx.plug`, `TermCtx.Typed`)
- Theorem 5.1, restated: see above (with `k[s/x]`, `EqJ.sound_sub`), with
  the observational equality `ObsEqρ` of
  [Observation](Rizzo/Equality/Observation.lean)
- [Definition C.4](Rizzo/Equality/Observation.lean#L109)
  (`RunRelOn`, the game `RunRel` over the machine's steps)
- [Theorem C.5](Rizzo/Equality/Adequacy.lean#L600)
  (`EqJ.sound_ctx_run`; with `k[s/x]`, `EqJ.sound_sub_run`)

Appendix E, the embedding of Async RaTT:

- [Fig. 27, the Async RaTT fragment](AsyncRaTT/Typing.lean), with its
  [types](AsyncRaTT/Types.lean) and [terms](AsyncRaTT/Terms.lean)
- Theorems 6.1 and 6.2, restated: see above
- [Theorem E.1](AsyncRaTT/Embedding/Adequacy.lean#L275)
  (`ToRizzo.translate_adequate`)
- [Corollary E.2](AsyncRaTT/Embedding/Trace.lean#L71)
  (`ToRizzo.translate_trace_eq`)
- [Corollary E.3](AsyncRaTT/Embedding/Bisimulation.lean#L90)
  (`ToRizzo.translate_bisimilar`)

Appendix F, memory management:

- [Definition F.1](Rizzo/GarbageCollection.lean#L24) (`SafeGc`)
- [Fig. 28, the collected semantics](Rizzo/GarbageCollection.lean#L37)
  (`UpdatesGc`, `ReactStepGc`, `StepsGc`, `ReactsGc`)
- The example run of Sect. F.3:
  [GarbageCollection](Examples/Machine/GarbageCollection.lean)
  (`deadSig_reacts`, `deadSig_reactsGc`)
- [Theorem F.2](Rizzo/GarbageCollection.lean#L1259) (`Steps.gc_sim`)
- [Corollary F.3 (i)](Rizzo/Equality/Observation.lean#L235)
  (`Reacts.gc_obs`)
- [Corollary F.3 (ii)](Rizzo/Equality/Observation.lean#L243)
  (`StepsGc.sim_sym`)
- [Corollary F.4](Rizzo/Equality/Observation.lean#L347)
  (`InitStep.gc_run`)

## Main results of the equational theory and the embedding

| Result | Lean | File |
|---|---|---|
| Every derivable equation holds in the logical relation | `EqJ.logEq` | [Validity](Rizzo/Equality/Validity.lean) |
| The binary fundamental property | `reflexivity` | [Reflexivity](Rizzo/Equality/Reflexivity.lean) |
| Tick worlds exist | `Tick.exists` | [TickWorlds](Rizzo/Equality/TickWorlds.lean) |
| Adequacy of the relation | `LogEq.Plus.adequacy`, `LogEq.Plus.runRel` | [Adequacy](Rizzo/Equality/Adequacy.lean) |
| Equated programs show the same after any events, up to the names of the channels they allocate; at a value type they are equal | `EqJ.sound_obs`, `EqJ.sound_value` | [Adequacy](Rizzo/Equality/Adequacy.lean) |
| … substituted into any program, and in the game in which events may be on allocated channels | `EqJ.sound_sub`, `EqJ.sound_run`, `EqJ.sound_sub_run` | [Adequacy](Rizzo/Equality/Adequacy.lean) |
| … in any context, which may bind the equation's variables, also in the game | `EqJ.sound_ctx`, `EqJ.sound_ctx_run` | [Adequacy](Rizzo/Equality/Adequacy.lean) |
| The defining equations of `map`, `scan`, `switch` and `sample` at a `::`, of `renew` at a signal variable, the tail of `map` | `map_sig`, `scan_sig`, `switch_sig`, `sample_sig`, `renew_sig`, `tail_map` | [Definitions](Examples/Equations/Definitions.lean) |
| Laws of `map` and `const` | `map_id`, `map_map`, `map_const` | [Map](Examples/Equations/Map.lean) |
| Laws of `switch` | `map_switch`, `switch_switch`, `switch_tail_self`, `switch_keep`, `switch_keep_fmapE`, `switchAt_const` | [Switch](Examples/Equations/Switch.lean) |
| The switching join `joinS`: its defining equation at a `::`, its head, and the monad laws of `Sig` with unit `const` and multiplication `joinS` (unit laws, naturality, associativity) | `joinS_sig`, `head_joinS`, `joinS_const`, `joinS_map_const`, `map_joinS`, `joinS_joinS` | [Join](Examples/Equations/Join.lean) |
| Fusion of `scan`s, `scan` after a `map`, `scan` across a `switch`, scanning with the newest element, `scan` as a `scanAwait` of the tail | `map_scan`, `scan_scan`, `scan_scanMap`, `scan_map`, `scan_map_var`, `scanAwait_map`, `scan_switch`, `scan_newest`, `scan_as_scanAwait` | [Scan](Examples/Equations/Scan.lean) |
| Laws of `zip` and `zipWith`: associativity, `switch`, naturality for a stable function, banana split, `sample` of the first projection, a signal with a map of itself, two maps of one signal, unzip | `zip_assoc`, `zip_switch`, `zip_map`, `zip_scan`, `sample_map_fst_zip`, `zipWith_self_map`, `zipWith_map_self`, `zip_self_map`, `zipWith_map_map`, `zipWith_unzip`, `zip_unzip`, `map_prod_eta` | [Zip](Examples/Equations/Zip.lean) |
| Laws of `sample`, one signal sampled twice, `renew` on no event, sampling a `zip` and the associativity of `sample` | `sample_self`, `sample_map`, `sample_renew`, `sampleWith_twice`, `sample_twice`, `renew_never`, `sample_zip`, `sample_assoc` | [Sample](Examples/Equations/Sample.lean) |
| Laws of `filter`, `filterMap` and `filterSig`, some of them at a value type or as owned equalities only | `filter_as_filterMap`, `filterMap_filterMap`, `filter_filter`, `map_filter`, `sig_as_mkSig`, `mkSig_head_tail`, the unit and zero laws `filter_true`, `filterMap_just` (as equations under `::`: `filter_true_cons`, `filterMap_just_cons`), `filterMap_just_map`, `filter_false`, `filterMap_nothing`, `tail_filterSig`, `filterSig_true`, `filterSig_false` | [Filter](Examples/Equations/Filter.lean) |
| Laws of `interleave`: commutativity, associativity, naturality | `interleave_comm`, `interleave_assoc`, `interleave_natural` | [Interleave](Examples/Equations/Interleave.lean) |
| Laws of the allocation of channels | `newchan_drop`, `newchan_float`, `newchan_swap`, `dup_value` | [Newchan](Examples/Equations/Newchan.lean) |
| `Ⓐ` as a commutative applicative functor: identity, composition, homomorphism, interchange, the functor law of `delay f ⊛ a` for composition, commutativity, discarding | `appA_identity`, `appA_composition`, `appA_homomorphism`, `appA_interchange`, `appA_map_comp`, `appA_commutative`, `appA_discard`, `appA_discard_first` | [Applicative](Examples/Equations/Applicative.lean) |
| Equations that are not derivable | `*_not_derivable`, `*_not_own_congr` | [Machine](Examples/Machine.lean) |
| The translation of Async RaTT into Rizzo preserves types, and the operational semantics: fundamental property, adequacy, equal output traces, bisimilarity | `ToRizzo.translate_typing`, `ToRizzo.fundamental`, `ToRizzo.translate_adequate`, `ToRizzo.translate_run`, `ToRizzo.translate_trace_eq`, `ToRizzo.translate_bisimilar` | [AsyncRaTT](AsyncRaTT.lean) |

## Files

### Metatheory: [Rizzo](Rizzo)

The syntax, the type system and the operational semantics of Rizzo,
its main results (productivity, causality, type preservation), proved
by a logical relation, the correspondence of the ticked predicate
and the clock of a delayed computation, and memory management between
signal updates.

- [Types](Rizzo/Types.lean): the syntax of types and well-formed types
- [TypeSubstitution](Rizzo/TypeSubstitution.lean): substitution of types;
  the body of a μ-type (`Typ.muBody`), the frozen functor of `fmap`
  (`Typ.freeze`) and the value types (`Typ.IsValueType`)
- [Terms](Rizzo/Terms.lean): terms, machine values, values and `fmap`
- [Substitution](Rizzo/Substitution.lean): substitutions and their lemmas
- [AList](Rizzo/AList.lean): additions to Mathlib's association lists
- [Env](Rizzo/Env.lean): events, channel contexts, stores, heaps and
  environments
- [Typing](Rizzo/Typing.lean): the typing judgements of terms, events,
  heaps and environments
- [Semantics](Rizzo/Semantics.lean): the evaluation, advance, update and
  step semantics
- [Inversion](Rizzo/Inversion.lean): inversions of evaluation and
  eliminations at values
- [Deterministic](Rizzo/Deterministic.lean): the semantics is
  deterministic
- [Preservation](Rizzo/Preservation.lean): type preservation
- [Progress](Rizzo/Progress.lean): progress
- [LogicalRelation](Rizzo/LogicalRelation.lean) (with
  [Basic](Rizzo/LogicalRelation/Basic.lean),
  [Core](Rizzo/LogicalRelation/Core.lean),
  [Properties](Rizzo/LogicalRelation/Properties.lean),
  [Fundamental](Rizzo/LogicalRelation/Fundamental.lean),
  [Functorial](Rizzo/LogicalRelation/Functorial.lean)): the logical
  relation by which progress is proved
- [FundamentalProperty](Rizzo/FundamentalProperty.lean): its fundamental
  property
- [MainResults](Rizzo/MainResults.lean): productivity, causality and type
  preservation of the step semantics
- [Clocks](Rizzo/Clocks.lean): the ticked/clock and clock/machine clock
  correspondences
- [Frame](Rizzo/Frame.lean): evaluation in a larger heap, up to a
  renaming (`Eval.ren`, `Eval.frame_value`); renamings of channels
  (`ChanRen`)
- [Updates](Rizzo/Updates.lean): how a reactive step processes the
  signals of the earlier heap (`RTick`, `RTick.processed`), for the
  embedding and the equational theory
- [GarbageCollection](Rizzo/GarbageCollection.lean): memory management
  between signal updates: safe collections (`SafeGc`), the step
  semantics with collections (`UpdatesGc`, `StepsGc`, `ReactsGc`), and
  that its runs produce the results of the plain runs, up to the names
  of the channels that the runs allocate (`Steps.gc_sim`); the
  simulation behind it, also on events on allocated channels and with a
  step of the plain machine alone (`ReactStepGc.sim`,
  `ReactStep.alone`)
- [SimpleObservation](Rizzo/SimpleObservation.lean): Async RaTT's
  notion of output as a special case of Rizzo's semantics (`SigTrace`),
  for the embedding

### Tools: [Rizzo/Util](Rizzo/Util)

Writing, checking and running programs
([Util.lean](Rizzo/Util.lean)). The notation, the type checker and the
combinators are used by the formalisation and the examples, the
evaluators by the refutations ([Refutation](Rizzo/Equality/Refutation.lean))
and the examples, and the tactics that run programs by the examples only.

- [Notation](Rizzo/Util/Notation.lean): terms with named variables,
  `[rz| …]`, `termdef`, `valdef`, in the paper's notation (`v @ d`,
  `left`/`right`/`both`, `&&`, `>>=`, application without `⬝`)
- [Data](Rizzo/Util/Data.lean): data types for examples, numerals
  (`Term.numeral`), the recursor of natural numbers and its evaluation,
  `true`/`false` and `just`/`nothing`
- [Check](Rizzo/Util/Check.lean): the proof-producing type checker,
  `eq_tc` and `type_check [defs] using [lemmas]`
- [Atoms](Rizzo/Util/Atoms.lean): terms as Lean expressions, the
  combinators kept folded and the evaluation of substitutions (`evalT`)
- [Print](Rizzo/Util/Print.lean): printing terms in the notation
- [Combinators](Rizzo/Util/Combinators.lean): `f ▹ d` (`fmapE`), `v @ d`
  (`atOp`), `comp`, `mkSig` and `renew`
- [Reflect](Rizzo/Util/Reflect.lean): evaluators for `⇓` and `⇘`,
  proved sound
- [Machine](Rizzo/Util/Machine.lean): the tactics that run programs by
  reflection
- [ReflectSteps](Rizzo/Util/ReflectSteps.lean): whole runs by reflection
  (`Reflect.runF`, `Reflect.reactsF`), the channels a run shows
  (`Reflect.shownF`) and strategies of the environment (`Strategy`,
  `Reflect.gameF`)

### Equational theory: [Rizzo/Equality](Rizzo/Equality)

An equational theory for full Rizzo, whose programs allocate channels
as they run (`newchan`), and its soundness for contextual equivalence,
up to the names of the channels the programs allocate, proved by a
binary logical relation. [Equality.lean](Rizzo/Equality.lean) states the
naming conventions of the directory.

The judgement:

- [Shift](Rizzo/Equality/Shift.lean): weakening (`Term.shift`) and
  single substitution (`Term.inst`), their substitution and typing
  lemmas, and their iterations
- [Usage](Rizzo/Equality/Usage.lean): the scale `Usage`, `0 < 1 < ω < Ω`
  (`\many` ↔ `Usage.many`, `\thunk` ↔ `Usage.thunk`), of how often and
  when a variable is used, and its algebra
- [Syntax](Rizzo/Equality/Syntax.lean): the side conditions of the rules:
  the usage (`Term.usage`), the duplicability (`Term.dup`, `Term.dupAt`),
  stable and repeatable terms, polynomial functors, and substitutions at a variable
  a term does not use (`Term.NoVar.inst_irrel`, …)
- [DupSpine](Rizzo/Equality/DupSpine.lean): the paper's equations for
  the duplicability of an application by its head (`Term.dup_apps_lam`, …)
- [Theory](Rizzo/Equality/Theory.lean): the judgement `EqJ`, of equations
  and of owned equations (`EqJ … .own`, whose rules include `own_sig`,
  the congruence at both arguments of `::`), its rules, among them the
  uniqueness of guarded fixed points (`EqJ.fix_unique`), and derived rules
- [Instantiate](Rizzo/Equality/Instantiate.lean): the derived rules the
  calculations use: `EqJ.instantiate` (`SubstCond`),
  `EqJ.instantiate_let`, `EqJ.beta_obs`
- [Conv](Rizzo/Equality/Conv.lean): operational interchangeability
  (`Conv`), which gives the computation rules whose two sides the machine
  evaluates alike (`Conv.logEq`)

The logical relation:

- [Channels](Rizzo/Equality/Channels.lean): the channels of two machines,
  related by a renaming (`Chans`), and what they receive in a
  tick (`TickEv`, `Chans.ValRel`)
- [Worlds](Rizzo/Equality/Worlds.lean): worlds with islands (`World`,
  `IslandOf`), linked signals (`World.Linked`), tick worlds (`TickW`,
  `Reest`) and well-formed worlds
- [Ownership](Rizzo/Equality/Ownership.lean): what a stored tail owns in
  a tick (`Past`, `Seen`, `World.ExtK`, `Pass`)
- [Relation](Rizzo/Equality/Relation.lean): the relation (`VRelE`,
  `VRel`), the relation between stored tails (`OwnRel`), and the meaning
  of open equations (`LogEq`, `LogEq.Plus`)
- [Causality](Rizzo/Equality/Causality.lean): the relation at an index
  depends on the environment only up to it (`VRelE.level_congr`,
  `VRelE.mu_eq_of_mono`)
- [Properties](Rizzo/Equality/Properties.lean): monotonicity, downward
  closure, closedness and typing of related values (`VRel.mono`,
  `VRel.down`, `VRel.typed`), `Tick.ext`
- [Subst](Rizzo/Equality/Subst.lean): the relation at a μ-type unfolded
  (`VRelE.mu_unfold`), and type substitution; values of a value type are
  related in every world (`VRel.data_any`)
- [Signals](Rizzo/Equality/Signals.lean): the relation across a tick
  (`VRel.tick`, `World.Linked.tick`, `VRel.watch_of_linked`)
- [Compat](Rizzo/Equality/Compat.lean): one binary compatibility lemma
  per typing rule (`LogEqR.*`), and island introduction
  (`Rel.sig_allocO`, `World.allocO_wf`, `World.Ext.alloc`)
- [MuMachine](Rizzo/Equality/MuMachine.lean): how `smap`, the bodies of
  `fmap` and the `recur` that `fmap` runs at a μ-type (`rebStep`) evaluate
  and are typed
- [Mu](Rizzo/Equality/Mu.lean): `cons` and `recur` at every μ-type
  (`LogEqR.recur`), by the lemmas on `fmap` and `recur` (`fmap_ok`,
  `recur_ok`)
- [MuModes](Rizzo/Equality/MuModes.lean): the same lemmas for functions
  related at one index (`fmap_mode`, `recur_mode`), and `recur` with steps
  related now (`LogEqR.recur_now`)
- [MuStable](Rizzo/Equality/MuStable.lean): the same with the left ahead,
  for stable terms (`fmap_later`, `recur_later`)
- [Reflexivity](Rizzo/Equality/Reflexivity.lean): the binary
  fundamental property (`reflexivity`), an instance of `fund_of`
- [WorldSwap](Rizzo/Equality/WorldSwap.lean): `World.swap`, which reads a
  world the other way round, so that right-hand lemmas follow from
  left-hand ones
- [Symmetry](Rizzo/Equality/Symmetry.lean): the relation is symmetric
  (`VRel.symm`, `LogEq.symm`)
- [Chains](Rizzo/Equality/Chains.lean): chains pushed through term
  formers (`LogEq.Plus.map₂` for two arguments, `LogEq.Plus.lam'`,
  `LogEq.Plus.case₁`, … for one, the others fixed)
- [Join](Rizzo/Equality/Join.lean): worlds in which one machine has moved
  on alone (`World.onlyL`), and joins of results (`World.Ext.cross`,
  `World.merge`)
- [Moments](Rizzo/Equality/Moments.lean): one machine's part in a tick,
  by the moments of its signals (`Side`, `MTick.side`)
- [TickWorlds](Rizzo/Equality/TickWorlds.lean): tick worlds exist
  (`Tick.exists`), by a construction through the bases of islands

The validity of the rules, each a link or a chain of links of the
relation:

- [Laws](Rizzo/Equality/Laws.lean): computation rules, each one link
  (`pr1_beta`, `eta`, `sig_eta`, `prod_eta`, `appE_comp`, the applicative laws
  `appA_id`, `appA_comp`, `appA_interchange` by `VRel.delayA_expand`, `appA_swap`,
  `appA_const`, …), and substitutions with
  a special entry for one variable (`MidRel`); `unit_eta` is `LogEq.unit_eta` of
  [Compat](Rizzo/Equality/Compat.lean)
- [Never](Rizzo/Equality/Never.lean): the rules about `never`
  (`select_neverR`, `watch_never`, `tail_never`)
- [Watch](Rizzo/Equality/Watch.lean): `tail_self`, `watch_head` (the two
  signals as the holders of a new island, `VRel.watch_of_linked`), and `watch` twice as
  `watch` of the flattened updates (`LogEq.watch_join`), with what the
  machine does at a self-rebuilding stored tail (`Heap.BuiltBy.tick`), such as
  `mkSig`'s (`Heap.MkSigAt.tick`)
- [WatchUnit](Rizzo/Equality/WatchUnit.lean): `watch_just`, the unit of the
  `watch` rules (`watch (map just xs) = head ▹ tail xs`): the private `map` signal
  followed through the ticks by its self-rebuilding stored tail (`Rebuilds.mapTail`),
  both sides delivering the related new heads;
  and `watch_nothing`, its zero (`watch (m :: (map (λ _ . nothing) ▹ d)) = never`), by
  the same invariant: every update of that signal has head `nothing`
- [Select](Rizzo/Equality/Select.lean): `select_comm` and
  `select_diag_fst`
- [SelectAssoc](Rizzo/Equality/SelectAssoc.lean): `select_assoc`
- [BetaStable](Rizzo/Equality/BetaStable.lean): β at a stable value,
  wherever the variable is used (`LogEq.beta_stableVal`, `StableRel`)
- [Congr](Rizzo/Equality/Congr.lean): two related terms substituted for a
  variable give related terms (`LogEq.congr_inst`)
- [BetaAffine](Rizzo/Equality/BetaAffine.lean): β at an argument used at
  most once, and now (`LogEq.beta_affine`), and `LogEq.let_value`
- [BetaNow](Rizzo/Equality/BetaNow.lean): β at an argument used now, any
  number of times: repeatable (`LogEq.beta_repeatable`) or of a data
  type (`LogEq.beta_value`)
- [BetaChain](Rizzo/Equality/BetaChain.lean): β at a stable argument that
  applies functions or holds fixed points, a chain
  (`LogEq.Plus.beta_stable`)
- [Beta](Rizzo/Equality/Beta.lean): β by the usage against the duplicability, by cases
  (`LogEq.Plus.beta`)
- [Owned](Rizzo/Equality/Owned.lean): the owned relation at every closed
  type and on terms (`Own`, `TRelO`, mutually inductive), `OwnRel` at
  `Ⓔ A`, the signals a pair of values owns, a list per side (`Owned`), at
  `Sig A` an island whose heads are owned (`Own.sig`), and where it is the
  relation itself, at the `Ⓔ`-free types (`Own.eq_vrel`, `VRel.own`)
- [StoredTails](Rizzo/Equality/StoredTails.lean): the meaning of owned
  equations (`LogEqO`, `LogEqO.Plus`), whose pairs own signals, the
  validity of their rules (`LogEqO.delay`, `LogEqO.appA`, `LogEqO.cons`,
  …), `sig` at owned-equal tails (`LogEq.sig_own`), and `::` at owned
  heads (`LogEqO.sig_head`, `LogEqO.head`, `LogEqO.tail`, `LogEqO.watch`)
- [Keep](Rizzo/Equality/Keep.lean): the rule `keepS` of owned equality,
  through its body at `x :: z`, whose pair owns a signal on each side
  (`OwnRel.keepG`, `keep_handover`, `keep_fired`), then `tail_sig`; at a
  function term `f`, the rule at a variable by β at `λ a y . f a y`
  (`LogEqO.keepS_fn`)
- [Renew](Rizzo/Equality/Renew.lean): `renew_head`: the renewed signal
  holds the head of `x` after every tick (`VRel.renewHead`), since its
  stored tail rebuilds itself with that head (`Rebuilds.renew`)
- [ZipHead](Rizzo/Equality/ZipHead.lean): `zip_head`: the zipped signal
  holds the pair of the heads of `x` and `y` after every tick
  (`VRel.zipHead`); the stored tail delivers each signal updated in place
  (`Adv.zipTail_inv`) and rebuilds the pair (`Rebuilds.zip`)
- [WatchMap](Rizzo/Equality/WatchMap.lean): naturality of `watch`, as an
  owned equality under `mkSig` (`LogEqO.watch_map_mkSig`) and as an
  equation between `Ⓔ`-values at a value type (`LogEq.watch_map_value`),
  with the mapped signal as `s :: mkSig (delay (fmapHead f) ⧁ tail xs)`
- [WatchRules](Rizzo/Equality/WatchRules.lean): the three `watch` rules
  in their map forms, `watch (map (fmapMaybe f) xs)` and `watch (map joinMb
  xs)`, from those lemmas: `map h xs` is `h (head xs) :: mkSig ((λ y . h
  (head y)) ▹ tail xs)`, by induction on the relation's index
  (`LogEq.Plus.map_as_mkSig`); `fmapMaybe`, `fmap` at `α ⨁ 𝟭`, meets
  `fmapHead` by η for `𝟭` (`LogEq.unit_eta`)
- [Validity](Rizzo/Equality/Validity.lean): every derivable judgement
  holds in the chains of the relation (`EqJ.logEq`); a rule whose lemma is
  stated at variables holds at terms by β on both sides, as `EqJ.subst`
  (`Mode.LogEq.subst`, `Mode.LogEq.instantiate`)
- [Contexts](Rizzo/Equality/Contexts.lean): contexts with one hole
  (`TermCtx`), whose binders capture the plugged term's variables, and the
  theory closed under them (`EqJ.plug_ctx`)

What the theory says about programs:

- [Allocation](Rizzo/Equality/Allocation.lean): a well-typed machine
  allocates channels at closed types only (`ChanCtx.ClosedOver`)
- [Renaming](Rizzo/Equality/Renaming.lean): values up to a renaming of
  channels (`ChanRen.Renames`, `ChanRen.Covers`), and events related by
  renaming (`Chans.EventRel.of_renames`)
- [Observation](Rizzo/Equality/Observation.lean): what programs are
  compared by: the observation up to a renaming of channels (`ObsEqρ`),
  that of two runs (`ObsEqν`), and the game (`RunRel`); what a run with
  safe collections shows (`Reacts.gc_obs`, `StepsGc.sim_sym`), and the
  game in which the machines may collect (`RunRelGc`), which a program
  wins against itself (`InitStep.gc_run`)
- [Adequacy](Rizzo/Equality/Adequacy.lean): adequacy of the relation
  (`LogEq.Plus.adequacy`), by chains of machines that win the game
  (`ChainRel`), and the soundness of the theory (`EqJ.sound_ctx`, …)
- [Refutation](Rizzo/Equality/Refutation.lean): refutations (`Refuted`),
  by runs that show signals with different heads (`Refuted.of_heads`) or
  channels (`Refuted.of_shown`), and by a strategy that wins the game
  (`Refuted.of_game`, `Strategy.wins_sound`)

Calculations:

- [Calc](Rizzo/Equality/Calc.lean): the engine of calculational proofs
  (`eq_calc`, `eq_step`, `fix_unique`, `eq_atom`), in
  [Normalize](Rizzo/Equality/Calc/Normalize.lean) (the normaliser),
  [Cast](Rizzo/Equality/Calc/Cast.lean),
  [Side](Rizzo/Equality/Calc/Side.lean) (the side goals),
  [Hint](Rizzo/Equality/Calc/Hint.lean),
  [Step](Rizzo/Equality/Calc/Step.lean) (the step engine),
  [Seam](Rizzo/Equality/Calc/Seam.lean) (the seam of `fix_unique`),
  [Unfold](Rizzo/Equality/Calc/Unfold.lean) (`eq_atom`) and
  [Calculation](Rizzo/Equality/Calc/Calculation.lean) (the calculations and `fix_unique`)
- [Derived](Rizzo/Equality/Derived.lean): derived rules proved by
  calculation: the rules with `▹`, `select_never_never`, `keepSig` (`keepS` for a context's
  variables), `keepS_fn`, and `keep_cont`

### Examples: [Examples](Examples)

[Notation](Examples/Notation.lean): regression checks of the notation,
the exact terms that `[rz| …]` and `[rzv| …]` build.

[WellTyped](Examples/WellTyped.lean): the example terms of the paper,
type-checked.

- [Simple](Examples/WellTyped/Simple.lean): simple example terms
- [SignalCombinators](Examples/WellTyped/SignalCombinators.lean): the
  signal combinators, among them those of the laws
- [Programs](Examples/WellTyped/Programs.lean): the programs of the
  machine runs
- [GUI](Examples/WellTyped/GUI.lean): a small GUI program

[Machine](Examples/Machine.lean): machine runs of the example programs,
by reflection, and refutations of equations by runs: two runs of one
program with the two sides of an equation in its hole that show
different results refute the equation, by soundness.

- [Common](Examples/Machine/Common.lean),
  [Sample](Examples/Machine/Sample.lean),
  [Filter](Examples/Machine/Filter.lean),
  [Switch](Examples/Machine/Switch.lean): the runs of Appendix B
- [Widget](Examples/Machine/Widget.lean),
  [RecurFmap](Examples/Machine/RecurFmap.lean): runs of `recur` over a
  widget and over a nested data type
- [HeadRuns](Examples/Machine/HeadRuns.lean): the channels, events and
  signals of the refutations by different heads
- [TailSig](Examples/Machine/TailSig.lean): `tail (s :: t) = t`, and
  `(tail (s :: t)) :: u = t :: u`
- [MkSigOwned](Examples/Machine/MkSigOwned.lean): `mkSig` does not preserve
  owned equality
- [OwnedCongr](Examples/Machine/OwnedCongr.lean): no owned congruence at
  the argument of `⊛`, the function of `⧁`, the body of `fix`, the step and
  the argument of `recur`, the right-hand side of `let` and the scrutinee
  of `case`
- [InterleaveTail](Examples/Machine/InterleaveTail.lean): `interleave`
  of `tail (s :: t)` and of `t`
- [EtaHead](Examples/Machine/EtaHead.lean): η for a non-value, and so
  function extensionality
- [LaterComp](Examples/Machine/LaterComp.lean): Later-Comp with `▹`
  taken literally, at a function that is not stable, which is why the rule is
  stated with `delay f ⧁`
- [Naturality](Examples/Machine/Naturality.lean): naturality of `zip`,
  `sample` and `switchAt` for a function that reads a signal
- [FmapAtOp](Examples/Machine/FmapAtOp.lean): `f ▹ (v @ d) = (f v) @ d`
- [SampleAssoc](Examples/Machine/SampleAssoc.lean): associativity of
  `sample`, with a `sample` or a `zip` inside
- [Clocks](Examples/Machine/Clocks.lean): four laws whose sides hold the
  same values but are updated at different times
- [ScanSwitch](Examples/Machine/ScanSwitch.lean): `scan` across a
  `switch` that starts the accumulation again
- [FilterInterleave](Examples/Machine/FilterInterleave.lean): `filter`
  distributed over `interleave`
- [Keep](Examples/Machine/Keep.lean): the variants of `keep` and `keepS`
  that are not sound
- [VariableRules](Examples/Machine/VariableRules.lean): rules stated at
  variables, at terms that `EqJ.subst` does not admit for them: one that
  allocates for a variable used twice, `head` of a signal that changes for
  one used at a later step
- [Newchan/ChanRuns](Examples/Machine/Newchan/ChanRuns.lean): the
  programs of the refutations for programs that allocate
- [Newchan/Allocation](Examples/Machine/Newchan/Allocation.lean):
  duplicating an allocation, and `wait newchan = never`
- [Newchan/Rules](Examples/Machine/Newchan/Rules.lean): the rules of the
  theory without their side conditions (`watch_map_mkSig` as an equation)
- [Newchan/Filter](Examples/Machine/Newchan/Filter.lean): naturality of
  `watch`, and `filter` with `map`, for an `f` that allocates; the unit law
  `filter (λ _ . true) d = d` as an equation, for a `d` that allocates
- [Newchan/Interleave](Examples/Machine/Newchan/Interleave.lean):
  `interleave` of an `Ⓔ`-value with itself
- [Newchan/SentBack](Examples/Machine/Newchan/SentBack.lean): two
  programs that only an event on an allocated channel tells apart
- [GarbageCollection](Examples/Machine/GarbageCollection.lean): a run
  that a collection between signal updates changes: the plain run
  allocates a channel that the collected run does not (Sect. F.3)

[Equations](Examples/Equations.lean): laws derived in the equational
theory, as calculations.

- [Atoms](Examples/Equations/Atoms.lean): the combinators registered for
  the calculations
- [Map](Examples/Equations/Map.lean): `map` and `const`
- [Definitions](Examples/Equations/Definitions.lean): the defining equations of
  the combinators at a `::` (`renew` at a signal variable), and the tail of `map`
- [Switch](Examples/Equations/Switch.lean): `switch`, `switchS`,
  `switchR`, `switchAt` and `@`
- [Join](Examples/Equations/Join.lean): `joinS`, the switching join
- [Scan](Examples/Equations/Scan.lean): `scan`, `scanMap` and
  `scanAwait`
- [Zip](Examples/Equations/Zip.lean): `zip` and `zipWith`
- [Sample](Examples/Equations/Sample.lean): `sample`, `sampleWith` and `renew`
- [Filter](Examples/Equations/Filter.lean): `filter`, `filterMap`,
  `filterSig` and `mkSig`
- [Interleave](Examples/Equations/Interleave.lean): `interleave`
- [Alternate](Examples/Equations/Alternate.lean): `mapAlt`, `mapAlt2` and
  `mapAlt3`, the map that alternates two functions, defined by swapping
  them at each step, by two steps at once, or by three steps and a swap,
  equal by uniqueness of fixed points; `map f = mapAlt2 f f`
- [Newchan](Examples/Equations/Newchan.lean): the allocation of channels
- [Applicative](Examples/Equations/Applicative.lean): the applicative laws of `Ⓐ`,
  its commutativity, and discarding
- [CalcTests](Examples/Equations/CalcTests.lean): tests of the engine of
  calculations

### Embedding of Async RaTT into Rizzo: [AsyncRaTT](AsyncRaTT)

The syntax, type system and operational semantics of Async RaTT (Bahr &
Møgelberg, *Asynchronous modal FRP: Ticking all the boxes*, JFP 2026),
for the fragment without pull channels and with signals as the only
guarded recursive type, and a translation into Rizzo that preserves
types and, by a logical relation between the two machines, the
operational semantics. [AsyncRaTT.lean](AsyncRaTT.lean) lists the
design decisions and the deviations from the paper. A formalisation of
(Full) Async RaTT including the transformation from Full Async RaTT to
Async RaTT (Theorem 6.1 of that paper) is a separate Lean development,
kept outside this repository.

- [Types](AsyncRaTT/Types.lean): types and stable types
- [Terms](AsyncRaTT/Terms.lean): terms, values and renaming
- [Context](AsyncRaTT/Context.lean): input channel contexts and typing
  contexts with ticks and locks
- [Typing](AsyncRaTT/Typing.lean): the typing relation
- [Substitution](AsyncRaTT/Substitution.lean): scoping and substitution
  of closed terms
- [Semantics](AsyncRaTT/Semantics.lean): stores, the evaluation
  semantics and the reactive semantics
- [Deterministic](AsyncRaTT/Deterministic.lean): determinism of the
  semantics
- [ToRizzo](AsyncRaTT/ToRizzo.lean): the translation and its type
  preservation (`ToRizzo.tr_typing`, `ToRizzo.translate_typing`)
- [Embedding/AuxTerms](AsyncRaTT/Embedding/AuxTerms.lean): the
  evaluation of the auxiliary Rizzo terms of the translation
- [Embedding/Worlds](AsyncRaTT/Embedding/Worlds.lean): worlds and ticks
- [Embedding/LogicalRelation](AsyncRaTT/Embedding/LogicalRelation.lean):
  the logical relation between the two machines
- [Embedding/Properties](AsyncRaTT/Embedding/Properties.lean): its basic
  properties
- [Embedding/Tail](AsyncRaTT/Embedding/Tail.lean): the tail of a signal
  (`VRel.tail_reach`)
- [Embedding/Compat](AsyncRaTT/Embedding/Compat.lean) and
  [Embedding/Delay](AsyncRaTT/Embedding/Delay.lean): one compatibility
  lemma per typing rule
- [Embedding/Fundamental](AsyncRaTT/Embedding/Fundamental.lean): the
  fundamental property (`ToRizzo.fundamental`)
- [Embedding/Adequacy](AsyncRaTT/Embedding/Adequacy.lean): adequacy
  (`ToRizzo.translate_adequate`, and for runs `ToRizzo.translate_run`)
- [Embedding/Trace](AsyncRaTT/Embedding/Trace.lean): equality of the
  output traces (`ToRizzo.translate_trace_eq`)
- [Embedding/Bisimulation](AsyncRaTT/Embedding/Bisimulation.lean):
  bisimilarity of the two machines (`ToRizzo.translate_bisimilar`)
- [Examples](AsyncRaTT/Examples.lean): example terms, their typing and
  translation, runs, and instances of the main theorems
