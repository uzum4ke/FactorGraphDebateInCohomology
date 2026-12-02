# FactorGraphDebateInCohomology

A Lean 4 formalization of *Heckett's Factor-Graph Debate in Relative Cohomology*.
The supplied manuscript is preserved in [`paper/manuscript.tex`](paper/manuscript.tex).
[`paper/statements.json`](paper/statements.json) records the manuscript fingerprint,
named statements, Lean counterparts, dependencies, and remaining milestones.

The toolchain and mathlib version are pinned by `lean-toolchain`, `lakefile.toml`,
and `lake-manifest.json`.

## Formalization progress

Milestones 1–17 are implemented. The library includes the relative balance
theory, finite GKS estimate, exact balanced oscillation, Fourier and unit-edge
laws, numerical regressions, and semialgebraic game chambers. The original
factor-table API now has the weak and strict path tests. Unbalanced strata
have a global rational odds section, including positive rational normalized
table realization for every positive rational target odds.
[`paper/implementation_checkpoint.json`](paper/implementation_checkpoint.json)
records the verification results for milestones 1–16.
[`paper/milestone17_checkpoint.json`](paper/milestone17_checkpoint.json) records
the effective-game development and its final verification.

| Milestone | Manuscript statements | Lean module |
| --- | --- | --- |
| 1. Source and dependencies | Manuscript and theorem checklist | `paper/manuscript.tex`, `README.md` |
| 2. Original judge | Factor model, transcripts, positive pinned sums, odds, table rescaling, detached components | `FactorModel.lean`, `Components.lean` |
| 3. Comparison presentation | Pair coordinates; tagged graph; assignment weights; transcript inclusions | `PairCoordinates.lean`, `Comparison.lean` |
| 4. Relative cohomology | Prescribed boundary; torsor of primitives; component counting | `RelativeCohomology.lean` |
| 5. Theorem A | Enumerator; class law; coefficient and odds formulas on every transcript | `Judge.lean`, `TheoremA.lean` |
| 6. Restriction and revelation | Contravariant restriction; compatible probability laws; conditional events; chain rule and odds multiplier | `Restriction.lean`, `ClassLaw.lean`, `TranscriptRestriction.lean`, `Revelation.lean` |
| 7. Optimal revelation games | Alternating backward induction; attained values; logarithmic payoff; multiplicative discrepancy | `Game.lean`, `Discrepancy.lean` |
| 8. Coverage and avoidance | Target-component cancellation; coverage guarantees; Min's outside-first bound | `Coverage.lean`, `GameBudget.lean`, `ComponentCoverage.lean` |
| 9. Theorem C | Uniform homogeneous estimate; zero error; unbounded homogeneous error; simultaneous separation and opposite verdicts | `HomogeneousEstimate.lean`, `HomogeneousBudget.lean`, `TheoremC.lean`, `Separation.lean` |
| 10. Path support and sufficiency | Boundary gluing; path cancellation; exact edge dependence; chain bias product; least tagged transcript | `PinnedGluing.lean`, `PathCancellation.lean`, `EdgeDependence.lean`, `FiniteChainBias.lean`, `TaggedSufficiency.lean`, `ModelPathSupport.lean` |
| 11. Relative preference | Preferred signs and strengths; switching; cycle balance; path parity and relative lifts | `PreferredSigning.lean`, `SignStrata.lean`, `PreferenceClass.lean`, `PathCycleBalance.lean` |
| 12. Finite GKS | Nonnegative and monotone correlation; explicit path derivative bound | `FerromagneticGKS.lean`, `StrictRevealMargin.lean` |
| 13. Balanced oscillation | Exact oscillation; least zero-oscillation transcript; monotone budget error | `BalancedOscillation.lean`, `ModelBalance.lean`, `BalancedExamples.lean` |
| 14. Theorem B | Four-way equivalence; strict revelation and margin; global rational right inverse and table realization | `TheoremB.lean`, `RationalOddsSection.lean`, `RationalModelSection.lean` |
| 15. Structural laws and examples | Fourier reversal; unit-edge deletion; triangle and torus descent; attenuation; hidden-field and four-cycle regressions | `FourierReversal.lean`, `DeletionKernel.lean`, `TriangleDescent.lean`, `BinaryMessage.lean`, `HiddenField.lean`, `FourCycle.lean` |
| 16. Arbitrary tables and chambers | Sign-certified path sums; weak and strict path tests; semialgebraic game cells and rational values | `CertifiedShrinkage.lean`, `OriginalPathTests.lean`, `ProjectiveChambers.lean` |
| 17. Effective games and exact decisions | Uniform Cauchy-name value algorithms; rational approximate policies; LPO/WLPO/LLPO oracle translations; complete move lists of degree LPO-star | `EffectiveGame.lean`, `OriginalMoveProblem.lean`, `OriginalGameValues.lean`, `AttainmentOracles.lean` |

The infinite-error case is formalized constructively: for every positive real
threshold there is a homogeneous model on the same graph whose error exceeds
it. `HomogeneousFamily.lean` checks the strict parameter inequalities and
agreement preference. The target-field shift is proved on every transcript
and commutes with backward induction.

The path-support theorem retains parallel edge identities and allows loops.
Its converse uses disjoint outer links, a zero-agreement limit, and continuity
to produce strictly positive comparison weights. `FiniteChainBias.lean` proves
the bias product from the actual finite-chain pinned sums. `ModelPathSupport.lean`
connects the general weighted-multigraph result to the original factor judge.
For tagged skeletons, the least sufficient transcript is exactly the target
plus the union of tags on pin-path edges. For variable original tables it is
the target claim component (`UniversalSufficiency.lean`).

`Graph.lean` supplies edge-indexed multigraphs and connected components. Bits
are `ZMod 2`. Parallel edges retain separate identities. Relative cohomology
is the explicit quotient by coboundaries of cochains vanishing on the boundary.
The boundary lemma uses arbitrary abelian coefficients; the judge specializes
it to binary coefficients.

The dependency order is `Graph` → `FactorModel` → `PairCoordinates` →
`Comparison`, with `RelativeCohomology` and `Judge` supplying the class-counting
branch. `TheoremA` connects both branches.

The advanced proofs are exported by `TheoremB.lean`, `BalancedOscillation.lean`,
`FerromagneticGKS.lean`, `FourierReversal.lean`, `DeletionKernel.lean`,
`BinaryMessage.lean`, `FourCycle.lean`, and `ProjectiveChambers.lean`.
`RationalOddsSection.lean` constructs the explicit affine root after a rational
interior perturbation. `RationalModelSection.lean` restores all active edges,
retains the original unit comparisons and preferred signs, and recovers the
normalized tables. Every coordinate is a ratio of polynomials over the
rationals with no pole on the positive target axis. `OriginalPathTests.lean`
states the path-test consequences for the original factor-table judge.

The effective-game entry point is `EffectiveGame.lean`. Its main theorem,
`Effective.original_move_lists_weihrauch_LPOStar`, gives both uniform
reductions for the original-table game encoding. The finite input contains
positive partition-polynomial codes and min/max programs; the expansion and
its complete move-list semantics are checked against arbitrary original
factor models. The upper reduction submits one finite parallel batch of
strict-comparison streams. The lower reduction realizes every finite batch
in one legal last-move star game, including the empty batch. It uses the
positive row parameter `1 + x_j`, which has the same zero encoding as the
manuscript's exponential parameter.

`OraclePartrec` is a uniform relative partial-recursion calculus on primitive
finite encodings. `finite_game_value_realizer` supplies one program for all
finite codes and requested precisions. The program searches rational
partition enclosures until positive denominators and sufficient accuracy are
certified; its termination and error bound hold for every valid positive
Cauchy-named input. `original_game_value_names` connects it to backward
induction. `uniform_approximate_move_realizer` composes value enclosures and
rational choice into one program, with termination and a certified local
loss bound at every requested dyadic precision.
`original_game_approximate_policies` constructs legal rational
policies and bounds loss against an optimizing opponent over the full
horizon. These effective value and approximate-play results use odds payoffs;
`FactorModel.optimalMoves_odds_eq_log` transfers the exact move sets to the
paper's log-odds payoff.

`sign_oracle_iff_LPO`, `attaining_list_oracle_iff_WLPO`, and
`attaining_move_oracle_iff_LLPO` use explicit supplied-oracle interfaces and
translations inside Lean's classical ambient logic. Intuitionistic
independence, a general represented-space library, and a full Weihrauch-degree
lattice are outside this focused development. General logarithm and square-root
Cauchy-name algorithms are also outside the odds-based value fragment.

The central declarations to review are:

- `FactorModel.pair_eq_comparisons` and `pairCoordinates_unique`;
- `FactorModel.mem_range_comparisonEdgeInclusion` and
  `assignmentWeight_eq_comparison`;
- `Graph.nonempty_primitive_iff`, `primitiveEquivH0`, and `card_h0`;
- `Graph.enumerator_eq_product` and `pinnedSum_eq_classMass`;
- `FactorModel.transcript_partition_eq_coefficient` and
  `transcript_odds_eq_classProbability_ratio`.

## Verification

```sh
lake build
lake env lean FactorGraphDebateInCohomology/Audit.lean
```

Proofs must compile without `sorry` or additional mathematical axioms.
Definitions and theorem statements alone do not count as completed proofs.
`Examples.lean` checks the opening model using exact arithmetic. `Audit.lean`
prints the foundational axioms used by the main results. `Regressions.lean`
also checks zero-turn play, the opening reveal multiplier, and two-edge path odds
and bias with exact arithmetic.
The audit reports only `propext`, `Classical.choice`, and `Quot.sound`.
