# Heckett's Factor-Graph Debate in Relative Cohomology

A Lean 4 formalization of binary factor-graph debate, its relative-cohomology
description, monotone revelation, and optimal play.

The [manuscript](paper/manuscript.tex) contains the mathematical exposition.
The [statement index](paper/statements.json) maps its definitions and results
to Lean declarations, records the source fingerprint and locations, and
describes the scope of the formalization.

## Building and checking

The Lean toolchain and mathlib dependency are pinned in
[`lean-toolchain`](lean-toolchain), [`lakefile.toml`](lakefile.toml), and
[`lake-manifest.json`](lake-manifest.json). With Lean's `elan` toolchain
manager installed, run from the repository root:

```sh
lake build
lake env lean FactorGraphDebateInCohomology/Audit.lean
```

The first command checks the library, including its exact numerical examples.
The second prints the foundational axioms used by 115 selected results. The
audit reports only `propext`, `Classical.choice`, and `Quot.sound`.

To use the complete library:

```lean
import FactorGraphDebateInCohomology
```

Declarations are in the `FactorGraphDebate` namespace; the effective-game
development uses `FactorGraphDebate.Effective`.

## Mathematical organization

Module paths below are relative to
[`FactorGraphDebateInCohomology/`](FactorGraphDebateInCohomology/).

| Topic | Entry points |
| --- | --- |
| Positive factor models and tagged comparisons | [FactorModel.lean](FactorGraphDebateInCohomology/FactorModel.lean), [PairCoordinates.lean](FactorGraphDebateInCohomology/PairCoordinates.lean), [Comparison.lean](FactorGraphDebateInCohomology/Comparison.lean) |
| Relative cohomology and the judge (Theorem A) | [RelativeCohomology.lean](FactorGraphDebateInCohomology/RelativeCohomology.lean), [Judge.lean](FactorGraphDebateInCohomology/Judge.lean), [TheoremA.lean](FactorGraphDebateInCohomology/TheoremA.lean) |
| Restriction and the revelation law | [TranscriptRestriction.lean](FactorGraphDebateInCohomology/TranscriptRestriction.lean), [Revelation.lean](FactorGraphDebateInCohomology/Revelation.lean) |
| Path support and universal sufficiency | [ModelPathSupport.lean](FactorGraphDebateInCohomology/ModelPathSupport.lean), [UniversalSufficiency.lean](FactorGraphDebateInCohomology/UniversalSufficiency.lean) |
| Balance and monotone revelation (Theorem B) | [TheoremB.lean](FactorGraphDebateInCohomology/TheoremB.lean), [ModelBalance.lean](FactorGraphDebateInCohomology/ModelBalance.lean), [FerromagneticGKS.lean](FactorGraphDebateInCohomology/FerromagneticGKS.lean) |
| Rational realization on unbalanced strata | [RationalOddsSection.lean](FactorGraphDebateInCohomology/RationalOddsSection.lean), [RationalModelSection.lean](FactorGraphDebateInCohomology/RationalModelSection.lean) |
| Revelation games and sharp budget error (Theorem C) | [Game.lean](FactorGraphDebateInCohomology/Game.lean), [ComponentCoverage.lean](FactorGraphDebateInCohomology/ComponentCoverage.lean), [TheoremC.lean](FactorGraphDebateInCohomology/TheoremC.lean) |
| Fourier reversal, unit-edge deletion, and binary attenuation | [FourierReversal.lean](FactorGraphDebateInCohomology/FourierReversal.lean), [DeletionKernel.lean](FactorGraphDebateInCohomology/DeletionKernel.lean), [BinaryMessage.lean](FactorGraphDebateInCohomology/BinaryMessage.lean) |
| Original-table path tests and semialgebraic chambers | [OriginalPathTests.lean](FactorGraphDebateInCohomology/OriginalPathTests.lean), [ProjectiveChambers.lean](FactorGraphDebateInCohomology/ProjectiveChambers.lean) |
| Effective values, approximate play, and exact move lists | [EffectiveGame.lean](FactorGraphDebateInCohomology/EffectiveGame.lean) |

Claim graphs are finite, simple, and undirected, with one chosen orientation
fixing the argument order of each pair table. Comparison graphs are
edge-indexed multigraphs: parallel comparisons retain their identities and
their original visibility tags. Bits are `ZMod 2`. Relative cohomology is the
explicit quotient of edge cochains by coboundaries of vertex cochains
vanishing on the boundary. The prescribed-boundary lemma is proved for
arbitrary abelian coefficient groups.

The Ising correlation estimates use a finite random-cluster representation,
Holley comparison, and pivotal path witnesses. They prove the manuscript's
derivative bound by a different route from its random-current argument.
Unbounded budget error is expressed by a homogeneous witness exceeding each
positive real threshold on the same graph.

Exact examples cover the opening one-edge reversal, its hidden-field
threshold, balanced boundary classes, finite chains, and the four-cycle
whose verdict reverses only when the cycle closes.

## Computational scope

`Effective.original_move_lists_weihrauch_LPOStar` proves both uniform
reductions for complete optimal-move lists. Finite inputs use positive
partition-polynomial codes and min/max programs, whose semantics are checked
against original-table games. The lower reduction realizes arbitrarily many
independent ties in one legal last-move star game. It uses `1 + x_j` as its
positive row parameter, preserving the zero tests encoded by the manuscript's
`exp(x_j)` parameter.

`finite_game_value_realizer` and `uniform_approximate_move_realizer` give
uniform oracle programs with termination and error bounds for positive
Cauchy-named inputs. `original_game_approximate_policies` bounds the loss over
the full horizon. These approximation results use **odds payoffs**.
`FactorModel.optimalMoves_odds_eq_log` proves equality of the exact optimal-move
sets for odds and log odds. Certified logarithm and square-root algorithms,
including additive log-odds approximation guarantees, are outside this
effective fragment.

The LPO, WLPO, and LLPO equivalences are translations between supplied-oracle
interfaces in classical Lean. They do not establish an intuitionistic
metatheory or independence results. Weihrauch reductions use an explicit
oracle-recursion calculus and discrete problems on Baire names.

The concrete identities behind the manuscript's torsor and algebraic-torus
remarks are formalized. General sheaf classification, algebraic-group isogeny
theory, and multistate Hilbert-metric contraction are outside the library.
Individual coverage notes appear in the statement index.

## Compiling the manuscript

The LaTeX source includes its figures and bibliography. With a TeX
distribution providing pdfLaTeX, run:

```sh
cd paper
pdflatex manuscript.tex
pdflatex manuscript.tex
```
