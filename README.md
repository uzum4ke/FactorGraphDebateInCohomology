# Heckett's Factor-Graph Debate in Relative Cohomology

Conor Sheridan

[Read the paper (PDF)](paper/manuscript.pdf) · [LaTeX source](paper/manuscript.tex)

In Alexander Heckett's factor-graph debate, two players take turns adding
claims to a transcript that begins with a single target $t$. The claims form
a finite, simple, undirected graph with positive unary and pair factors.
Revealing a claim activates its unary factor and its pair factors with visible
neighbours. Its truth value remains unknown. The judge sums the weights of
assignments to the visible claims separately for $t=0$ and $t=1$. Dividing
the first sum by the second gives the odds for zero. [Heckett's *Local Factor Graph Debate*](https://www.lesswrong.com/posts/GwhDhEgEc8YjDK4jd/local-factor-graph-debate)

For example, take a target with weights $(3,4)$ for bits zero and one, a
neighbour with weights $(3,1)$, and a pair factor with weight $3$ for
agreement and $1$ for disagreement. With the target alone, the odds for zero
are $3/4$. Once the neighbour appears, the two sums become
$3(3\cdot3+1\cdot1)=30$ and $4(3\cdot1+1\cdot3)=24$. The odds rise to
$5/4$, reversing the verdict. What controls the direction of a reveal, and
how many turns guarantee the odds the judge would give at full disclosure?

## Main results

### The judge and the revelation law

The paper replaces the positive unary and pair tables by weighted comparisons
of bits. Each comparison keeps a tag recording which claims must be visible
for its source factor to contribute. On a transcript $S$, the resulting
multigraph $K_S$ has two distinguished vertices, a reference $g$ fixed at zero
and the target $t$. Changing labels away from these pins changes the edge
differences by a relative coboundary. The two target values select classes
$0$ and $\lambda_S$ in $H^1(K_S,\{g,t\};\mathbb{F}_2)$. Independently
sampling the edge differences with their comparison weights induces a
probability law $\mu_S$ on this group.

For $S\subseteq T$, let $q_i(S,T)$ be the conditional probability that edge
differences compatible with target bit $i$ on $S$ remain compatible with it
on $T$. **Theorem A** and the revelation law give the odds for zero and the
multiplier for a reveal, respectively,

$$
O(S)=\frac{\mu_S(0)}{\mu_S(\lambda_S)}, \qquad
\frac{O(T)}{O(S)}=\frac{q_0(S,T)}{q_1(S,T)}.
$$

### When revelation is monotone

An active comparison gives different weights to agreement and disagreement.
Along a path, add the preferred differences modulo two to obtain its preferred
parity. **Theorem B** applies when active comparisons join $g$ to $t$. All
simple active paths between them have the same preferred parity $i$ exactly
when, for every choice of strengths with those signs and support, every
transcript weakly favours $i$ and its odds never decrease under a reveal.

On this balanced support, a reveal strictly increases the odds of $i$ if and
only if a newly visible edge lies on a simple active path between the pins
in the enlarged transcript. The current and full log odds attain the two
extremes over all completions.
If two paths have opposite parities, varying the strengths on the same signed
support realises any prescribed full odds $R>0$, with rational normalised
tables whenever $R$ is rational. If no active path joins the pins, every
transcript gives a tie.

### What a move budget guarantees

Let $n$ be the number of claims and $c$ the size of the target's connected
component in the original claim graph. Starting with the target alone, the
players alternate for $h$ turns each, with $2h\le n-1$. The first player
maximises the odds for zero and the second minimises them. **Theorem C** shows
that optimal play recovers the full odds for every choice of positive tables
exactly when

$$
2h=n-1 \qquad\text{or}\qquad h\ge c-1.
$$

The first condition exhausts the graph. Under the second, either player can
cover the target component using their own turns. At every other legal budget,
the worst-case absolute log-odds error on that fixed graph is unbounded, even
when all vertices share one unary table and all edges share one
agreement-favouring pair table.

### Computing values and choosing moves

From Cauchy names for the positive table entries, one can compute the minimax
value to arbitrary precision and find an $\varepsilon$-optimal move for any
$\varepsilon>0$. Across finite games of arbitrary size, computing the
**complete list of optimal moves** at a nonterminal history has Weihrauch
degree $\mathrm{LPO}^{*}$. This is the degree of deciding, in one finite batch,
which binary sequences are identically zero. The lower bound already occurs
on the last move of a game with a star of pair factors. A leaf ties the
baseline move exactly when its corresponding sequence vanishes identically.

<details>
<summary>Compile the manuscript</summary>

The LaTeX source includes the figures and bibliography. With pdfLaTeX
installed, run these commands from the repository root.

```sh
cd paper
pdflatex manuscript.tex
pdflatex manuscript.tex
```

</details>

## Lean 4 formalisation

The companion library formalises the main theorems and checks exact examples,
including the one-edge reversal above, its hidden-field threshold, finite
chains, both balanced boundary classes, and a four-cycle whose verdict reverses
only when the cycle closes. The [statement index](paper/statements.json) maps
manuscript statements to Lean declarations and records the scope of each result.

### Build and use the library

With Lean's `elan` toolchain manager installed, run these commands from the
repository root. The project pins Lean and mathlib in
[lean-toolchain](lean-toolchain), [lakefile.toml](lakefile.toml), and
[lake-manifest.json](lake-manifest.json).

```sh
lake build
lake env lean FactorGraphDebateInCohomology/Audit.lean
```

The audit prints the foundational axioms used by 115 selected declarations.
Its recorded output lists `propext`, `Classical.choice`, and `Quot.sound`.

To import the library, use

```lean
import FactorGraphDebateInCohomology
```

The main namespace is `FactorGraphDebate`. The effective-game results are in
`FactorGraphDebate.Effective`.

<details>
<summary>Lean modules by topic</summary>

| Topic | Entry points |
| --- | --- |
| Positive factor models and tagged comparisons | [FactorModel.lean](FactorGraphDebateInCohomology/FactorModel.lean), [PairCoordinates.lean](FactorGraphDebateInCohomology/PairCoordinates.lean), [Comparison.lean](FactorGraphDebateInCohomology/Comparison.lean) |
| Relative cohomology and the judge (Theorem A) | [RelativeCohomology.lean](FactorGraphDebateInCohomology/RelativeCohomology.lean), [Judge.lean](FactorGraphDebateInCohomology/Judge.lean), [TheoremA.lean](FactorGraphDebateInCohomology/TheoremA.lean) |
| Restriction and the revelation law | [TranscriptRestriction.lean](FactorGraphDebateInCohomology/TranscriptRestriction.lean), [Revelation.lean](FactorGraphDebateInCohomology/Revelation.lean) |
| Path support and universal sufficiency | [ModelPathSupport.lean](FactorGraphDebateInCohomology/ModelPathSupport.lean), [UniversalSufficiency.lean](FactorGraphDebateInCohomology/UniversalSufficiency.lean) |
| Balance and monotone revelation (Theorem B) | [TheoremB.lean](FactorGraphDebateInCohomology/TheoremB.lean), [ModelBalance.lean](FactorGraphDebateInCohomology/ModelBalance.lean), [FerromagneticGKS.lean](FactorGraphDebateInCohomology/FerromagneticGKS.lean) |
| Rational realisation on unbalanced strata | [RationalOddsSection.lean](FactorGraphDebateInCohomology/RationalOddsSection.lean), [RationalModelSection.lean](FactorGraphDebateInCohomology/RationalModelSection.lean) |
| Revelation games and budget error (Theorem C) | [Game.lean](FactorGraphDebateInCohomology/Game.lean), [ComponentCoverage.lean](FactorGraphDebateInCohomology/ComponentCoverage.lean), [TheoremC.lean](FactorGraphDebateInCohomology/TheoremC.lean) |
| Fourier reversal, unit-edge deletion, and binary attenuation | [FourierReversal.lean](FactorGraphDebateInCohomology/FourierReversal.lean), [DeletionKernel.lean](FactorGraphDebateInCohomology/DeletionKernel.lean), [BinaryMessage.lean](FactorGraphDebateInCohomology/BinaryMessage.lean) |
| Original-table path tests and semialgebraic chambers | [OriginalPathTests.lean](FactorGraphDebateInCohomology/OriginalPathTests.lean), [ProjectiveChambers.lean](FactorGraphDebateInCohomology/ProjectiveChambers.lean) |
| Effective values, approximate play, and exact move lists | [EffectiveGame.lean](FactorGraphDebateInCohomology/EffectiveGame.lean) |

</details>

### Proofs and computational scope

The library uses `ZMod 2` for bits. An orientation fixes the argument order of
each pair table, and parallel comparisons retain their individual visibility
tags. Relative cohomology is the quotient of edge cochains by coboundaries of
vertex cochains vanishing on the boundary. The prescribed-boundary lemma
holds for any abelian coefficient group.
The paper derives the ferromagnetic correlation estimate using random
currents. The Lean proof obtains the same derivative bound from the finite
random-cluster model, Holley comparison, and pivotal paths. In the unbounded
case of Theorem C, each positive error threshold has a homogeneous witness
on the given graph.

The programs `finite_game_value_realizer` and `uniform_approximate_move_realizer`
give termination and error bounds for **odds payoffs**.
`original_game_approximate_policies` bounds the loss over the full game.
The paper also uses logarithms for log odds and positive square roots for
comparison coordinates. `FactorModel.optimalMoves_odds_eq_log` proves that
odds and log odds have the same exact optimal moves.

`Effective.original_move_lists_weihrauch_LPOStar` proves both uniform
reductions for complete move lists using an oracle-recursion calculus on Baire
names. The proof checks partition polynomials and min/max programs against the
original-table games. Its lower reduction uses the positive row parameter
$1+x_j$, which encodes the same ties as the paper's $\exp(x_j)$. The
equivalences involving LPO, WLPO, and LLPO compare supplied oracles within
classical Lean.

For the geometric interpretations, the formal results include the torsor
identities, the determinant and kernel formulas for the torus map, and the
sharp contraction bound for binary log messages. The statement index gives
the coverage of the algebraic-group and multistate remarks.
