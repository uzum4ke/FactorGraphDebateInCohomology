module

public import FactorGraphDebateInCohomology.OriginalMoveProblem
public import FactorGraphDebateInCohomology.OriginalMoveSemantics
public import FactorGraphDebateInCohomology.OriginalGameValues
public import FactorGraphDebateInCohomology.UniformApproximateMoves
public import FactorGraphDebateInCohomology.AttainmentOracles
public import FactorGraphDebateInCohomology.LogOptimalMoves
public import FactorGraphDebateInCohomology.EffectiveRegressions

/-! # Effective finite revelation games

The main results are `original_move_lists_weihrauch_LPOStar`,
`finite_game_value_realizer`, `uniform_approximate_move_realizer`,
`original_game_approximate_policies`,
`sign_oracle_iff_LPO`, `attaining_list_oracle_iff_WLPO`, and
`attaining_move_oracle_iff_LLPO`, in `FactorGraphDebate.Effective`.

The computability judgment is a uniform relative partial-recursion calculus
on primitively encoded finite data. It does not assert a different program
for each oracle. Finite graph data use a verified expansion into partition
polynomials and min/max instructions. The logical oracle interfaces are
separate from the single-call Weihrauch reduction.
-/
