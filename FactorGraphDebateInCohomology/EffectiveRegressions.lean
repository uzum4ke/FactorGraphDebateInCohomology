module

public import FactorGraphDebateInCohomology.FiniteRankAlgorithms
public import FactorGraphDebateInCohomology.PolynomialMovesLower

/-! # Exact finite regressions for ties, nested min/max, and the empty batch -/

@[expose] public section

namespace FactorGraphDebate.Effective

example : completeMoveList (fun i j => decide (i ≤ j)) false
    [[(0, 0)], [(0, 1)], [(0, 0)]] = [0, 2] := by decide

example : completeMoveList (fun i j => decide (i ≤ j)) true
    [[(0, 0), (0, 2), (1, 0)], [(0, 2)], [(0, 3), (0, 1), (2, 0)]] = [0, 1] := by decide

example : completeMoveList (fun i j => decide (i ≤ j)) false [[(0, 0)]] = [0] := by decide

example : lowerGame 0 = ([defaultPayoff], false, [[(0, 0)]]) := by decide

example : (Encodable.decode (α := List Bool)
    (lowerPost (fun _ => 0) (Encodable.encode [0]))).getD [] = [] := by simp [lowerPost]

end FactorGraphDebate.Effective
