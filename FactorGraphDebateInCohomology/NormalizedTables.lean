module

public import FactorGraphDebateInCohomology.ModelPathSupport
public import FactorGraphDebateInCohomology.RationalOnPositive

/-! # Recovering positive normalized factor tables from comparison weights -/

@[expose] public section

namespace FactorGraphDebate.FactorModel

variable {V E : Type*} (M : FactorModel V E)

noncomputable def fromComparisonWeights (w : ComparisonEdge V E → ℝ)
    (hw : ∀ e, 0 < w e) : FactorModel V E where
  graph := M.graph
  target := M.target
  unary v i := bitWeight (w (.unary v)) i
  pair e i j := bitWeight (w (.leftField e)) i * bitWeight (w (.rightField e)) j *
    bitWeight (w (.interaction e)) (j - i)
  unary_pos v i := bitWeight_pos (hw _) i
  pair_pos e i j := mul_pos (mul_pos (bitWeight_pos (hw _) i) (bitWeight_pos (hw _) j))
    (bitWeight_pos (hw _) (j - i))

theorem fromComparisonWeights_normalized (w : ComparisonEdge V E → ℝ)
    (hw : ∀ e, 0 < w e) :
    (∀ v, (M.fromComparisonWeights w hw).unary v 0 = 1) ∧
      (∀ e, (M.fromComparisonWeights w hw).pair e 0 0 = 1) := by
  simp [fromComparisonWeights]

theorem fromComparisonWeights_coordinates (w : ComparisonEdge V E → ℝ)
    (hw : ∀ e, 0 < w e) (e : ComparisonEdge V E) :
    (M.fromComparisonWeights w hw).comparisonWeight e = w e := by
  have hc (f : E) : (M.fromComparisonWeights w hw).pairCoordinates f =
      (⟨w (.leftField f), w (.rightField f), w (.interaction f), hw _, hw _, hw _⟩ :
        PairCoordinates) := by
    apply pairCoordinates_unique
    intro i j
    simp only [fromComparisonWeights, bitWeight_zero, sub_self, one_mul, mul_one,
      PairCoordinates.table]
  cases e with
  | unary v => simp [comparisonWeight, fromComparisonWeights]
  | leftField e => exact congrArg PairCoordinates.a (hc e)
  | rightField e => exact congrArg PairCoordinates.b (hc e)
  | interaction e => exact congrArg PairCoordinates.c (hc e)

variable [Fintype V] [Fintype E]

theorem fromComparisonWeights_odds (w : ComparisonEdge V E → ℝ)
    (hw : ∀ e, 0 < w e) :
    (M.fromComparisonWeights w hw).odds = M.comparisonGraph.pinOdds w none (some M.target) := by
  rw [← (M.fromComparisonWeights w hw).comparison_pinOdds]
  have heq : (M.fromComparisonWeights w hw).comparisonWeight = w :=
    funext (M.fromComparisonWeights_coordinates w hw)
  rw [heq]
  rfl

end FactorGraphDebate.FactorModel
