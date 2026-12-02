module

public import FactorGraphDebateInCohomology.TaggedSufficiency
public import FactorGraphDebateInCohomology.TheoremA

/-!
# Path support and tagged sufficiency for a factor model's comparison graph
-/

@[expose] public section

namespace FactorGraphDebate.FactorModel

variable {V E : Type*} [Fintype V] [Fintype E] (M : FactorModel V E)

theorem comparison_pinPartition (i : Bit) :
    M.comparisonGraph.pinPartition M.comparisonWeight none (some M.target) i =
      M.comparisonGraph.pinnedSum M.comparisonWeight M.pins (M.pinLabel i) := by
  classical
  unfold Graph.pinPartition Graph.pinnedSum
  apply Finset.sum_congr rfl
  intro s _
  simp only [M.pin_condition, Graph.spinWeight]

theorem comparison_pinOdds :
    M.comparisonGraph.pinOdds M.comparisonWeight none (some M.target) = M.odds := by
  have hκ := ne_of_gt M.kappa_pos
  rw [odds, M.partition_eq_kappa_pinnedSum, M.partition_eq_kappa_pinnedSum,
    ← M.comparison_pinPartition, ← M.comparison_pinPartition]
  exact (mul_div_mul_left _ _ hκ).symm

open Classical in
/-- The original factor-model judge depends only on its full comparison path support. -/
theorem odds_eq_pathSupport :
    M.odds = (M.comparisonGraph.pinPathSupport none (some M.target)).pinOdds
      (fun e => M.comparisonWeight e.val) none (some M.target) := by
  rw [← M.comparison_pinOdds]
  exact M.comparisonGraph.pinOdds_eq_pathSupport _ M.comparisonWeight_pos _ _ (by simp)

noncomputable def requiredComparisonTranscript : M.Transcript := by
  classical
  exact ⟨M.comparisonGraph.requiredTranscript none (some M.target) M.target M.comparisonTag,
    Finset.mem_insert_self ..⟩

open Classical in
/-- The least sufficient transcript on a fixed tagged comparison skeleton (`cor:sufficient`). -/
theorem comparison_universalSufficiency_iff (S : M.Transcript) :
    M.comparisonGraph.UniversallyTagSufficient none (some M.target) M.comparisonTag S.val ↔
      M.requiredComparisonTranscript.val ⊆ S.val := by
  exact M.comparisonGraph.least_universallyTagSufficient none (some M.target) (by simp)
    M.target M.comparisonTag S.val S.property

end FactorGraphDebate.FactorModel
