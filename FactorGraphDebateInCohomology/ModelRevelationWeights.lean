module

public import FactorGraphDebateInCohomology.MaskedModels
public import FactorGraphDebateInCohomology.ModelPathSupport
public import FactorGraphDebateInCohomology.PreferredRevelation

/-! # Original transcript odds as tagged comparison weights on one fixed graph -/

@[expose] public section

namespace FactorGraphDebate.FactorModel

variable {V E : Type*} [Fintype V] [Fintype E] (M : FactorModel V E)

theorem masked_pairCoordinates_visible (S : Finset V) (e : E)
    (he : M.graph.src e ∈ S ∧ M.graph.dst e ∈ S) :
    (M.masked S).pairCoordinates e = M.pairCoordinates e := by
  classical
  apply (M.masked S).pairCoordinates_unique e
  intro i j
  simpa only [masked, ite_eq_left he] using M.pair_eq_comparisons e i j

theorem masked_pairCoordinates_hidden (S : Finset V) (e : E)
    (he : ¬(M.graph.src e ∈ S ∧ M.graph.dst e ∈ S)) :
    (M.masked S).pairCoordinates e = ⟨1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one⟩ := by
  classical
  apply (M.masked S).pairCoordinates_unique e
  intro i j
  simp only [masked, ite_eq_right he]
  rcases bit_eq_zero_or_one i with rfl | rfl <;>
    rcases bit_eq_zero_or_one j with rfl | rfl <;> norm_num

open Classical in
theorem masked_comparisonWeight (S : Finset V) :
    (M.masked S).comparisonWeight =
      Graph.neutralize (fun e => M.comparisonTag e ⊆ S) M.comparisonWeight := by
  classical
  funext e
  cases e with
  | unary v =>
      by_cases hv : v ∈ S <;>
        simp [comparisonWeight, masked, Graph.neutralize, comparisonTag, hv]
  | leftField e =>
      by_cases he : M.graph.src e ∈ S ∧ M.graph.dst e ∈ S
      · rw [comparisonWeight, M.masked_pairCoordinates_visible S e he]
        simp [Graph.neutralize, comparisonTag, comparisonWeight, Finset.insert_subset_iff,
          Finset.singleton_subset_iff, he.1, he.2]
      · rw [comparisonWeight, M.masked_pairCoordinates_hidden S e he]
        simp [Graph.neutralize, comparisonTag, comparisonWeight, Finset.insert_subset_iff,
          Finset.singleton_subset_iff, he]
  | rightField e =>
      by_cases he : M.graph.src e ∈ S ∧ M.graph.dst e ∈ S
      · rw [comparisonWeight, M.masked_pairCoordinates_visible S e he]
        simp [Graph.neutralize, comparisonTag, comparisonWeight, Finset.insert_subset_iff,
          Finset.singleton_subset_iff, he.1, he.2]
      · rw [comparisonWeight, M.masked_pairCoordinates_hidden S e he]
        simp [Graph.neutralize, comparisonTag, comparisonWeight, Finset.insert_subset_iff,
          Finset.singleton_subset_iff, he]
  | interaction e =>
      by_cases he : M.graph.src e ∈ S ∧ M.graph.dst e ∈ S
      · rw [comparisonWeight, M.masked_pairCoordinates_visible S e he]
        simp [Graph.neutralize, comparisonTag, comparisonWeight, Finset.insert_subset_iff,
          Finset.singleton_subset_iff, he.1, he.2]
      · rw [comparisonWeight, M.masked_pairCoordinates_hidden S e he]
        simp [Graph.neutralize, comparisonTag, comparisonWeight, Finset.insert_subset_iff,
          Finset.singleton_subset_iff, he]

open Classical in
theorem transcriptOdds_eq_masked_comparisons (S : M.Transcript) :
    M.transcriptOdds S = M.comparisonGraph.pinOdds
      (Graph.neutralize (fun e => M.comparisonTag e ⊆ S.val) M.comparisonWeight)
      none (some M.target) := by
  rw [← M.masked_odds S, ← (M.masked S.val).comparison_pinOdds]
  have hweight := M.masked_comparisonWeight S.val
  rw [hweight]
  rfl

open Classical in
theorem transcriptLogOdds_eq_tagged (S : M.Transcript) :
    M.transcriptLogOdds S = M.comparisonGraph.taggedLogOdds
      (fun e => strength (M.comparisonWeight e)) (fun e => preferredBit (M.comparisonWeight e))
      M.comparisonTag none (some M.target) S.val := by
  rw [transcriptLogOdds, logOdds, ← transcriptOdds, M.transcriptOdds_eq_masked_comparisons S,
    M.comparisonGraph.pinOdds_tagged_preferred M.comparisonWeight M.comparisonWeight_pos]
  rfl

end FactorGraphDebate.FactorModel
