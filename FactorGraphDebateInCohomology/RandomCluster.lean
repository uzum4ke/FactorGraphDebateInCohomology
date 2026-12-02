module

public import FactorGraphDebateInCohomology.ClusterCounting
public import FactorGraphDebateInCohomology.Characters
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Finite random-cluster partition expansion
-/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E : Type*} [Fintype V] [Fintype E] (K : Graph V E)

noncomputable def clusterSpinWeight (v : E → ℝ) (s : V → Bit) : ℝ := by
  classical
  exact ∏ e, (1 + v e * (if s (K.src e) = s (K.dst e) then 1 else 0))

noncomputable def clusterPartition (v : E → ℝ) : ℝ := ∑ A : Finset E, K.clusterWeight v A

open Classical in
theorem clusterSpinWeight_expansion (v : E → ℝ) (s : V → Bit) :
    K.clusterSpinWeight v s = ∑ A : Finset E,
      (∏ e ∈ A, v e) * if s ∈ K.clusterSpace A then 1 else 0 := by
  classical
  unfold clusterSpinWeight
  rw [Finset.prod_one_add]
  simp only [Finset.powerset_univ]
  apply Finset.sum_congr rfl
  intro A _
  rw [Finset.prod_mul_distrib, K.product_agreement_indicator]

open Classical in
theorem clusterPartition_eq_spinSum (v : E → ℝ) :
    K.clusterPartition v = ∑ s : V → Bit, K.clusterSpinWeight v s := by
  classical
  let : DecidableEq V := Classical.decEq _
  simp_rw [K.clusterSpinWeight_expansion]
  rw [Finset.sum_comm]
  unfold clusterPartition
  apply Finset.sum_congr rfl
  intro A _
  rw [← Finset.mul_sum, ← K.clusterMultiplicity_eq_sum]
  exact mul_comm _ _

theorem clusterPartition_pos (v : E → ℝ) (hv : ∀ e, 0 ≤ v e) : 0 < K.clusterPartition v := by
  classical
  unfold clusterPartition
  apply Finset.sum_pos'
  · intro A _
    exact K.clusterWeight_nonneg v hv A
  · refine ⟨∅, Finset.mem_univ _, ?_⟩
    simpa [clusterWeight] using K.clusterMultiplicity_pos ∅

noncomputable def clusterConnection (A : Finset E) (g t : V) : ℝ := by
  classical
  exact if (K.restrictEdges (fun e => e ∈ A)).component g =
    (K.restrictEdges (fun e => e ∈ A)).component t then 1 else 0

noncomputable def clusterCorrelation (v : E → ℝ) (g t : V) : ℝ :=
  (∑ A : Finset E, K.clusterWeight v A * K.clusterConnection A g t) / K.clusterPartition v

theorem clusterCorrelation_nonneg (v : E → ℝ) (hv : ∀ e, 0 ≤ v e) (g t : V) :
    0 ≤ K.clusterCorrelation v g t := by
  classical
  apply div_nonneg _ (K.clusterPartition_pos v hv).le
  apply Finset.sum_nonneg
  intro A _
  apply mul_nonneg (K.clusterWeight_nonneg v hv A)
  unfold clusterConnection
  split_ifs <;> norm_num

end FactorGraphDebate.Graph
