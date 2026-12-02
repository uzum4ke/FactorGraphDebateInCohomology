module

public import FactorGraphDebateInCohomology.ClusterPivotal
public import FactorGraphDebateInCohomology.AffineCorrelation

/-! # Strict differentiation through one random-cluster edge -/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E : Type*} [Fintype V] [Fintype E] (K : Graph V E)

noncomputable def edgeZ1 (v : E → ℝ) (e : E) : ℝ := by
  classical
  exact ∑ A, K.clusterWeight (Function.update v e 0) A * K.clusterJoinRatio A e

noncomputable def edgeU0 (v : E → ℝ) (e : E) (g t : V) : ℝ := by
  classical
  exact ∑ A, K.clusterWeight (Function.update v e 0) A * K.clusterConnection A g t

noncomputable def edgeU1 (v : E → ℝ) (e : E) (g t : V) : ℝ := by
  classical
  exact ∑ A, K.clusterWeight (Function.update v e 0) A *
    (K.clusterJoinRatio A e * K.clusterConnection (insert e A) g t)

open Classical in
theorem clusterCorrelation_update (v : E → ℝ) (e : E) (x : ℝ) (g t : V) :
    K.clusterCorrelation (Function.update v e x) g t =
      (K.edgeU0 v e g t + x * K.edgeU1 v e g t) /
        (K.clusterPartition (Function.update v e 0) + x * K.edgeZ1 v e) := by
  classical
  unfold clusterCorrelation clusterPartition edgeU0 edgeU1 edgeZ1
  rw [K.cluster_sum_update v e x (fun A => K.clusterConnection A g t)]
  have h := K.cluster_sum_update v e x (fun _ => 1)
  simp only [mul_one] at h
  rw [h]

open Classical in
theorem edgeZ1_bounds (v : E → ℝ) (hv : ∀ e, 0 ≤ v e) (e : E) :
    0 ≤ K.edgeZ1 v e ∧ K.edgeZ1 v e ≤ K.clusterPartition (Function.update v e 0) := by
  classical
  have hv0 : ∀ f, 0 ≤ Function.update v e 0 f := by intro f; by_cases h : f = e <;> simp [h, hv]
  constructor
  · apply Finset.sum_nonneg
    intro A _
    exact mul_nonneg (K.clusterWeight_nonneg _ hv0 A)
      ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (K.clusterJoinRatio_bounds A e).1)
  · apply Finset.sum_le_sum
    intro A _
    exact mul_le_of_le_one_right (K.clusterWeight_nonneg _ hv0 A)
      (K.clusterJoinRatio_bounds A e).2

open Classical in
/-- A pivotal selected-edge set gives a strictly positive derivative, with
an explicit probability lower bound. -/
theorem clusterCorrelation_edge_derivative (v : E → ℝ) (hv : ∀ e, 0 ≤ v e)
    (e : E) (g t : V) (j : ℝ) (hj : 0 ≤ j) (A : Finset E)
    (hA0 : K.clusterConnection A g t = 0)
    (hA1 : K.clusterConnection (insert e A) g t = 1) :
    ∃ d, HasDerivAt
      (fun x => K.clusterCorrelation (Function.update v e (Real.exp (2 * x) - 1)) g t) d j ∧
      K.clusterWeight (Function.update v e 0) A /
        (K.clusterPartition (Function.update v e 0) * Real.exp (2 * j)) ≤ d := by
  classical
  have hv0 : ∀ f, 0 ≤ Function.update v e 0 f := by intro f; by_cases h : f = e <;> simp [h, hv]
  have hZ := K.clusterPartition_pos _ hv0
  have hq : 1 ≤ Real.exp (2 * j) := Real.one_le_exp_iff.mpr (by linarith)
  have hb := K.edgeZ1_bounds v hv e
  have hd : 0 < K.clusterPartition (Function.update v e 0) +
      (Real.exp (2 * j) - 1) * K.edgeZ1 v e :=
    add_pos_of_pos_of_nonneg hZ (mul_nonneg (sub_nonneg.mpr hq) hb.1)
  let d := 2 * Real.exp (2 * j) *
    (K.edgeU1 v e g t * K.clusterPartition (Function.update v e 0) -
      K.edgeU0 v e g t * K.edgeZ1 v e) /
      (K.clusterPartition (Function.update v e 0) +
        (Real.exp (2 * j) - 1) * K.edgeZ1 v e) ^ 2
  refine ⟨d, ?_, ?_⟩
  · simpa only [K.clusterCorrelation_update] using
      affineCorrelation_hasDerivAt (K.edgeU0 v e g t) (K.edgeU1 v e g t)
        (K.clusterPartition (Function.update v e 0)) (K.edgeZ1 v e) j hd.ne'
  · apply affineCorrelation_derivative_lower _ _ _ _ _ _ hZ hb.1 hb.2 hq
      (K.clusterWeight_nonneg _ hv0 A)
    simpa only [edgeU0, edgeU1, edgeZ1, mul_comm] using
      K.cluster_pivotal_numerator (Function.update v e 0) hv0 e g t A hA0 hA1

end FactorGraphDebate.Graph
