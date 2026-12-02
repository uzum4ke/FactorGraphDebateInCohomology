module

public import FactorGraphDebateInCohomology.ClusterEdgeSplit

/-! # A positive pivotal term in the correlation derivative -/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E : Type*} [Fintype V] [Fintype E] (K : Graph V E)

open Classical in
/-- FKG controls the covariance term; one pivotal configuration supplies a
strict, explicit contribution. -/
theorem cluster_pivotal_numerator (v : E → ℝ) (hv : ∀ e, 0 ≤ v e)
    (e : E) (g t : V) (A : Finset E)
    (hA0 : K.clusterConnection A g t = 0)
    (hA1 : K.clusterConnection (insert e A) g t = 1) :
    (K.clusterPartition v) *
        (∑ B, K.clusterWeight v B *
          (K.clusterJoinRatio B e * K.clusterConnection (insert e B) g t)) -
      (∑ B, K.clusterWeight v B * K.clusterConnection B g t) *
        (∑ B, K.clusterWeight v B * K.clusterJoinRatio B e) ≥
      K.clusterPartition v * K.clusterWeight v A / 2 := by
  classical
  have hb0 (B : Finset E) : 0 ≤ K.clusterJoinRatio B e :=
    (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (K.clusterJoinRatio_bounds B e).1
  have hFKG := K.cluster_fkg v hv (fun B => K.clusterConnection B g t)
    (fun B => K.clusterJoinRatio B e) (fun B => K.clusterConnection_nonneg B g t)
    hb0 (K.clusterConnection_mono g t) (K.clusterJoinRatio_mono e)
  have hgap (B : Finset E) :
      0 ≤ K.clusterWeight v B * (K.clusterJoinRatio B e *
        (K.clusterConnection (insert e B) g t - K.clusterConnection B g t)) :=
    mul_nonneg (K.clusterWeight_nonneg v hv B)
      (mul_nonneg (hb0 B) (sub_nonneg.mpr
        (K.clusterConnection_mono g t (Finset.subset_insert e B))))
  have hterm := Finset.single_le_sum (fun B _ => hgap B) (Finset.mem_univ A)
  rw [hA0, hA1, sub_zero, mul_one] at hterm
  have hlo := mul_le_mul_of_nonneg_left (K.clusterJoinRatio_bounds A e).1
    (K.clusterWeight_nonneg v hv A)
  have hsum := hlo.trans hterm
  have hmul := mul_le_mul_of_nonneg_left hsum (K.clusterPartition_pos v hv).le
  have heq : (∑ B, K.clusterWeight v B * (K.clusterJoinRatio B e *
        K.clusterConnection (insert e B) g t)) =
      (∑ B, K.clusterWeight v B *
        (K.clusterConnection B g t * K.clusterJoinRatio B e)) +
      ∑ B, K.clusterWeight v B * (K.clusterJoinRatio B e *
        (K.clusterConnection (insert e B) g t - K.clusterConnection B g t)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro B _
    ring
  rw [heq]
  change _ ≤ K.clusterPartition v * _ at hFKG
  nlinarith only [hmul, hFKG]

end FactorGraphDebate.Graph
