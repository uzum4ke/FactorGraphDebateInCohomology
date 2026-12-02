module

public import FactorGraphDebateInCohomology.ClusterConnectivity
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Holley comparison and monotonicity of the random-cluster two-point function
-/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E : Type*} [Fintype V] [Fintype E] (K : Graph V E)

open Classical in
theorem subset_monomial_comparison (v w : E → ℝ) (hv : ∀ e, 0 ≤ v e)
    (hvw : ∀ e, v e ≤ w e) (A B : Finset E) :
    (∏ e ∈ A, v e) * (∏ e ∈ B, w e) ≤
      (∏ e ∈ A ∩ B, v e) * ∏ e ∈ A ∪ B, w e := by
  classical
  rw [← Fintype.prod_ite_mem A, ← Fintype.prod_ite_mem B,
    ← Fintype.prod_ite_mem (A ∩ B), ← Fintype.prod_ite_mem (A ∪ B),
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀
  · intro e _
    apply mul_nonneg
    · split_ifs <;> first | exact hv e | exact zero_le_one
    · split_ifs <;> first | exact (hv e).trans (hvw e) | exact zero_le_one
  · intro e _
    by_cases ha : e ∈ A <;> by_cases hb : e ∈ B <;>
      simp [ha, hb, hvw e]

open Classical in
theorem clusterWeight_holley (v w : E → ℝ) (hv : ∀ e, 0 ≤ v e)
    (hvw : ∀ e, v e ≤ w e) (A B : Finset E) :
    K.clusterWeight v A * K.clusterWeight w B ≤
      K.clusterWeight v (A ∩ B) * K.clusterWeight w (A ∪ B) := by
  classical
  have hmono := subset_monomial_comparison v w hv hvw A B
  have hc := K.clusterMultiplicity_logSupermodular A B
  have hprod := mul_le_mul hc hmono
    (mul_nonneg (Finset.prod_nonneg fun e _ => hv e)
      (Finset.prod_nonneg fun e _ => (hv e).trans (hvw e)))
    (mul_nonneg (K.clusterMultiplicity_pos (A ∩ B)).le (K.clusterMultiplicity_pos (A ∪ B)).le)
  unfold clusterWeight
  nlinarith only [hprod]

/-- Every increasing observable has increasing expectation as edge strengths increase. -/
theorem cluster_expectation_mono (v w : E → ℝ) (hv : ∀ e, 0 ≤ v e)
    (hvw : ∀ e, v e ≤ w e) (f : Finset E → ℝ) (hf0 : ∀ A, 0 ≤ f A) (hf : Monotone f) :
    (∑ A, K.clusterWeight v A * f A) / K.clusterPartition v ≤
      (∑ A, K.clusterWeight w A * f A) / K.clusterPartition w := by
  classical
  have hw : ∀ e, 0 ≤ w e := fun e => (hv e).trans (hvw e)
  have hc := four_functions_theorem_univ (K.clusterWeight w)
    (fun A => f A * K.clusterWeight v A) (K.clusterWeight v)
    (fun A => f A * K.clusterWeight w A)
    (K.clusterWeight_nonneg w hw) (fun A => mul_nonneg (hf0 A) (K.clusterWeight_nonneg v hv A))
    (K.clusterWeight_nonneg v hv) (fun A => mul_nonneg (hf0 A) (K.clusterWeight_nonneg w hw A))
    (by
      intro A B
      have hW := K.clusterWeight_holley v w hv hvw B A
      have hF := hf (show B ⊆ A ∪ B from Finset.subset_union_right)
      have h := mul_le_mul hW hF (hf0 B)
        (mul_nonneg (K.clusterWeight_nonneg v hv (B ∩ A)) (K.clusterWeight_nonneg w hw (B ∪ A)))
      simpa only [Finset.inter_comm, Finset.union_comm, mul_left_comm, mul_comm, mul_assoc] using h)
  apply (div_le_div_iff₀ (K.clusterPartition_pos v hv) (K.clusterPartition_pos w hw)).mpr
  simpa only [clusterPartition, mul_comm, mul_left_comm] using hc

/-- Weak monotonicity of the zero-field endpoint connection probability. -/
theorem clusterCorrelation_mono (v w : E → ℝ) (hv : ∀ e, 0 ≤ v e)
    (hvw : ∀ e, v e ≤ w e) (g t : V) :
    K.clusterCorrelation v g t ≤ K.clusterCorrelation w g t := by
  exact K.cluster_expectation_mono v w hv hvw (fun A => K.clusterConnection A g t)
    (fun A => K.clusterConnection_nonneg A g t) (K.clusterConnection_mono g t)

end FactorGraphDebate.Graph
