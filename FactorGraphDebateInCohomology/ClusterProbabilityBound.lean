module

public import FactorGraphDebateInCohomology.ClusterInsertion
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # An explicit lower bound on a selected cluster configuration -/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E : Type*} [Fintype V] [Fintype E] (K : Graph V E)

open Classical in
theorem clusterPartition_upper (v : E → ℝ) (hv : ∀ e, 0 ≤ v e) :
    K.clusterPartition v ≤ (2 : ℝ) ^ Fintype.card V * ∏ e, (1 + v e) := by
  classical
  rw [K.clusterPartition_eq_spinSum]
  have hs (s : V → Bit) : K.clusterSpinWeight v s ≤ ∏ e, (1 + v e) := by
    apply Finset.prod_le_prod₀
    · intro e _
      exact add_nonneg zero_le_one (mul_nonneg (hv e) (by split_ifs <;> norm_num))
    · intro e _
      by_cases h : s (K.src e) = s (K.dst e)
      · simp only [h, ite_true, mul_one, le_refl]
      · simp only [h, ite_false, mul_zero, add_zero]
        linarith [hv e]
  calc
    _ ≤ ∑ _s : V → Bit, ∏ e, (1 + v e) := Finset.sum_le_sum fun s _ => hs s
    _ = _ := by simp [Fintype.card_fun, Bit]

open Classical in
theorem clusterWeight_lower (v : E → ℝ) (hv : ∀ e, 0 ≤ v e) (A : Finset E) :
    (2 : ℝ) ^ Fintype.card V * (∏ e ∈ A, v e / 2) ≤ K.clusterWeight v A := by
  classical
  have hM : (2 : ℝ) ^ Fintype.card V / 2 ^ A.card ≤ K.clusterMultiplicity A :=
    (div_le_iff₀ (by positivity)).mpr (K.clusterMultiplicity_lower A)
  have h := mul_le_mul_of_nonneg_right hM
    (show 0 ≤ ∏ e ∈ A, v e from Finset.prod_nonneg fun e _ => hv e)
  simpa only [Finset.prod_div_distrib, Finset.prod_const, clusterWeight, div_mul_eq_mul_div,
    mul_div_assoc] using h

open Classical in
/-- The cluster probability dominates the product of the half-strengths,
divided by the product of `1 + v_e`. -/
theorem cluster_probability_lower (v : E → ℝ) (hv : ∀ e, 0 ≤ v e) (A : Finset E) :
    (∏ e ∈ A, v e / 2) / (∏ e, (1 + v e)) ≤
      K.clusterWeight v A / K.clusterPartition v := by
  classical
  have hp : 0 ≤ ∏ e ∈ A, v e / 2 := Finset.prod_nonneg fun e _ => div_nonneg (hv e) (by norm_num)
  have hc : 0 < ∏ e, (1 + v e) := Finset.prod_pos fun e _ => by linarith [hv e]
  apply (div_le_div_iff₀ hc (K.clusterPartition_pos v hv)).mpr
  have h1 := mul_le_mul_of_nonneg_left (K.clusterPartition_upper v hv) hp
  have h2 := mul_le_mul_of_nonneg_right (K.clusterWeight_lower v hv A) hc.le
  nlinarith only [h1, h2]

end FactorGraphDebate.Graph
