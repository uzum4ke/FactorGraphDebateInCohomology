module

public import FactorGraphDebateInCohomology.ClusterMoments
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Zero-field Ising weights and the finite random-cluster representation
-/

@[expose] public section

namespace FactorGraphDebate

lemma exp_spin_cluster (J : ℝ) (b : Bit) :
    Real.exp (J * spin b) = Real.exp (-J) *
      (1 + (Real.exp (2 * J) - 1) * (if b = 0 then 1 else 0)) := by
  rcases bit_eq_zero_or_one b with rfl | rfl
  · simp only [spin_zero, mul_one, ite_true]
    rw [show 1 + (Real.exp (2 * J) - 1) = Real.exp (2 * J) by ring, ← Real.exp_add]
    congr 1
    ring
  · simp

namespace Graph

variable {V E : Type*} [Fintype V] [Fintype E] (K : Graph V E)

noncomputable def isingWeight (J : E → ℝ) (s : V → Bit) : ℝ :=
  Real.exp (∑ e, J e * spin (K.coboundary s e))

noncomputable def isingPartition (J : E → ℝ) : ℝ := by
  classical
  exact ∑ s : V → Bit, K.isingWeight J s

noncomputable def isingMoment (J : E → ℝ) (g t : V) : ℝ := by
  classical
  exact ∑ s : V → Bit, spin (s g + s t) * K.isingWeight J s

noncomputable def isingCorrelation (J : E → ℝ) (g t : V) : ℝ :=
  K.isingMoment J g t / K.isingPartition J

/-- The energy is exactly the usual `sum J_e σ_src σ_dst`. -/
theorem isingWeight_spin_product (J : E → ℝ) (s : V → Bit) :
    K.isingWeight J s = Real.exp (∑ e, J e * spin (s (K.src e)) * spin (s (K.dst e))) := by
  unfold isingWeight
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  rw [coboundary_apply, spin_sub]
  ring

theorem isingWeight_cluster (J : E → ℝ) (s : V → Bit) :
    K.isingWeight J s = Real.exp (-(∑ e, J e)) *
      K.clusterSpinWeight (fun e => Real.exp (2 * J e) - 1) s := by
  classical
  unfold isingWeight clusterSpinWeight
  rw [Real.exp_sum]
  simp_rw [exp_spin_cluster]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro e _
  rcases bit_eq_zero_or_one (s (K.src e)) with h | h <;>
    rcases bit_eq_zero_or_one (s (K.dst e)) with h' | h' <;>
      norm_num [coboundary_apply, h, h']

theorem isingPartition_cluster (J : E → ℝ) :
    K.isingPartition J = Real.exp (-(∑ e, J e)) *
      K.clusterPartition (fun e => Real.exp (2 * J e) - 1) := by
  classical
  unfold isingPartition
  simp_rw [K.isingWeight_cluster]
  rw [← Finset.mul_sum, K.clusterPartition_eq_spinSum]

theorem isingMoment_cluster (J : E → ℝ) (g t : V) :
    K.isingMoment J g t = Real.exp (-(∑ e, J e)) *
      ∑ A : Finset E, K.clusterWeight (fun e => Real.exp (2 * J e) - 1) A *
        K.clusterConnection A g t := by
  classical
  unfold isingMoment
  simp_rw [K.isingWeight_cluster, mul_left_comm (spin (_ + _))]
  rw [← Finset.mul_sum, K.cluster_moment_expansion]

theorem isingCorrelation_cluster (J : E → ℝ) (g t : V) :
    K.isingCorrelation J g t = K.clusterCorrelation (fun e => Real.exp (2 * J e) - 1) g t := by
  rw [isingCorrelation, K.isingMoment_cluster, K.isingPartition_cluster, clusterCorrelation]
  exact mul_div_mul_left _ _ (ne_of_gt (Real.exp_pos _))

/-- The first GKS inequality for the zero-field two-point function. -/
theorem isingCorrelation_nonneg (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e) (g t : V) :
    0 ≤ K.isingCorrelation J g t := by
  rw [K.isingCorrelation_cluster]
  apply K.clusterCorrelation_nonneg
  intro e
  exact sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by linarith [hJ e]))

end Graph
end FactorGraphDebate
