module

public import FactorGraphDebateInCohomology.IsingMonotonicity
public import FactorGraphDebateInCohomology.PinBias

/-! # The pinned bias is the free-spin Ising correlation -/

@[expose] public section

namespace FactorGraphDebate

lemma exp_spin_bitWeight (J : ℝ) (b : Bit) :
    Real.exp (J * spin b) = Real.exp J * bitWeight (Real.exp (-2 * J)) b := by
  rcases bit_eq_zero_or_one b with rfl | rfl
  · simp
  · simp only [spin_one, mul_neg_one, bitWeight_one]
    rw [← Real.exp_add]
    congr 1
    ring

namespace Graph

variable {V E : Type*} [Fintype V] [Fintype E] (K : Graph V E)

theorem isingWeight_eq_spinWeight (J : E → ℝ) (s : V → Bit) :
    K.isingWeight J s = Real.exp (∑ e, J e) *
      K.spinWeight (fun e => Real.exp (-2 * J e)) s := by
  classical
  unfold isingWeight spinWeight edgeWeight
  rw [Real.exp_sum]
  simp_rw [exp_spin_bitWeight]
  rw [Finset.prod_mul_distrib, Real.exp_sum]

/-- Freeing the reference spin leaves the pin correlation unchanged. -/
theorem isingCorrelation_eq_pinBias (J : E → ℝ) (g t : V) :
    K.isingCorrelation J g t = K.pinBias (fun e => Real.exp (-2 * J e)) g t := by
  classical
  rw [K.pinBias_eq_free_moment]
  unfold isingCorrelation isingMoment isingPartition fullPinMoment fullPartition
  simp_rw [K.isingWeight_eq_spinWeight, mul_left_comm (spin (_ + _))]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (ne_of_gt (Real.exp_pos _))

theorem ferromagnetic_pinBias_nonneg (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e) (g t : V) :
    0 ≤ K.pinBias (fun e => Real.exp (-2 * J e)) g t := by
  rw [← K.isingCorrelation_eq_pinBias]
  exact K.isingCorrelation_nonneg J hJ g t

theorem ferromagnetic_pinBias_mono (J J' : E → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (hJJ' : ∀ e, J e ≤ J' e) (g t : V) :
    K.pinBias (fun e => Real.exp (-2 * J e)) g t ≤
      K.pinBias (fun e => Real.exp (-2 * J' e)) g t := by
  simp only [← K.isingCorrelation_eq_pinBias]
  exact K.isingCorrelation_mono J J' hJ hJJ' g t

end Graph
end FactorGraphDebate
