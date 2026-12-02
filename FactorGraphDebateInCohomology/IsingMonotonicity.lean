module

public import FactorGraphDebateInCohomology.IsingRepresentation
public import FactorGraphDebateInCohomology.ClusterMonotonicity

/-! # The finite ferromagnetic two-point inequalities -/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E : Type*} [Fintype V] [Fintype E] (K : Graph V E)

/-- Increasing any collection of nonnegative Ising couplings increases the
free-spin two-point function. Loops and parallel edges are allowed. -/
theorem isingCorrelation_mono (J J' : E → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (hJJ' : ∀ e, J e ≤ J' e) (g t : V) :
    K.isingCorrelation J g t ≤ K.isingCorrelation J' g t := by
  simp only [K.isingCorrelation_cluster]
  apply K.clusterCorrelation_mono
  · intro e
    exact sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by linarith [hJ e]))
  · intro e
    exact sub_le_sub_right (Real.exp_le_exp.mpr (by linarith [hJJ' e])) 1

end FactorGraphDebate.Graph
