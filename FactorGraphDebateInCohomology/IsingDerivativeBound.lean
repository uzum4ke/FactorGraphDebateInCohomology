module

public import FactorGraphDebateInCohomology.ClusterDerivative
public import FactorGraphDebateInCohomology.ClusterProbabilityBound
public import FactorGraphDebateInCohomology.IsingRepresentation

/-! # The quantitative Ising derivative bound from a pivotal witness -/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E : Type*} [Fintype V] [Fintype E] (K : Graph V E)

open Classical in
theorem ising_pivotal_probability_lower (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (e : E) (A : Finset E) (he : e ∉ A) :
    Real.exp (-2 * ∑ f, J f) * (∏ f ∈ A, J f) ≤
      K.clusterWeight (Function.update (fun f => Real.exp (2 * J f) - 1) e 0) A /
        (K.clusterPartition (Function.update (fun f => Real.exp (2 * J f) - 1) e 0) *
          Real.exp (2 * J e)) := by
  classical
  let v : E → ℝ := Function.update (fun f => Real.exp (2 * J f) - 1) e 0
  have hv : ∀ f, 0 ≤ v f := by
    intro f
    by_cases hf : f = e
    · simp [v, hf]
    · simp only [v, Function.update_of_ne hf]
      exact sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by linarith [hJ f]))
  have hp : (∏ f ∈ A, J f) ≤ ∏ f ∈ A, v f / 2 := by
    apply Finset.prod_le_prod₀ (fun f _ => hJ f)
    intro f hf
    have hfe : f ≠ e := fun h => he (h ▸ hf)
    simp only [v, Function.update_of_ne hfe]
    have hh := Real.add_one_le_exp (2 * J f)
    linarith
  have hc : 0 < ∏ f, (1 + v f) := Finset.prod_pos fun f _ => by linarith [hv f]
  have hcap : (∏ f, (1 + v f)) * Real.exp (2 * J e) = Real.exp (2 * ∑ f, J f) := by
    have hve : 1 + v e = 1 := by simp [v]
    rw [← Finset.prod_erase Finset.univ (f := fun f : E => 1 + v f) hve]
    have heq : (∏ f ∈ Finset.univ.erase e, (1 + v f)) =
        ∏ f ∈ Finset.univ.erase e, Real.exp (2 * J f) := by
      apply Finset.prod_congr rfl
      intro f hf
      have hfe := (Finset.mem_erase.mp hf).1
      simp only [v, Function.update_of_ne hfe]
      ring
    rw [heq, Finset.prod_erase_mul _ _ (Finset.mem_univ e), ← Real.exp_sum, Finset.mul_sum]
  have hprob := K.cluster_probability_lower v hv A
  have hdiv := div_le_div_of_nonneg_right hprob (Real.exp_pos (2 * J e)).le
  simp only [div_div] at hdiv
  calc
    _ = (∏ f ∈ A, J f) / ((∏ f, (1 + v f)) * Real.exp (2 * J e)) := by
      rw [hcap, show -2 * ∑ f, J f = -(2 * ∑ f, J f) by ring, Real.exp_neg]
      ring
    _ ≤ (∏ f ∈ A, v f / 2) / ((∏ f, (1 + v f)) * Real.exp (2 * J e)) :=
      div_le_div_of_nonneg_right hp (mul_pos hc (Real.exp_pos _)).le
    _ ≤ _ := hdiv

open Classical in
/-- A selected edge set that connects the pins only after adding `e` yields
the manuscript's exponential-times-path-product derivative estimate. -/
theorem isingCorrelation_derivative_of_pivotal (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (e : E) (g t : V) (A : Finset E) (he : e ∉ A)
    (hA0 : K.clusterConnection A g t = 0)
    (hA1 : K.clusterConnection (insert e A) g t = 1) :
    ∃ d, HasDerivAt (fun x => K.isingCorrelation (Function.update J e x) g t) d (J e) ∧
      Real.exp (-2 * ∑ f, J f) * (∏ f ∈ A, J f) ≤ d := by
  classical
  let v : E → ℝ := fun f => Real.exp (2 * J f) - 1
  have hv : ∀ f, 0 ≤ v f := fun f => sub_nonneg.mpr
    (Real.one_le_exp_iff.mpr (by linarith [hJ f]))
  obtain ⟨d, hd, hlo⟩ := K.clusterCorrelation_edge_derivative v hv e g t (J e) (hJ e) A hA0 hA1
  refine ⟨d, ?_, (K.ising_pivotal_probability_lower J hJ e A he).trans hlo⟩
  have heq (x : ℝ) : (fun f => Real.exp (2 * Function.update J e x f) - 1) =
      Function.update v e (Real.exp (2 * x) - 1) := by
    funext f
    by_cases hf : f = e <;> simp [hf, v]
  simpa only [K.isingCorrelation_cluster, heq] using hd

end FactorGraphDebate.Graph
