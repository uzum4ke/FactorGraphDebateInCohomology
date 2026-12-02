module

public import FactorGraphDebateInCohomology.IsingDerivativeBound
public import FactorGraphDebateInCohomology.IsingMonotonicity
public import FactorGraphDebateInCohomology.PathPivotal

/-! # The finite ferromagnetic two-point lemma, including strictness -/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E : Type*} [Fintype V] [Fintype E] (K : Graph V E)

open Classical in
/-- The quantitative part of the manuscript's GKS lemma. Every edge of a
simple edge-labelled pin path has the stated derivative lower bound. -/
theorem isingCorrelation_path_derivative (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (g t : V) (p : K.EdgeWalk g t) (hp : p.IsPath) (e : E) (he : e ∈ p.edges) :
    ∃ d, HasDerivAt (fun x => K.isingCorrelation (Function.update J e x) g t) d (J e) ∧
      Real.exp (-2 * ∑ f, J f) * (∏ f ∈ p.edges.toFinset.erase e, J f) ≤ d := by
  classical
  have h := EdgeWalk.path_pivotal K p hp e he
  exact K.isingCorrelation_derivative_of_pivotal J hJ e g t _ (Finset.notMem_erase _ _) h.1 h.2

open Classical in
/-- In particular, positive strengths on the other path edges make this
coordinate derivative strictly positive. -/
theorem isingCorrelation_path_derivative_pos (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (g t : V) (p : K.EdgeWalk g t) (hp : p.IsPath) (e : E) (he : e ∈ p.edges)
    (hpos : ∀ f ∈ p.edges.toFinset.erase e, 0 < J f) :
    0 < deriv (fun x => K.isingCorrelation (Function.update J e x) g t) (J e) := by
  obtain ⟨d, hd, hlo⟩ := K.isingCorrelation_path_derivative J hJ g t p hp e he
  rw [hd.deriv]
  exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) (Finset.prod_pos hpos)) hlo

end FactorGraphDebate.Graph
