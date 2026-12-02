module

public import FactorGraphDebateInCohomology.FerromagneticGKS
public import FactorGraphDebateInCohomology.IsingContinuity
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # A finite reveal has the explicit strict path margin -/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E : Type*} [Fintype V] [Fintype E] (K : Graph V E)

open Classical in
theorem isingCorrelation_edge_margin (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (g t : V) (p : K.EdgeWalk g t) (hp : p.IsPath) (e : E) (he : e ∈ p.edges) :
    Real.exp (-2 * ∑ f, J f) * (∏ f ∈ p.edges.toFinset.erase e, J f) * J e ≤
      K.isingCorrelation J g t - K.isingCorrelation (Function.update J e 0) g t := by
  classical
  let F : ℝ → ℝ := fun x => K.isingCorrelation (Function.update J e x) g t
  let C := Real.exp (-2 * ∑ f, J f) * ∏ f ∈ p.edges.toFinset.erase e, J f
  have hprod : 0 ≤ ∏ f ∈ p.edges.toFinset.erase e, J f :=
    Finset.prod_nonneg fun f _ => hJ f
  have hder (x : ℝ) (hx : x ∈ Set.Icc 0 (J e)) :
      DifferentiableAt ℝ F x ∧ C ≤ deriv F x := by
    have hJx : ∀ f, 0 ≤ Function.update J e x f := by
      intro f
      by_cases hf : f = e <;> simp [hf, hx.1, hJ]
    obtain ⟨d, hd, hlo⟩ := K.isingCorrelation_path_derivative
      (Function.update J e x) hJx g t p hp e he
    have hd' : HasDerivAt F d x := by
      simpa only [Function.update_idem, Function.update_self, F] using hd
    have hsum : (∑ f, Function.update J e x f) ≤ ∑ f, J f := by
      apply Finset.sum_le_sum
      intro f _
      by_cases hf : f = e <;> simp [hf, hx.2]
    have hexp := Real.exp_le_exp.mpr
      (show -2 * ∑ f, J f ≤ -2 * ∑ f, Function.update J e x f by linarith)
    have hprod' : (∏ f ∈ p.edges.toFinset.erase e, Function.update J e x f) =
        ∏ f ∈ p.edges.toFinset.erase e, J f := by
      apply Finset.prod_congr rfl
      intro f hf
      exact Function.update_of_ne (Finset.mem_erase.mp hf).1 x J
    rw [hprod'] at hlo
    refine ⟨hd'.differentiableAt, ?_⟩
    rw [hd'.deriv]
    exact (mul_le_mul_of_nonneg_right hexp hprod).trans hlo
  have h := (convex_Icc (0 : ℝ) (J e)).mul_sub_le_image_sub_of_le_deriv
    (K.continuous_isingCorrelation_update J e g t).continuousOn
    (fun x hx => (hder x (interior_subset hx)).1.differentiableWithinAt)
    (fun x hx => (hder x (interior_subset hx)).2)
    0 ⟨le_rfl, hJ e⟩ (J e) ⟨hJ e, le_rfl⟩ (hJ e)
  simpa only [sub_zero, Function.update_eq_self, F, C] using h

end FactorGraphDebate.Graph
