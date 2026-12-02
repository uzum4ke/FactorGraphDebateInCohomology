module

public import FactorGraphDebateInCohomology.IsingRepresentation
public import Mathlib.Topology.Algebra.Order.Field

/-! # Continuity and positivity of finite Ising sums -/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E : Type*} [Fintype V] [Fintype E] (K : Graph V E)

theorem isingPartition_pos (J : E → ℝ) : 0 < K.isingPartition J := by
  classical
  apply Finset.sum_pos'
  · intro s _
    exact (Real.exp_pos _).le
  · exact ⟨fun _ => 0, Finset.mem_univ _, Real.exp_pos _⟩

theorem continuous_isingWeight (s : V → Bit) : Continuous (fun J : E → ℝ => K.isingWeight J s) := by
  unfold isingWeight
  exact (continuous_finsetSum _ (fun e _ => (continuous_apply e).mul_const _)).rexp

theorem continuous_isingPartition : Continuous K.isingPartition := by
  classical
  exact continuous_finsetSum _ fun s _ => K.continuous_isingWeight s

theorem continuous_isingMoment (g t : V) : Continuous (fun J => K.isingMoment J g t) := by
  classical
  exact continuous_finsetSum _ fun s _ => (K.continuous_isingWeight s).const_mul _

theorem continuous_isingCorrelation (g t : V) : Continuous (fun J => K.isingCorrelation J g t) :=
  (K.continuous_isingMoment g t).div K.continuous_isingPartition
    (fun J => (K.isingPartition_pos J).ne')

open Classical in
theorem continuous_isingCorrelation_update (J : E → ℝ) (e : E) (g t : V) :
    Continuous (fun x => K.isingCorrelation (Function.update J e x) g t) := by
  classical
  apply (K.continuous_isingCorrelation g t).comp
  exact continuous_const.update e continuous_id

end FactorGraphDebate.Graph
