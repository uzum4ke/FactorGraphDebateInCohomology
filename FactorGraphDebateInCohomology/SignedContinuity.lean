module

public import FactorGraphDebateInCohomology.SignedWeights
public import Mathlib.Topology.Order.LeftRightNhds

/-! # Continuity of signed pinned sums, including zero-penalty faces -/

@[expose] public section

namespace FactorGraphDebate

open Filter Topology

theorem exists_positive_near_zero (F : ℝ → ℝ) (hF : ContinuousAt F 0) (h0 : 0 < F 0) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ 0 < F ε := by
  have he : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < F ε := hF (Ioi_mem_nhds h0)
  have he' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < F ε := he.filter_mono nhdsWithin_le_nhds
  have hi : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨ε, hε, hp⟩ := (hi.and he').exists
  exact ⟨ε, hε.1, hε.2, hp⟩

namespace Graph

variable {V E X : Type*} [Fintype V] [Fintype E] [TopologicalSpace X] (K : Graph V E)

theorem continuous_signedWeight (y : X → E → ℝ) (hy : ∀ e, Continuous (fun x => y x e))
    (α : E → Bit) (s : V → Bit) : Continuous (fun x => K.signedWeight (y x) α s) := by
  unfold signedWeight
  apply continuous_finsetProd
  intro e _
  unfold bitWeight
  split_ifs
  · exact continuous_const
  · exact hy e

theorem continuous_signedPinPartition (y : X → E → ℝ)
    (hy : ∀ e, Continuous (fun x => y x e)) (α : E → Bit) (g t : V) (i : Bit) :
    Continuous (fun x => K.signedPinPartition (y x) α g t i) := by
  classical
  unfold signedPinPartition
  apply continuous_finsetSum
  intro s _
  split_ifs
  · exact K.continuous_signedWeight y hy α s
  · exact continuous_const

end Graph
end FactorGraphDebate
