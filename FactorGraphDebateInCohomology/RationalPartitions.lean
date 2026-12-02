module

public import FactorGraphDebateInCohomology.SignedWeights
public import FactorGraphDebateInCohomology.RationalOnPositive

/-! # Rational dependence of finite pinned partition sums -/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E : Type*} [Fintype V] [Fintype E] (K : Graph V E)

theorem signedWeight_rational (y : ℝ → E → ℝ)
    (hy : ∀ e, IsRationalOnPositive (fun R => y R e)) (α : E → Bit) (s : V → Bit) :
    IsRationalOnPositive (fun R => K.signedWeight (y R) α s) := by
  unfold signedWeight
  apply IsRationalOnPositive.finset_prod
  intro e _
  unfold bitWeight
  split_ifs
  · simpa only [Rat.cast_one] using IsRationalOnPositive.const 1
  · exact hy e

theorem signedPinPartition_rational (y : ℝ → E → ℝ)
    (hy : ∀ e, IsRationalOnPositive (fun R => y R e)) (α : E → Bit) (g t : V) (i : Bit) :
    IsRationalOnPositive (fun R => K.signedPinPartition (y R) α g t i) := by
  classical
  unfold signedPinPartition
  apply IsRationalOnPositive.finset_sum
  intro s _
  split_ifs
  · exact K.signedWeight_rational y hy α s
  · simpa only [Rat.cast_zero] using IsRationalOnPositive.const 0

end FactorGraphDebate.Graph
