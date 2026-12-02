module

public import FactorGraphDebateInCohomology.HomogeneousFamily
public import FactorGraphDebateInCohomology.Comparison

/-!
# Every active comparison in the homogeneous witnesses prefers agreement
-/

@[expose] public section

namespace FactorGraphDebate.FactorModel

variable {V E : Type*} [Fintype V] [Fintype E] (M : FactorModel V E)

theorem IsHomogeneous.comparisonCoordinates {r ε : ℝ} (hm : M.IsHomogeneous r ε)
    (hε : 0 < ε) (e : E) :
    M.pairCoordinates e = ⟨1, 1, ε, zero_lt_one, zero_lt_one, hε⟩ := by
  apply M.pairCoordinates_unique
  intro i j
  rcases bit_eq_zero_or_one i with rfl | rfl <;>
    rcases bit_eq_zero_or_one j with rfl | rfl <;>
    norm_num [hm.pair, PairCoordinates.table, bitWeight]

theorem IsHomogeneous.comparison_le_one {r ε : ℝ} (hm : M.IsHomogeneous r ε)
    (hr : 1 ≤ r) (hε : 0 < ε) (hε1 : ε ≤ 1) (e : ComparisonEdge V E) :
    M.comparisonWeight e ≤ 1 := by
  cases e with
  | unary v =>
      change M.unary v 1 / M.unary v 0 ≤ 1
      simp only [hm.unary, one_ne_zero, ite_false, ite_true]
      exact (div_le_one (by linarith)).2 hr
  | leftField e => simp only [comparisonWeight, hm.comparisonCoordinates M hε e]; exact le_refl _
  | rightField e => simp only [comparisonWeight, hm.comparisonCoordinates M hε e]; exact le_refl _
  | interaction e => simpa only [comparisonWeight, hm.comparisonCoordinates M hε e] using hε1

theorem hardModel_active_agreement (H : ℝ) (hH : 0 < H) (e : ComparisonEdge V E)
    (he : (M.hardModel H).comparisonWeight e ≠ 1) :
    (M.hardModel H).comparisonWeight e < 1 := by
  have hp := M.hardModel_strict_parameters H hH
  have hle := (M.hardModel_isHomogeneous H).comparison_le_one (M.hardModel H)
    hp.1.le hp.2.1 hp.2.2.le e
  exact lt_of_le_of_ne hle he

end FactorGraphDebate.FactorModel
