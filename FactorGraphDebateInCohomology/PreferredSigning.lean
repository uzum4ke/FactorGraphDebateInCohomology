module

public import FactorGraphDebateInCohomology.SignedWeights
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Preferred differences, strengths, and normalized penalties -/

@[expose] public section

namespace FactorGraphDebate

noncomputable def preferredBit (z : ℝ) : Bit := if 1 < z then 1 else 0

noncomputable def penalty (z : ℝ) : ℝ := if 1 < z then z⁻¹ else z

noncomputable def strength (z : ℝ) : ℝ := |Real.log z|

theorem penalty_pos {z : ℝ} (hz : 0 < z) : 0 < penalty z := by
  unfold penalty
  split_ifs <;> positivity

theorem penalty_le_one {z : ℝ} (hz : 0 < z) : penalty z ≤ 1 := by
  unfold penalty
  split_ifs with h
  · exact (inv_le_one₀ hz).mpr h.le
  · exact le_of_not_gt h

theorem penalty_eq_exp {z : ℝ} (hz : 0 < z) :
    penalty z = Real.exp (-strength z) := by
  unfold penalty strength
  split_ifs with h
  · rw [abs_of_nonneg (Real.log_nonneg h.le), Real.exp_neg, Real.exp_log hz]
  · rw [abs_of_nonpos (Real.log_nonpos hz.le (le_of_not_gt h)), neg_neg, Real.exp_log hz]

theorem strength_nonneg (z : ℝ) : 0 ≤ strength z := abs_nonneg _

theorem strength_pos_iff {z : ℝ} (hz : 0 < z) : 0 < strength z ↔ z ≠ 1 := by
  rw [strength, abs_pos]
  rw [Real.log_ne_zero]
  simp [ne_of_gt hz, show z ≠ -1 by linarith]

theorem penalty_lt_one_iff {z : ℝ} (hz : 0 < z) : penalty z < 1 ↔ z ≠ 1 := by
  rw [penalty_eq_exp hz, Real.exp_lt_one_iff, neg_neg_iff_pos, strength_pos_iff hz]

theorem bitWeight_preferred {z : ℝ} (hz : 0 < z) (b : Bit) :
    bitWeight z b = max 1 z * bitWeight (penalty z) (b + preferredBit z) := by
  by_cases h : 1 < z
  · rw [preferredBit, penalty, ite_eq_left h, ite_eq_left h, max_eq_right h.le]
    rcases bit_eq_zero_or_one b with rfl | rfl
    · simp [ne_of_gt hz]
    · simp
  · rw [preferredBit, penalty, ite_eq_right h, ite_eq_right h,
      max_eq_left (le_of_not_gt h), add_zero, one_mul]

namespace Graph

variable {V E : Type*} [Fintype V] [Fintype E] (K : Graph V E)

theorem spinWeight_preferred (z : E → ℝ) (hz : ∀ e, 0 < z e) (s : V → Bit) :
    K.spinWeight z s = (∏ e, max 1 (z e)) *
      K.signedWeight (fun e => penalty (z e)) (fun e => preferredBit (z e)) s := by
  unfold spinWeight edgeWeight signedWeight
  simp_rw [bitWeight_preferred (hz _)]
  rw [Finset.prod_mul_distrib]

theorem pinPartition_preferred (z : E → ℝ) (hz : ∀ e, 0 < z e) (g t : V) (i : Bit) :
    K.pinPartition z g t i = (∏ e, max 1 (z e)) *
      K.signedPinPartition (fun e => penalty (z e)) (fun e => preferredBit (z e)) g t i := by
  classical
  unfold pinPartition signedPinPartition
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  split_ifs <;> simp only [K.spinWeight_preferred z hz, mul_zero]

/-- Preferred signing and strengths recover the original odds exactly. -/
theorem pinOdds_preferred (z : E → ℝ) (hz : ∀ e, 0 < z e) (g t : V) :
    K.pinOdds z g t =
      K.signedOdds (fun e => penalty (z e)) (fun e => preferredBit (z e)) g t := by
  rw [pinOdds, K.pinPartition_preferred z hz, K.pinPartition_preferred z hz, signedOdds]
  exact mul_div_mul_left _ _ (ne_of_gt (Finset.prod_pos fun e _ => lt_max_of_lt_left zero_lt_one))

end Graph
end FactorGraphDebate
