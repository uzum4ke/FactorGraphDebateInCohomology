module

public import FactorGraphDebateInCohomology.TaggedBalance

/-! # Original comparison weights and normalized tagged signed penalties agree -/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E C : Type*} [Fintype V] [Fintype E] (K : Graph V E)

noncomputable def taggedScale (_K : Graph V E) (z : E → ℝ)
    (tag : E → Finset C) (S : Finset C) : ℝ := by
  classical
  exact ∏ e, if tag e ⊆ S then max 1 (z e) else 1

theorem taggedScale_pos (z : E → ℝ) (tag : E → Finset C) (S : Finset C) :
    0 < K.taggedScale z tag S := by
  classical
  apply Finset.prod_pos
  intro e _
  split_ifs
  · exact lt_max_of_lt_left zero_lt_one
  · exact zero_lt_one

open Classical in
theorem tagged_preferred_factor (z : E → ℝ) (hz : ∀ e, 0 < z e)
    (tag : E → Finset C) (S : Finset C) (e : E) (b : Bit) :
    bitWeight (neutralize (fun f => tag f ⊆ S) z e) b =
      (if tag e ⊆ S then max 1 (z e) else 1) *
        bitWeight (Real.exp (-2 * taggedCoupling (fun f => strength (z f)) tag S e))
          (b + preferredBit (z e)) := by
  classical
  by_cases he : tag e ⊆ S
  · rw [neutralize, ite_eq_left he, ite_eq_left he, taggedCoupling, ite_eq_left he,
      bitWeight_preferred (hz e)]
    have hexp : Real.exp (-2 * (strength (z e) / 2)) = penalty (z e) := by
      rw [penalty_eq_exp (hz e)]
      congr 1
      ring
    rw [hexp]
  · simp only [neutralize, ite_eq_right he, taggedCoupling, mul_zero, Real.exp_zero, one_mul]
    unfold bitWeight
    split_ifs <;> rfl

theorem spinWeight_tagged_preferred (z : E → ℝ) (hz : ∀ e, 0 < z e)
    (tag : E → Finset C) (S : Finset C) (s : V → Bit) :
    K.spinWeight (neutralize (fun e => tag e ⊆ S) z) s = K.taggedScale z tag S *
      K.signedWeight (fun e => Real.exp (-2 * taggedCoupling (fun f => strength (z f)) tag S e))
        (fun e => preferredBit (z e)) s := by
  classical
  unfold spinWeight edgeWeight signedWeight taggedScale
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e _
  exact tagged_preferred_factor z hz tag S e _

theorem pinOdds_tagged_preferred (z : E → ℝ) (hz : ∀ e, 0 < z e)
    (tag : E → Finset C) (S : Finset C) (g t : V) :
    K.pinOdds (neutralize (fun e => tag e ⊆ S) z) g t =
      K.signedOdds
        (fun e => Real.exp (-2 * taggedCoupling (fun f => strength (z f)) tag S e))
        (fun e => preferredBit (z e)) g t := by
  classical
  have h (i : Bit) : K.pinPartition (neutralize (fun e => tag e ⊆ S) z) g t i =
      K.taggedScale z tag S * K.signedPinPartition
        (fun e => Real.exp (-2 * taggedCoupling (fun f => strength (z f)) tag S e))
        (fun e => preferredBit (z e)) g t i := by
    unfold pinPartition signedPinPartition
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    split_ifs
    · exact K.spinWeight_tagged_preferred z hz tag S s
    · exact (mul_zero _).symm
  rw [pinOdds, h, h, signedOdds]
  exact mul_div_mul_left _ _ (K.taggedScale_pos z tag S).ne'

end FactorGraphDebate.Graph
