module

public import FactorGraphDebateInCohomology.SpinWeights
public import FactorGraphDebateInCohomology.Characters
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Free-spin moments and pinned odds
-/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E : Type*} [Fintype V] [Fintype E] (K : Graph V E)

noncomputable def fullPartition (z : E → ℝ) : ℝ := by
  classical
  exact ∑ s : V → Bit, K.spinWeight z s

noncomputable def fullPinMoment (z : E → ℝ) (g t : V) : ℝ := by
  classical
  exact ∑ s : V → Bit, spin (s g + s t) * K.spinWeight z s

open Classical in
theorem odd_spin_sum (z : E → ℝ) (v : V) :
    (∑ s : V → Bit, spin (s v) * K.spinWeight z s) = 0 := by
  classical
  let : DecidableEq V := Classical.decEq _
  let u : V → Bit := fun _ => 1
  have hterm (s : V → Bit) :
      spin (((Equiv.addRight u) s) v) * K.spinWeight z ((Equiv.addRight u) s) =
        -(spin (s v) * K.spinWeight z s) := by
    have h : (Equiv.addRight u) s = fun v => s v + 1 := rfl
    rw [h, K.spinWeight_add_constant]
    simp [spin_add]
  have h : (∑ s : V → Bit, spin (s v) * K.spinWeight z s) =
      -(∑ s : V → Bit, spin (s v) * K.spinWeight z s) := by
    calc
      _ = ∑ s : V → Bit,
          spin (((Equiv.addRight u) s) v) * K.spinWeight z ((Equiv.addRight u) s) :=
        (Equiv.sum_comp (Equiv.addRight u) _).symm
      _ = _ := by simp only [hterm, Finset.sum_neg_distrib]
  linarith

theorem fullPartition_eq_pins (z : E → ℝ) (g t : V) :
    K.fullPartition z = 2 * (K.pinPartition z g t 0 + K.pinPartition z g t 1) := by
  classical
  unfold fullPartition pinPartition
  have hterm (s : V → Bit) :
      2 * ((if s g = 0 ∧ s t = 0 then K.spinWeight z s else 0) +
        (if s g = 0 ∧ s t = 1 then K.spinWeight z s else 0)) =
      K.spinWeight z s + spin (s g) * K.spinWeight z s := by
    rcases bit_eq_zero_or_one (s g) with hg | hg <;>
      rcases bit_eq_zero_or_one (s t) with ht | ht <;> simp [hg, ht] <;> ring
  symm
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, K.odd_spin_sum, add_zero]

theorem fullPinMoment_eq_pins (z : E → ℝ) (g t : V) :
    K.fullPinMoment z g t = 2 * (K.pinPartition z g t 0 - K.pinPartition z g t 1) := by
  classical
  unfold fullPinMoment pinPartition
  have hterm (s : V → Bit) :
      2 * ((if s g = 0 ∧ s t = 0 then K.spinWeight z s else 0) -
        (if s g = 0 ∧ s t = 1 then K.spinWeight z s else 0)) =
      spin (s g + s t) * K.spinWeight z s + spin (s t) * K.spinWeight z s := by
    rcases bit_eq_zero_or_one (s g) with hg | hg <;>
      rcases bit_eq_zero_or_one (s t) with ht | ht <;>
      simp only [hg, ht, spin_add, spin_zero, spin_one] <;> norm_num <;> ring
  symm
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, K.odd_spin_sum, add_zero]

noncomputable def pinBias (z : E → ℝ) (g t : V) : ℝ :=
  (K.pinPartition z g t 0 - K.pinPartition z g t 1) /
    (K.pinPartition z g t 0 + K.pinPartition z g t 1)

theorem pinBias_eq_free_moment (z : E → ℝ) (g t : V) :
    K.pinBias z g t = K.fullPinMoment z g t / K.fullPartition z := by
  rw [K.fullPinMoment_eq_pins, K.fullPartition_eq_pins, pinBias]
  symm
  exact mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)

theorem pinBias_eq_odds (z : E → ℝ) (hz : ∀ e, 0 < z e) (g t : V) (hgt : g ≠ t) :
    K.pinBias z g t = (K.pinOdds z g t - 1) / (K.pinOdds z g t + 1) := by
  have h0 := K.pinPartition_pos z hz g t hgt 0
  have h1 := K.pinPartition_pos z hz g t hgt 1
  unfold pinBias pinOdds
  field_simp

end FactorGraphDebate.Graph
