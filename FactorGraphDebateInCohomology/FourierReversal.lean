module

public import FactorGraphDebateInCohomology.FourierSubsets

/-! # Fixed-weight verdict reversals are exactly Fourier numerator reversals -/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E : Type*} [Fintype V] [Fintype E] (K : Graph V E)

noncomputable def fourierNumerator (z : E → ℝ) (g t : V) : ℝ :=
  K.subsetCoefficient (fun e => Path.edgeBias (z e)) (K.pinCharacter g t)

theorem fourierNumerator_pos_iff (z : E → ℝ) (hz : ∀ e, 0 < z e)
    (g t : V) (hgt : g ≠ t) :
    0 < K.fourierNumerator z g t ↔ 0 < Real.log (K.pinOdds z g t) := by
  have hD := K.subset_fourier_denominator_pos z hz
  have hO : 0 < K.pinOdds z g t :=
    div_pos (K.pinPartition_pos z hz g t hgt 0) (K.pinPartition_pos z hz g t hgt 1)
  have h := K.pinBias_fourier_subsets z hz g t
  rw [K.pinBias_eq_odds z hz g t hgt] at h
  rw [Real.log_pos_iff hO.le]
  change 0 < K.subsetCoefficient (fun e => Path.edgeBias (z e)) (K.pinCharacter g t) ↔ _
  have h1 : 0 < K.subsetCoefficient (fun e => Path.edgeBias (z e)) (K.pinCharacter g t) ↔
      0 < K.subsetCoefficient (fun e => Path.edgeBias (z e)) (K.pinCharacter g t) /
        K.subsetCoefficient (fun e => Path.edgeBias (z e)) 0 := by
    rw [lt_div_iff₀ hD, zero_mul]
  rw [h1, ← h, lt_div_iff₀ (by linarith : 0 < K.pinOdds z g t + 1), zero_mul, sub_pos]

theorem fourierNumerator_neg_iff (z : E → ℝ) (hz : ∀ e, 0 < z e)
    (g t : V) (hgt : g ≠ t) :
    K.fourierNumerator z g t < 0 ↔ Real.log (K.pinOdds z g t) < 0 := by
  have hD := K.subset_fourier_denominator_pos z hz
  have hO : 0 < K.pinOdds z g t :=
    div_pos (K.pinPartition_pos z hz g t hgt 0) (K.pinPartition_pos z hz g t hgt 1)
  have h := K.pinBias_fourier_subsets z hz g t
  rw [K.pinBias_eq_odds z hz g t hgt] at h
  rw [Real.log_neg_iff hO]
  change K.subsetCoefficient (fun e => Path.edgeBias (z e)) (K.pinCharacter g t) < 0 ↔ _
  have h1 : K.subsetCoefficient (fun e => Path.edgeBias (z e)) (K.pinCharacter g t) < 0 ↔
      K.subsetCoefficient (fun e => Path.edgeBias (z e)) (K.pinCharacter g t) /
        K.subsetCoefficient (fun e => Path.edgeBias (z e)) 0 < 0 := by
    rw [div_lt_iff₀ hD, zero_mul]
  rw [h1, ← h, div_lt_iff₀ (by linarith : 0 < K.pinOdds z g t + 1), zero_mul, sub_neg]

/-- The denominator has already been proved positive, so a strict verdict
reversal is detected by the signs of the two odd-boundary numerators. -/
theorem fixed_weight_reversal_iff (z w : E → ℝ) (hz : ∀ e, 0 < z e)
    (hw : ∀ e, 0 < w e) (g t : V) (hgt : g ≠ t) :
    Real.log (K.pinOdds z g t) * Real.log (K.pinOdds w g t) < 0 ↔
      K.fourierNumerator z g t * K.fourierNumerator w g t < 0 := by
  rw [mul_neg_iff, mul_neg_iff]
  rw [K.fourierNumerator_pos_iff z hz g t hgt, K.fourierNumerator_neg_iff z hz g t hgt,
    K.fourierNumerator_pos_iff w hw g t hgt, K.fourierNumerator_neg_iff w hw g t hgt]

end FactorGraphDebate.Graph
