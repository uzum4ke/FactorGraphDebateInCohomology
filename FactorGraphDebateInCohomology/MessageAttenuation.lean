module

public import FactorGraphDebateInCohomology.LogBias
public import FactorGraphDebateInCohomology.PathBias
public import FactorGraphDebateInCohomology.PairCoordinates

/-! # The interaction bias in the original positive table entries -/

@[expose] public section

namespace FactorGraphDebate

theorem edgeBias_of_square_ratio {z u v : ℝ} (hz : 0 < z) (hu : 0 < u) (hv : 0 < v)
    (h : z ^ 2 * u = v) :
    Path.edgeBias z = (Real.sqrt u - Real.sqrt v) / (Real.sqrt u + Real.sqrt v) := by
  have hsq : (z * Real.sqrt u) ^ 2 = Real.sqrt v ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hu.le, Real.sq_sqrt hv.le, h]
  have he : z * Real.sqrt u = Real.sqrt v :=
    (sq_eq_sq₀ (mul_pos hz (Real.sqrt_pos.mpr hu)).le (Real.sqrt_nonneg v)).mp hsq
  unfold Path.edgeBias
  have h1 : 1 + z ≠ 0 := by linarith
  have h2 : Real.sqrt u + Real.sqrt v ≠ 0 := by positivity
  apply (div_eq_div_iff h1 h2).mpr
  nlinarith only [he]

theorem abs_edgeBias_eq_tanh (z : ℝ) (hz : 0 < z) :
    |Path.edgeBias z| = Real.tanh (|Real.log z| / 2) := by
  have ht := tanh_half_log z hz
  by_cases h : 1 ≤ z
  · rw [abs_of_nonneg (Real.log_nonneg h), ht]
    have hx : Path.edgeBias z ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hz])
    rw [abs_of_nonpos hx]
    unfold Path.edgeBias
    ring
  · have h' : z ≤ 1 := (lt_of_not_ge h).le
    rw [abs_of_nonpos (Real.log_nonpos hz.le h'), neg_div, Real.tanh_neg, ht]
    have hx : 0 ≤ Path.edgeBias z :=
      div_nonneg (by linarith) (by linarith [hz])
    rw [abs_of_nonneg hx]
    unfold Path.edgeBias
    ring

theorem contrast_eq_neg_log {z u v : ℝ} (hz : 0 < z) (hu : 0 < u) (hv : 0 < v)
    (h : z ^ 2 * u = v) : (1 / 2 : ℝ) * Real.log (u / v) = -Real.log z := by
  have hl := congrArg Real.log h
  rw [Real.log_mul (pow_ne_zero _ hz.ne') hu.ne', Real.log_pow] at hl
  rw [Real.log_div hu.ne' hv.ne']
  norm_num at hl
  linarith

namespace FactorModel

variable {V E : Type*} (M : FactorModel V E)

theorem interaction_square_ratio (e : E) :
    (M.pairCoordinates e).c ^ 2 * (M.pair e 0 0 * M.pair e 1 1) =
      M.pair e 0 1 * M.pair e 1 0 := by
  rw [M.pair_eq_comparisons e 0 1, M.pair_eq_comparisons e 1 0,
    M.pair_eq_comparisons e 1 1]
  simp only [PairCoordinates.table_zero_one, PairCoordinates.table_one_zero,
    PairCoordinates.table_one_one]
  ring

/-- The comparison-coordinate square roots cancel to the familiar signed
binary table attenuation formula. -/
theorem interaction_bias_sqrt (e : E) :
    Path.edgeBias (M.pairCoordinates e).c =
      (Real.sqrt (M.pair e 0 0 * M.pair e 1 1) - Real.sqrt (M.pair e 0 1 * M.pair e 1 0)) /
        (Real.sqrt (M.pair e 0 0 * M.pair e 1 1) + Real.sqrt (M.pair e 0 1 * M.pair e 1 0)) :=
  edgeBias_of_square_ratio (M.pairCoordinates e).c_pos
    (mul_pos (M.pair_pos e 0 0) (M.pair_pos e 1 1))
    (mul_pos (M.pair_pos e 0 1) (M.pair_pos e 1 0)) (M.interaction_square_ratio e)

theorem interaction_abs_bias (e : E) :
    |Path.edgeBias (M.pairCoordinates e).c| =
      Real.tanh (|(1 / 2 : ℝ) * Real.log
        ((M.pair e 0 0 * M.pair e 1 1) / (M.pair e 0 1 * M.pair e 1 0))| / 2) := by
  rw [contrast_eq_neg_log (M.pairCoordinates e).c_pos
    (mul_pos (M.pair_pos e 0 0) (M.pair_pos e 1 1))
    (mul_pos (M.pair_pos e 0 1) (M.pair_pos e 1 0)) (M.interaction_square_ratio e), abs_neg]
  exact abs_edgeBias_eq_tanh _ (M.pairCoordinates e).c_pos

end FactorModel
end FactorGraphDebate
