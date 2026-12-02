module

public import FactorGraphDebateInCohomology.MessageAttenuation
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.LinearCombination

/-! # The optimal binary message contraction in log odds -/

@[expose] public section

namespace FactorGraphDebate

noncomputable def messageCoefficient (a b c d : ℝ) : ℝ :=
  |Real.sqrt (a * d) - Real.sqrt (b * c)| / (Real.sqrt (a * d) + Real.sqrt (b * c))

noncomputable def messageLog (a b c d h : ℝ) : ℝ :=
  Real.log (a * Real.exp h + b) - Real.log (c * Real.exp h + d)

theorem messageLog_hasDerivAt (a b c d h : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) :
    HasDerivAt (messageLog a b c d)
      (Real.exp h * (a * d - b * c) /
        ((a * Real.exp h + b) * (c * Real.exp h + d))) h := by
  have hN : 0 < a * Real.exp h + b := by positivity
  have hD : 0 < c * Real.exp h + d := by positivity
  have hN' := (((Real.hasDerivAt_exp h).const_mul a).add_const b).log hN.ne'
  have h' := (((Real.hasDerivAt_exp h).const_mul c).add_const d).log hD.ne'
  convert hN'.sub h' using 1
  · rfl
  · field_simp
    <;> ring

theorem message_denominator_identity (a b c d r : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) :
    (a * r + b) * (c * r + d) -
      r * (Real.sqrt (a * d) + Real.sqrt (b * c)) ^ 2 =
        (Real.sqrt (a * c) * r - Real.sqrt (b * d)) ^ 2 := by
  have hroot : Real.sqrt (a * c) * Real.sqrt (b * d) =
      Real.sqrt (a * d) * Real.sqrt (b * c) := by
    rw [← Real.sqrt_mul (mul_pos ha hc).le, ← Real.sqrt_mul (mul_pos ha hd).le]
    congr 1
    ring
  have h1 := Real.sq_sqrt (mul_pos ha hd).le
  have h2 := Real.sq_sqrt (mul_pos hb hc).le
  have h3 := Real.sq_sqrt (mul_pos ha hc).le
  have h4 := Real.sq_sqrt (mul_pos hb hd).le
  linear_combination -r ^ 2 * h3 - h4 - r * h1 - r * h2 + 2 * r * hroot

theorem message_derivative_bound (a b c d r : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (hr : 0 < r) :
    |r * (a * d - b * c) / ((a * r + b) * (c * r + d))| ≤ messageCoefficient a b c d := by
  have hden : 0 < (a * r + b) * (c * r + d) := by positivity
  have hsum : 0 < Real.sqrt (a * d) + Real.sqrt (b * c) := by positivity
  have hsq := sq_nonneg (Real.sqrt (a * c) * r - Real.sqrt (b * d))
  rw [← message_denominator_identity a b c d r ha hb hc hd] at hsq
  have hprod : |a * d - b * c| =
      |Real.sqrt (a * d) - Real.sqrt (b * c)| *
        (Real.sqrt (a * d) + Real.sqrt (b * c)) := by
    rw [← abs_of_pos hsum, ← abs_mul]
    congr 1
    nlinarith [Real.sq_sqrt (mul_pos ha hd).le, Real.sq_sqrt (mul_pos hb hc).le]
  rw [abs_div, abs_mul, abs_of_pos hr, abs_of_pos hden, messageCoefficient]
  apply (div_le_div_iff₀ hden hsum).mpr
  rw [hprod]
  have h := mul_nonneg (abs_nonneg (Real.sqrt (a * d) - Real.sqrt (b * c))) hsq
  nlinarith only [h]

theorem messageLog_lipschitz (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) :
    LipschitzWith ⟨messageCoefficient a b c d, div_nonneg (abs_nonneg _) (by positivity)⟩
      (messageLog a b c d) := by
  apply lipschitzWith_of_nnNorm_deriv_le
    (fun h => (messageLog_hasDerivAt a b c d h ha hb hc hd).differentiableAt)
  intro h
  change ‖deriv (messageLog a b c d) h‖ ≤ messageCoefficient a b c d
  rw [(messageLog_hasDerivAt a b c d h ha hb hc hd).deriv, Real.norm_eq_abs]
  exact message_derivative_bound a b c d (Real.exp h) ha hb hc hd (Real.exp_pos _)

theorem message_derivative_attains (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) :
    let r := Real.sqrt (b * d) / Real.sqrt (a * c)
    |r * (a * d - b * c) / ((a * r + b) * (c * r + d))| = messageCoefficient a b c d := by
  let r := Real.sqrt (b * d) / Real.sqrt (a * c)
  have hr : 0 < r := by dsimp [r]; positivity
  have hden : 0 < (a * r + b) * (c * r + d) := by positivity
  have hsum : 0 < Real.sqrt (a * d) + Real.sqrt (b * c) := by positivity
  have hzero : Real.sqrt (a * c) * r - Real.sqrt (b * d) = 0 := by
    dsimp only [r]
    rw [mul_div_cancel₀ _ (by positivity : Real.sqrt (a * c) ≠ 0), sub_self]
  have he := message_denominator_identity a b c d r ha hb hc hd
  rw [hzero, zero_pow (by decide : 2 ≠ 0)] at he
  have hdene : (a * r + b) * (c * r + d) =
      r * (Real.sqrt (a * d) + Real.sqrt (b * c)) ^ 2 := sub_eq_zero.mp he
  have hprod : |a * d - b * c| =
      |Real.sqrt (a * d) - Real.sqrt (b * c)| *
        (Real.sqrt (a * d) + Real.sqrt (b * c)) := by
    rw [← abs_of_pos hsum, ← abs_mul]
    congr 1
    nlinarith [Real.sq_sqrt (mul_pos ha hd).le, Real.sq_sqrt (mul_pos hb hc).le]
  change |r * (a * d - b * c) / ((a * r + b) * (c * r + d))| = _
  rw [abs_div, abs_mul, abs_of_pos hr, abs_of_pos hden, hdene, hprod, messageCoefficient]
  field_simp
  <;> ring

/-- No smaller global log-message Lipschitz constant is possible: the
coefficient is attained by a derivative at a positive input odds. -/
theorem messageLog_optimal (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (C : NNReal) (hC : LipschitzWith C (messageLog a b c d)) :
    messageCoefficient a b c d ≤ C := by
  let r := Real.sqrt (b * d) / Real.sqrt (a * c)
  have hr : 0 < r := by dsimp [r]; positivity
  have h := norm_deriv_le_of_lipschitz (x₀ := Real.log r) hC
  rw [(messageLog_hasDerivAt a b c d (Real.log r) ha hb hc hd).deriv,
    Real.norm_eq_abs, Real.exp_log hr] at h
  rw [message_derivative_attains a b c d ha hb hc hd] at h
  exact h

end FactorGraphDebate
