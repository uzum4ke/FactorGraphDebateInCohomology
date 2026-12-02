module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # A quantitative derivative estimate for an affine partition ratio -/

@[expose] public section

namespace FactorGraphDebate

theorem affineCorrelation_hasDerivAt (U0 U1 Z0 Z1 j : ℝ)
    (hd : Z0 + (Real.exp (2 * j) - 1) * Z1 ≠ 0) :
    HasDerivAt
      (fun x => (U0 + (Real.exp (2 * x) - 1) * U1) /
        (Z0 + (Real.exp (2 * x) - 1) * Z1))
      (2 * Real.exp (2 * j) * (U1 * Z0 - U0 * Z1) /
        (Z0 + (Real.exp (2 * j) - 1) * Z1) ^ 2) j := by
  have hx := (((hasDerivAt_id j).const_mul 2).exp).sub_const 1
  convert ((hx.mul_const U1).const_add U0).div ((hx.mul_const Z1).const_add Z0) hd using 1
  · funext x
    rfl
  · dsimp only [id_eq]
    ring

theorem affineCorrelation_derivative_lower (U0 U1 Z0 Z1 q μ : ℝ)
    (hZ : 0 < Z0) (hZ1 : 0 ≤ Z1) (hZle : Z1 ≤ Z0) (hq : 1 ≤ q) (hμ : 0 ≤ μ)
    (hgap : Z0 * μ / 2 ≤ U1 * Z0 - U0 * Z1) :
    μ / (Z0 * q) ≤ 2 * q * (U1 * Z0 - U0 * Z1) / (Z0 + (q - 1) * Z1) ^ 2 := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hd : 0 < Z0 + (q - 1) * Z1 :=
    add_pos_of_pos_of_nonneg hZ (mul_nonneg (sub_nonneg.mpr hq) hZ1)
  have hdu : Z0 + (q - 1) * Z1 ≤ Z0 * q := by
    have h := mul_le_mul_of_nonneg_left hZle (sub_nonneg.mpr hq)
    nlinarith
  have hdsq : (Z0 + (q - 1) * Z1) ^ 2 ≤ (Z0 * q) ^ 2 :=
    pow_le_pow_left₀ hd.le hdu 2
  have hnum : q * Z0 * μ ≤ 2 * q * (U1 * Z0 - U0 * Z1) := by
    have h := mul_le_mul_of_nonneg_left hgap (by positivity : 0 ≤ 2 * q)
    nlinarith only [h]
  calc
    μ / (Z0 * q) = (q * Z0 * μ) / (Z0 * q) ^ 2 := by
      field_simp [ne_of_gt hZ, ne_of_gt hq0]
      <;> ring
    _ ≤ (q * Z0 * μ) / (Z0 + (q - 1) * Z1) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hdsq
    _ ≤ _ := div_le_div_of_nonneg_right hnum (sq_nonneg _)

end FactorGraphDebate
