module

public import FactorGraphDebateInCohomology.RationalOnPositive
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # Rational target penalties and a certified interior perturbation radius -/

@[expose] public section

namespace FactorGraphDebate

noncomputable def targetPenalty (R : ℝ) : ℝ := R / (2 * (1 + R))

noncomputable def perturbationRadius (n m : ℕ) (R : ℝ) : ℝ :=
  targetPenalty R / (2 * ((n : ℝ) + 1) * ((m : ℝ) + 1) * (1 + R))

theorem targetPenalty_bounds (R : ℝ) (hR : 0 < R) :
    0 < targetPenalty R ∧ targetPenalty R < 1 ∧ 2 * targetPenalty R ≤ R := by
  have hd : 0 < 2 * (1 + R) := by positivity
  have hp : 0 < targetPenalty R := div_pos hR hd
  refine ⟨hp, (div_lt_one hd).mpr (by linarith), ?_⟩
  have he : targetPenalty R * (2 * (1 + R)) = R := div_mul_cancel₀ _ hd.ne'
  nlinarith [mul_pos hp hR]

theorem perturbationRadius_bounds (n m : ℕ) (R : ℝ) (hR : 0 < R) :
    0 < perturbationRadius n m R ∧ perturbationRadius n m R < 1 ∧
      (n : ℝ) * (m : ℝ) * (1 + R) * perturbationRadius n m R < targetPenalty R / 2 := by
  obtain ⟨hδ, hδ1, _⟩ := targetPenalty_bounds R hR
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  let A : ℝ := ((n : ℝ) + 1) * ((m : ℝ) + 1)
  have hA : 1 ≤ A := by dsimp [A]; nlinarith [mul_nonneg hn hm]
  let D : ℝ := 2 * ((n : ℝ) + 1) * ((m : ℝ) + 1) * (1 + R)
  have hD : 2 ≤ D := by
    have hh := mul_le_mul hA (show 1 ≤ 1 + R by linarith)
      zero_le_one (le_trans zero_le_one hA)
    dsimp only [D, A] at *
    nlinarith
  have hDp : 0 < D := by linarith
  have hε : 0 < perturbationRadius n m R := div_pos hδ hDp
  have hεD : perturbationRadius n m R * D = targetPenalty R := div_mul_cancel₀ _ hDp.ne'
  have hε1 : perturbationRadius n m R < 1 := by
    nlinarith [mul_le_mul_of_nonneg_left hD hε.le]
  have hnm : (n : ℝ) * (m : ℝ) < A := by dsimp only [A]; nlinarith
  have hC : 2 * ((n : ℝ) * (m : ℝ) * (1 + R)) < D := by
    have hh := mul_lt_mul_of_pos_right hnm (show 0 < 1 + R by linarith)
    dsimp only [D, A] at *
    nlinarith
  refine ⟨hε, hε1, ?_⟩
  nlinarith [mul_lt_mul_of_pos_right hC hε]

theorem targetPenalty_rational : IsRationalOnPositive targetPenalty := by
  have h := IsRationalOnPositive.id.div
    ((IsRationalOnPositive.const 2).mul
      ((IsRationalOnPositive.const 1).add IsRationalOnPositive.id))
    (fun R hR => by
      norm_num only [Rat.cast_ofNat, Rat.cast_one]
      positivity)
  change IsRationalOnPositive (fun R : ℝ => R / (2 * (1 + R)))
  simpa only [Rat.cast_ofNat, Rat.cast_one] using h

theorem perturbationRadius_rational (n m : ℕ) :
    IsRationalOnPositive (perturbationRadius n m) := by
  have hc : IsRationalOnPositive
      (fun R : ℝ => 2 * ((n : ℝ) + 1) * ((m : ℝ) + 1) * (1 + R)) := by
    simpa only [Rat.cast_mul, Rat.cast_add, Rat.cast_natCast, Rat.cast_ofNat,
      Rat.cast_one] using
      (IsRationalOnPositive.const (2 * ((n : ℚ) + 1) * ((m : ℚ) + 1))).mul
        ((IsRationalOnPositive.const 1).add IsRationalOnPositive.id)
  exact targetPenalty_rational.div hc (fun R hR => by positivity)

end FactorGraphDebate
