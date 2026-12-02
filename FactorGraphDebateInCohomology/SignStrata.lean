module

public import FactorGraphDebateInCohomology.PreferredSigning

/-! # Strength coordinates on fixed sign and support strata -/

@[expose] public section

namespace FactorGraphDebate

noncomputable def stratumWeight (a : Bit) (ρ : ℝ) : ℝ := Real.exp (-spin a * ρ)

theorem stratumWeight_pos (a : Bit) (ρ : ℝ) : 0 < stratumWeight a ρ := Real.exp_pos _

theorem stratumWeight_preferred (a : Bit) (ρ : ℝ) (hρ : 0 < ρ) :
    preferredBit (stratumWeight a ρ) = a := by
  rcases bit_eq_zero_or_one a with rfl | rfl
  · have h : ¬1 < Real.exp (-ρ) := not_lt.mpr
      (Real.exp_le_one_iff.mpr (by linarith))
    simp only [stratumWeight, spin_zero, neg_mul, one_mul, preferredBit, ite_eq_right h]
  · have h : 1 < Real.exp ρ := Real.one_lt_exp_iff.mpr hρ
    simp only [stratumWeight, spin_one, neg_neg, one_mul, preferredBit, ite_eq_left h]

theorem stratumWeight_strength (a : Bit) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    strength (stratumWeight a ρ) = ρ := by
  rcases bit_eq_zero_or_one a with rfl | rfl <;>
    simp [strength, stratumWeight, Real.log_exp, abs_of_nonneg hρ]

theorem stratumWeight_penalty (a : Bit) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    penalty (stratumWeight a ρ) = Real.exp (-ρ) := by
  rw [penalty_eq_exp (stratumWeight_pos _ _), stratumWeight_strength a ρ hρ]

theorem stratumWeight_active (a : Bit) (ρ : ℝ) (hρ : 0 < ρ) :
    stratumWeight a ρ ≠ 1 := by
  have h := stratumWeight_strength a ρ hρ.le
  intro he
  rw [he, strength, Real.log_one, abs_zero] at h
  linarith

end FactorGraphDebate
