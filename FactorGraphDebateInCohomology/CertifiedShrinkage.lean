module

public import FactorGraphDebateInCohomology.PathBias
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Linarith

/-! # Rational bias approximations with certified strict signs -/

@[expose] public section

namespace FactorGraphDebate

/-- Soft thresholding, expressed with rational operations and comparisons. -/
def rationalShrink (q τ : ℚ) : ℚ :=
  if τ < q then q - τ else if q < -τ then q + τ else 0

theorem rationalShrink_certified (x : ℝ) (q τ : ℚ) (hτ : 0 < τ)
    (hclose : |(q : ℝ) - x| ≤ τ) :
    |(rationalShrink q τ : ℝ)| ≤ |x| ∧
      |(rationalShrink q τ : ℝ) - x| ≤ 2 * τ ∧
      (0 < rationalShrink q τ → 0 < x) ∧
      (rationalShrink q τ < 0 → x < 0) := by
  have hτR : (0 : ℝ) < τ := by exact_mod_cast hτ
  obtain ⟨hlo, hhi⟩ := abs_le.mp hclose
  unfold rationalShrink
  split_ifs with hp hn
  · have hpR : (τ : ℝ) < q := by exact_mod_cast hp
    have hx : 0 < x := by linarith
    have hs : (0 : ℝ) < q - τ := by linarith
    simp only [Rat.cast_sub]
    refine ⟨?_, ?_, fun _ => hx, ?_⟩
    · rw [abs_of_pos hs, abs_of_pos hx]
      linarith
    · apply abs_le.mpr
      constructor <;> linarith
    · intro h
      have h' : (q : ℝ) - τ < 0 := by exact_mod_cast h
      linarith
  · have hnR : (q : ℝ) < -τ := by exact_mod_cast hn
    have hx : x < 0 := by linarith
    have hs : (q : ℝ) + τ < 0 := by linarith
    simp only [Rat.cast_add]
    refine ⟨?_, ?_, ?_, fun _ => hx⟩
    · rw [abs_of_neg hs, abs_of_neg hx]
      linarith
    · apply abs_le.mpr
      constructor <;> linarith
    · intro h
      have h' : (0 : ℝ) < q + τ := by exact_mod_cast h
      linarith
  · have hpR : (q : ℝ) ≤ τ := by exact_mod_cast (le_of_not_gt hp)
    have hnR : -(τ : ℝ) ≤ q := by exact_mod_cast (le_of_not_gt hn)
    simp only [Rat.cast_zero, abs_zero, zero_sub, abs_neg, lt_self_iff_false,
      false_implies, and_true]
    exact ⟨abs_nonneg _, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- Certified rational biases yield positive rational comparison weights. -/
theorem rationalShrink_weight_pos (x : ℝ) (q τ : ℚ) (hτ : 0 < τ)
    (hclose : |(q : ℝ) - x| ≤ τ) (hx : |x| < 1) :
    0 < (1 - rationalShrink q τ) / (1 + rationalShrink q τ) := by
  have hb := (rationalShrink_certified x q τ hτ hclose).1.trans_lt hx
  have hbQ : |rationalShrink q τ| < 1 := by exact_mod_cast hb
  obtain ⟨hl, hr⟩ := abs_lt.mp hbQ
  exact div_pos (sub_pos.mpr hr) (by linarith)

end FactorGraphDebate
