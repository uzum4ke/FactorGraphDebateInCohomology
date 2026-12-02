module

public import FactorGraphDebateInCohomology.HomogeneousBudget
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Sharp worst-case budget error

The unbounded case is stated by witnesses for every finite threshold, avoiding
any convention for a supremum of real numbers in the extended reals.
-/

@[expose] public section

namespace FactorGraphDebate.FactorModel

variable {V E : Type*} [Fintype V] [Fintype E] (M : FactorModel V E)

@[reducible] noncomputable def hardModel (H : ℝ) : FactorModel V E :=
  homogeneous M.graph M.target (Real.exp (2 * H))
    (agreementStrength M.componentSize (Real.exp (2 * H)))
    (Real.exp_pos _) (agreementStrength_pos _ _ (Real.exp_pos _))

@[simp] lemma hardModel_componentSize (H : ℝ) :
    (M.hardModel H).componentSize = M.componentSize := rfl

lemma hardModel_isHomogeneous (H : ℝ) :
    (M.hardModel H).IsHomogeneous (Real.exp (2 * H))
      (agreementStrength (M.hardModel H).componentSize (Real.exp (2 * H))) := by
  exact homogeneous_isHomogeneous _ _ _ _ _ _

lemma hardModel_full_estimate (H : ℝ) (hH : 0 ≤ H) :
    |(M.hardModel H).logOdds - 2 * H * (M.componentSize : ℝ)| ≤ Real.log (3 / 2) := by
  have hr : 1 ≤ Real.exp (2 * H) := Real.one_le_exp_iff.mpr (by linarith)
  have he := (M.hardModel_isHomogeneous H).full_log_estimate (M.hardModel H) hr
  simpa only [Real.log_exp, M.hardModel_componentSize, mul_comm] using he

lemma hardModel_game_upper (H : ℝ) (hH : 0 ≤ H) (h : ℕ)
    (hc : h < M.componentSize - 1) (hu : 2 * h < Fintype.card V - 1) :
    (M.hardModel H).optimalLogOdds h ≤
      2 * H * (M.componentSize - 1 : ℕ) + Real.log (3 / 2) := by
  have hr : 1 ≤ Real.exp (2 * H) := Real.one_le_exp_iff.mpr (by linarith)
  have he := (M.hardModel_isHomogeneous H).optimalLogOdds_upper (M.hardModel H) hr h hc hu
  simpa only [Real.log_exp, M.hardModel_componentSize, mul_comm] using he

/-- The quantitative lower bound used in the infinite-error half of Theorem C. -/
theorem hardModel_error_lower (H : ℝ) (hH : 0 ≤ H) (h : ℕ)
    (hc : h < M.componentSize - 1) (hu : 2 * h < Fintype.card V - 1) :
    2 * H - 2 * Real.log (3 / 2) ≤
      (M.hardModel H).logOdds - (M.hardModel H).optimalLogOdds h := by
  have hf := (abs_le.mp (M.hardModel_full_estimate H hH)).1
  have hg := M.hardModel_game_upper H hH h hc hu
  have hn : ((M.componentSize - 1 : ℕ) : ℝ) = (M.componentSize : ℝ) - 1 := by
    rw [Nat.cast_sub (by have := M.componentSize_pos; omega), Nat.cast_one]
  rw [hn] at hg
  nlinarith

/-- Homogeneous positive tables alone make the error exceed every threshold. -/
theorem unbounded_homogeneous_error (h : ℕ)
    (hc : h < M.componentSize - 1) (hu : 2 * h < Fintype.card V - 1)
    (A : ℝ) (hA : 0 < A) :
    ∃ H : ℝ, 0 < H ∧
      A < |(M.hardModel H).optimalLogOdds h - (M.hardModel H).logOdds| := by
  let H := A + Real.log (3 / 2) + 1
  have hd : 0 ≤ Real.log (3 / 2) := Real.log_nonneg (by norm_num)
  have hH : 0 < H := by dsimp [H]; linarith
  refine ⟨H, hH, ?_⟩
  have he := M.hardModel_error_lower H hH.le h hc hu
  have hab := neg_le_abs ((M.hardModel H).optimalLogOdds h - (M.hardModel H).logOdds)
  dsimp [H] at he
  linarith

lemma log_three_halves_lt_one : Real.log (3 / 2) < 1 := by
  have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num)
  linarith

/-- A target-field shift puts the full and optimal verdicts on opposite sides of zero. -/
theorem opposite_verdicts (h : ℕ)
    (hc : h < M.componentSize - 1) (hu : 2 * h < Fintype.card V - 1)
    (A : ℝ) (hA : 0 < A) :
    ∃ N : FactorModel V E, N.graph = M.graph ∧ N.target = M.target ∧
      A < N.logOdds ∧ N.optimalLogOdds h < -A ∧
      ∀ e i j, N.pair e i j = (M.hardModel (A + 1)).pair e i j := by
  let H := A + 1
  let x := -(2 * (M.componentSize : ℝ) - 1) * H
  let B := M.hardModel H
  let N := B.shiftField (Real.exp x) (Real.exp_pos x)
  refine ⟨N, rfl, rfl, ?_, ?_, fun _ _ _ => rfl⟩
  · have hf := (abs_le.mp (M.hardModel_full_estimate H (by dsimp [H]; linarith))).1
    have hd := log_three_halves_lt_one
    change A < (B.shiftField (Real.exp x) (Real.exp_pos x)).logOdds
    rw [B.shiftField_logOdds, Real.log_exp]
    dsimp [x, H, B] at *
    nlinarith
  · have hg := M.hardModel_game_upper H (by dsimp [H]; linarith) h hc hu
    have hd := log_three_halves_lt_one
    have hn : ((M.componentSize - 1 : ℕ) : ℝ) = (M.componentSize : ℝ) - 1 := by
      rw [Nat.cast_sub (by have := M.componentSize_pos; omega), Nat.cast_one]
    rw [hn] at hg
    change (B.shiftField (Real.exp x) (Real.exp_pos x)).optimalLogOdds h < -A
    rw [B.shiftField_optimalLogOdds, Real.log_exp]
    dsimp [x, H, B] at *
    nlinarith

end FactorGraphDebate.FactorModel
