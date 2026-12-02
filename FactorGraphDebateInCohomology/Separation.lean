module

public import FactorGraphDebateInCohomology.TheoremC

/-!
# Simultaneous separation of all incomplete transcripts
-/

@[expose] public section

namespace FactorGraphDebate.FactorModel

variable {V E : Type*} [Fintype V] [Fintype E] (M : FactorModel V E)

@[reducible] noncomputable def separatingModel (A : ℝ) : FactorModel V E :=
  (M.hardModel (A + 1)).shiftField
    (Real.exp (-(2 * (M.componentSize : ℝ) - 1) * (A + 1))) (Real.exp_pos _)

theorem separatingModel_full (A : ℝ) (hA : 0 < A) :
    A < (M.separatingModel A).logOdds := by
  have hf := (abs_le.mp (M.hardModel_full_estimate (A + 1) (by linarith))).1
  have hd := log_three_halves_lt_one
  unfold separatingModel
  rw [shiftField_logOdds, Real.log_exp]
  nlinarith

theorem separatingModel_incomplete (A : ℝ) (hA : 0 < A) (S : M.Transcript)
    (hS : ¬ M.targetComponent ⊆ S.val) :
    (M.separatingModel A).transcriptLogOdds S < -A := by
  let H := A + 1
  let B := M.hardModel H
  have hr : 1 ≤ Real.exp (2 * H) := Real.one_le_exp_iff.mpr (by dsimp [H]; linarith)
  have hg := (M.hardModel_isHomogeneous H).incomplete_log_upper B hr S hS
  rw [M.hardModel_componentSize] at hg
  rw [Real.log_exp] at hg
  have hn : ((M.componentSize - 1 : ℕ) : ℝ) = (M.componentSize : ℝ) - 1 := by
    rw [Nat.cast_sub (by have := M.componentSize_pos; omega), Nat.cast_one]
  rw [hn] at hg
  have hd := log_three_halves_lt_one
  unfold separatingModel
  rw [shiftField_transcriptLogOdds, Real.log_exp]
  dsimp [H, B] at hg
  nlinarith

end FactorGraphDebate.FactorModel
