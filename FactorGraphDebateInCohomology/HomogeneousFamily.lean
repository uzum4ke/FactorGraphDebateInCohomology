module

public import FactorGraphDebateInCohomology.TheoremC

/-!
# The witnesses use strictly positive, strictly agreement-favouring tables
-/

@[expose] public section

namespace FactorGraphDebate.FactorModel

lemma agreementStrength_lt_one (c : ℕ) (r : ℝ) (hr : 1 ≤ r) (hc : 0 < c) :
    agreementStrength c r < 1 := by
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ c := le_self_pow₀ (by norm_num) (Nat.ne_of_gt hc)
  have hp : 1 ≤ r ^ (c - 1) := one_le_pow₀ hr
  have hd : 1 < (2 : ℝ) ^ c * r ^ (c - 1) := by nlinarith
  unfold agreementStrength
  exact inv_lt_one_of_one_lt₀ hd

variable {V E : Type*} [Fintype V] [Fintype E] (M : FactorModel V E)

theorem hardModel_strict_parameters (H : ℝ) (hH : 0 < H) :
    1 < Real.exp (2 * H) ∧
      0 < agreementStrength M.componentSize (Real.exp (2 * H)) ∧
      agreementStrength M.componentSize (Real.exp (2 * H)) < 1 := by
  have hr : 1 < Real.exp (2 * H) := Real.one_lt_exp_iff.mpr (by linarith)
  exact ⟨hr, agreementStrength_pos _ _ (Real.exp_pos _),
    agreementStrength_lt_one _ _ hr.le M.componentSize_pos⟩

theorem hardModel_agreement (H : ℝ) (hH : 0 < H) (e : E) :
    (M.hardModel H).pair e 0 1 < (M.hardModel H).pair e 0 0 := by
  have he := (M.hardModel_strict_parameters H hH).2.2
  simpa only [hardModel, homogeneous, zero_ne_one, ite_false, ite_true] using he

end FactorGraphDebate.FactorModel
