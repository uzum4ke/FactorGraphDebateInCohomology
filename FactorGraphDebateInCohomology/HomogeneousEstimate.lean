module

public import FactorGraphDebateInCohomology.Homogeneous

/-!
# Uniform logarithmic estimate for strong agreement
-/

@[expose] public section

namespace FactorGraphDebate.FactorModel

variable {V E : Type*} [Fintype V] [Fintype E] (M : FactorModel V E)

theorem log_estimate_of_partition_bounds (r : ℝ) (hr : 0 < r)
    (h0 : r ^ Fintype.card V ≤ M.partition 0)
    (h0' : M.partition 0 ≤ (3 / 2 : ℝ) * r ^ Fintype.card V)
    (h1 : 1 ≤ M.partition 1) (h1' : M.partition 1 ≤ (3 / 2 : ℝ)) :
    |M.logOdds - (Fintype.card V : ℝ) * Real.log r| ≤ Real.log (3 / 2) := by
  have hl0 := Real.log_le_log (pow_pos hr _) h0
  have hl0' := Real.log_le_log (M.partition_pos 0) h0'
  have hl1 := Real.log_le_log (by norm_num : (0 : ℝ) < 1) h1
  have hl1' := Real.log_le_log (M.partition_pos 1) h1'
  rw [Real.log_mul (by norm_num) (ne_of_gt (pow_pos hr _)), Real.log_pow] at hl0'
  rw [Real.log_pow] at hl0
  rw [Real.log_one] at hl1
  rw [logOdds, odds, Real.log_div (ne_of_gt (M.partition_pos 0))
    (ne_of_gt (M.partition_pos 1)), abs_le]
  constructor <;> linarith

theorem IsHomogeneous.connected_log_estimate {r ε : ℝ} (hm : M.IsHomogeneous r ε)
    (hr : 1 ≤ r) (he : 0 ≤ ε) (he1 : ε ≤ 1)
    (hc : ∀ v, M.graph.toGraph.component v = M.graph.toGraph.component M.target)
    (hsmall : (2 : ℝ) ^ (Fintype.card V - 1) * ε *
      r ^ (Fintype.card V - 1) ≤ 1 / 2) :
    |M.logOdds - (Fintype.card V : ℝ) * Real.log r| ≤ Real.log (3 / 2) := by
  have hl0 := hm.partition_lower M (0 : Bit)
  have hl1 := hm.partition_lower M (1 : Bit)
  have hu0 := hm.partition_upper M hr he he1 hc (0 : Bit)
  have hu1 := hm.partition_upper M hr he he1 hc (1 : Bit)
  norm_num [constantWeight] at hl0 hl1 hu0 hu1
  refine M.log_estimate_of_partition_bounds r (by linarith) hl0 ?_ hl1 ?_
  · apply le_trans hu0
    calc
      _ ≤ r ^ Fintype.card V * (3 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by linarith) _)
      _ = _ := mul_comm _ _
  · linarith

/-- The paper's choice `ε = 2^(-c) r^(-(c-1))`. -/
noncomputable def agreementStrength (c : ℕ) (r : ℝ) : ℝ :=
  ((2 : ℝ) ^ c * r ^ (c - 1))⁻¹

lemma agreementStrength_pos (c : ℕ) (r : ℝ) (hr : 0 < r) :
    0 < agreementStrength c r := by unfold agreementStrength; positivity

lemma agreementStrength_le_one (c : ℕ) (r : ℝ) (hr : 1 ≤ r) :
    agreementStrength c r ≤ 1 := by
  unfold agreementStrength
  apply inv_le_one_of_one_le₀
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hr)

lemma agreementStrength_small (c k : ℕ) (r : ℝ) (hr : 1 ≤ r)
    (hk : 1 ≤ k) (hkc : k ≤ c) :
    (2 : ℝ) ^ (k - 1) * agreementStrength c r * r ^ (k - 1) ≤ 1 / 2 := by
  have h2 : 2 * (2 : ℝ) ^ (k - 1) ≤ (2 : ℝ) ^ c := by
    rw [mul_comm, ← pow_succ]
    simpa [Nat.sub_add_cancel hk] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hkc
  have hrp : r ^ (k - 1) ≤ r ^ (c - 1) :=
    pow_le_pow_right₀ hr (Nat.sub_le_sub_right hkc 1)
  have hm := mul_le_mul h2 hrp (by positivity : 0 ≤ r ^ (k - 1)) (by positivity : 0 ≤ (2 : ℝ) ^ c)
  have hd : 0 < (2 : ℝ) ^ c * r ^ (c - 1) := by positivity
  unfold agreementStrength
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
  calc
    _ = (2 * (2 : ℝ) ^ (k - 1) * r ^ (k - 1)) /
        ((2 : ℝ) ^ c * r ^ (c - 1)) := by ring
    _ ≤ 1 := (div_le_one hd).2 (by nlinarith [hm])

end FactorGraphDebate.FactorModel
