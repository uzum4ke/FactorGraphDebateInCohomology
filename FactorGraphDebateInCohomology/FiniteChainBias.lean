module

public import FactorGraphDebateInCohomology.FiniteChain
public import FactorGraphDebateInCohomology.PathBias

/-!
# The path bias product for the actual finite-chain partition sums
-/

@[expose] public section

namespace FactorGraphDebate.Path

theorem chain_succ_zero (n : ℕ) (z : Fin (n + 1) → ℝ) :
    (chain (n + 1)).pinPartition z 0 (Fin.last (n + 1)) 0 =
      (chain n).pinPartition (fun e => z e.castSucc) 0 (Fin.last n) 0 +
        z (Fin.last n) * (chain n).pinPartition (fun e => z e.castSucc) 0 (Fin.last n) 1 := by
  rw [chain_partition_succ, sum_bit]
  simp [bitWeight, sub_eq_zero, mul_comm]

theorem chain_succ_one (n : ℕ) (z : Fin (n + 1) → ℝ) :
    (chain (n + 1)).pinPartition z 0 (Fin.last (n + 1)) 1 =
      z (Fin.last n) * (chain n).pinPartition (fun e => z e.castSucc) 0 (Fin.last n) 0 +
        (chain n).pinPartition (fun e => z e.castSucc) 0 (Fin.last n) 1 := by
  rw [chain_partition_succ, sum_bit]
  simp [bitWeight, sub_eq_zero, mul_comm]

theorem chain_sum (n : ℕ) (z : Fin n → ℝ) :
    (chain n).pinPartition z 0 (Fin.last n) 0 + (chain n).pinPartition z 0 (Fin.last n) 1 =
      ∏ e, (1 + z e) := by
  induction n with
  | zero => rw [chain_zero, chain_zero]; norm_num
  | succ n ih =>
      rw [chain_succ_zero, chain_succ_one, Fin.prod_univ_castSucc, ← ih]
      ring

theorem chain_sub (n : ℕ) (z : Fin n → ℝ) :
    (chain n).pinPartition z 0 (Fin.last n) 0 - (chain n).pinPartition z 0 (Fin.last n) 1 =
      ∏ e, (1 - z e) := by
  induction n with
  | zero => rw [chain_zero, chain_zero]; norm_num
  | succ n ih =>
      rw [chain_succ_zero, chain_succ_one, Fin.prod_univ_castSucc, ← ih]
      ring

theorem chain_partition_bias (n : ℕ) (z : Fin n → ℝ) :
    ((chain n).pinPartition z 0 (Fin.last n) 0 - (chain n).pinPartition z 0 (Fin.last n) 1) /
      ((chain n).pinPartition z 0 (Fin.last n) 0 + (chain n).pinPartition z 0 (Fin.last n) 1) =
        ∏ e, edgeBias (z e) := by
  rw [chain_sub, chain_sum]
  simp only [edgeBias, Finset.prod_div_distrib]

/-- The paper's single-path bias product, with pinned sums defined by spin enumeration. -/
theorem chain_odds_bias (n : ℕ) (hn : 0 < n) (z : Fin n → ℝ) (hz : ∀ e, 0 < z e) :
    ((chain n).pinOdds z 0 (Fin.last n) - 1) /
      ((chain n).pinOdds z 0 (Fin.last n) + 1) = ∏ e, edgeBias (z e) := by
  have hgt : (0 : Fin (n + 1)) ≠ Fin.last n := by
    intro h
    have he := congrArg Fin.val h
    simp only [Fin.val_zero, Fin.val_last] at he
    omega
  have h0 := (chain n).pinPartition_pos z hz 0 (Fin.last n) hgt 0
  have h1 := (chain n).pinPartition_pos z hz 0 (Fin.last n) hgt 1
  rw [← chain_partition_bias]
  unfold Graph.pinOdds
  field_simp

end FactorGraphDebate.Path
