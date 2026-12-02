module

public import FactorGraphDebateInCohomology.Examples
public import FactorGraphDebateInCohomology.Discrepancy
public import FactorGraphDebateInCohomology.FiniteChainBias

/-!
# Exact regression checks across revelation, games, and paths
-/

@[expose] public section

namespace FactorGraphDebate.Examples

theorem opening_zero_turns : opening.optimalOdds 0 = 3 / 4 := by
  classical
  unfold FactorModel.optimalOdds RevelationGame.val
  exact opening_singleton_odds

theorem opening_reveal_multiplier :
    opening.extensionProbability openingSingleton opening.fullTranscript 0 /
      opening.extensionProbability openingSingleton opening.fullTranscript 1 = 5 / 3 := by
  rw [← opening.revelation_law, opening.transcriptOdds_full, opening_full_odds,
    opening_singleton_odds]
  norm_num

theorem two_edge_chain_odds :
    (Path.chain 2).pinOdds (fun _ => (1 / 2 : ℝ)) 0 (Fin.last 2) = 5 / 4 := by
  have hs := Path.chain_sum 2 (fun _ => (1 / 2 : ℝ))
  have hd := Path.chain_sub 2 (fun _ => (1 / 2 : ℝ))
  norm_num [Fin.prod_univ_two] at hs hd
  have h0 : (Path.chain 2).pinPartition (fun _ => (1 / 2 : ℝ)) 0 (2 : Fin 3) 0 = 5 / 4 := by
    linarith
  have h1 : (Path.chain 2).pinPartition (fun _ => (1 / 2 : ℝ)) 0 (2 : Fin 3) 1 = 1 := by
    linarith
  have hl : Fin.last 2 = (2 : Fin 3) := rfl
  rw [Graph.pinOdds, hl, h0, h1, div_one]

theorem two_edge_chain_bias :
    ((Path.chain 2).pinOdds (fun _ => (1 / 2 : ℝ)) 0 (Fin.last 2) - 1) /
      ((Path.chain 2).pinOdds (fun _ => (1 / 2 : ℝ)) 0 (Fin.last 2) + 1) = 1 / 9 := by
  rw [two_edge_chain_odds]
  norm_num

end FactorGraphDebate.Examples
