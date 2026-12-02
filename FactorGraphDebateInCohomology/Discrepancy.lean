module

public import FactorGraphDebateInCohomology.Revelation
public import FactorGraphDebateInCohomology.GameBudget

/-!
# Optimal multiplicative discrepancy
-/

@[expose] public section

namespace FactorGraphDebate.FactorModel

variable {V E : Type*} [Fintype V] [Fintype E] (M : FactorModel V E)

open Classical in
theorem multiplicative_discrepancy (h : ℕ) :
    M.optimalOdds h / M.odds =
      RevelationGame.val M.target (fun S =>
        M.extensionProbability S M.fullTranscript 1 /
          M.extensionProbability S M.fullTranscript 0) h := by
  classical
  have hp (S : M.Transcript) :
      M.extensionProbability S M.fullTranscript 1 /
        M.extensionProbability S M.fullTranscript 0 = M.transcriptOdds S / M.odds := by
    rw [← inv_div, ← M.revelation_law, M.transcriptOdds_full, inv_div]
  simp_rw [hp]
  exact (RevelationGame.map_value M.target M.transcriptOdds (fun x => x / M.odds)
    (fun _ _ hxy => div_le_div_of_nonneg_right hxy M.odds_pos.le)
    (2 * h) true (RevelationGame.initial M.target)).symm

end FactorGraphDebate.FactorModel
