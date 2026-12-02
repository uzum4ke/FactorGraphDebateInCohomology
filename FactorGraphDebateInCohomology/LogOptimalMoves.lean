module

public import FactorGraphDebateInCohomology.GameOrderPattern

/-! # Odds and log odds give the same complete optimal-move set -/

@[expose] public section

namespace FactorGraphDebate.FactorModel

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (M : FactorModel V E)

theorem optimalMoves_odds_eq_log (n : ℕ) (turn : Bool) (S : M.Transcript) :
    RevelationGame.optimalMoves M.target M.transcriptOdds n turn S =
      RevelationGame.optimalMoves M.target M.transcriptLogOdds n turn S := by
  apply RevelationGame.optimalMoves_eq_of_order
  intro T U
  exact (Real.log_le_log_iff (M.restrict T).odds_pos (M.restrict U).odds_pos).symm

end FactorGraphDebate.FactorModel
