module

public import FactorGraphDebateInCohomology.TaggedBalance
public import FactorGraphDebateInCohomology.MonotoneGame

/-! # Exact balanced oscillation, least sufficient tags, and the game budget -/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E C : Type*} [Fintype V] [Fintype E] [Fintype C] [DecidableEq C]
  (K : Graph V E)

theorem balanced_oscillation (α : E → Bit) (g t : V) (hgt : g ≠ t) (i : Bit)
    (hα : K.classOf (K.twoBoundary g t) α = K.boundaryClass _ (K.boundaryBit g t i))
    (ρ : E → ℝ) (hρ : ∀ e, 0 < ρ e) (tag : E → Finset C) (claim : C)
    (S : RevelationGame.Transcript claim) :
    RevelationGame.oscillation claim (fun T => K.taggedLogOdds ρ α tag g t T.val) S =
      |K.taggedLogOdds ρ α tag g t Finset.univ - K.taggedLogOdds ρ α tag g t S.val| := by
  rcases bit_eq_zero_or_one i with rfl | rfl
  · apply RevelationGame.oscillation_eq
    intro A B hAB
    simpa only [spin_zero, one_mul] using
      (K.balanced_tagged_direction α g t hgt 0 hα ρ (fun e => (hρ e).le) tag A.val B.val hAB).2
  · apply RevelationGame.oscillation_eq_decreasing
    intro A B hAB
    simpa only [spin_one, neg_one_mul, neg_le_neg_iff] using
      (K.balanced_tagged_direction α g t hgt 1 hα ρ (fun e => (hρ e).le) tag A.val B.val hAB).2

theorem balanced_zero_oscillation_iff (α : E → Bit) (g t : V) (hgt : g ≠ t) (i : Bit)
    (hα : K.classOf (K.twoBoundary g t) α = K.boundaryClass _ (K.boundaryBit g t i))
    (ρ : E → ℝ) (hρ : ∀ e, 0 < ρ e) (tag : E → Finset C) (claim : C)
    (S : RevelationGame.Transcript claim) :
    RevelationGame.oscillation claim (fun T => K.taggedLogOdds ρ α tag g t T.val) S = 0 ↔
      K.requiredTranscript g t claim tag ⊆ S.val := by
  rw [K.balanced_oscillation α g t hgt i hα ρ hρ tag claim S, abs_eq_zero, sub_eq_zero]
  rw [eq_comm, K.balanced_full_eq_iff α g t hgt i hα ρ hρ tag S.val,
    K.requiredTranscript_subset_iff]
  exact (and_iff_right S.property).symm

theorem balanced_budget_error (α : E → Bit) (g t : V) (hgt : g ≠ t) (i : Bit)
    (hα : K.classOf (K.twoBoundary g t) α = K.boundaryClass _ (K.boundaryBit g t i))
    (ρ : E → ℝ) (hρ : ∀ e, 0 < ρ e) (tag : E → Finset C) (claim : C) :
    Antitone (fun h =>
      |RevelationGame.val claim (fun T => K.taggedLogOdds ρ α tag g t T.val) h -
        K.taggedLogOdds ρ α tag g t Finset.univ|) := by
  rcases bit_eq_zero_or_one i with rfl | rfl
  · apply RevelationGame.budget_error_antitone
    intro A B hAB
    simpa only [spin_zero, one_mul] using
      (K.balanced_tagged_direction α g t hgt 0 hα ρ (fun e => (hρ e).le) tag A.val B.val hAB).2
  · apply RevelationGame.budget_error_decreasing
    intro A B hAB
    simpa only [spin_one, neg_one_mul, neg_le_neg_iff] using
      (K.balanced_tagged_direction α g t hgt 1 hα ρ (fun e => (hρ e).le) tag A.val B.val hAB).2

end FactorGraphDebate.Graph
