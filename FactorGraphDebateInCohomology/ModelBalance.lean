module

public import FactorGraphDebateInCohomology.ModelRevelationWeights
public import FactorGraphDebateInCohomology.PathTestBalance
public import FactorGraphDebateInCohomology.ComponentCoverage

/-! # Balanced revelation and oscillation for the original positive factor tables -/

@[expose] public section

namespace FactorGraphDebate.FactorModel

variable {V E : Type*} [Fintype V] [Fintype E] (M : FactorModel V E)

abbrev PreferredEdge := M.comparisonGraph.ActivePathEdge M.comparisonWeight none (some M.target)

noncomputable abbrev preferenceGraph : Graph (Option V) M.PreferredEdge :=
  M.comparisonGraph.activePathGraph M.comparisonWeight none (some M.target)

noncomputable def preferredClass :
    M.preferenceGraph.H1 (A := Bit) (M.preferenceGraph.twoBoundary none (some M.target)) :=
  M.comparisonGraph.activePreferenceClass M.comparisonWeight none (some M.target)

def HasPreferredLift (i : Bit) : Prop :=
  M.comparisonGraph.HasActiveLift M.comparisonWeight none (some M.target) i

open Classical in
noncomputable def preferredRequiredTranscript : M.Transcript :=
  ⟨M.preferenceGraph.requiredTranscript none (some M.target) M.target
    (M.comparisonGraph.activePathTag M.comparisonWeight none (some M.target) M.comparisonTag),
      Finset.mem_insert_self _ _⟩

open Classical in
theorem transcriptLogOdds_eq_active_tagged (S : M.Transcript) :
    M.transcriptLogOdds S = M.preferenceGraph.taggedLogOdds
      (M.comparisonGraph.activeStrength M.comparisonWeight none (some M.target))
      (M.comparisonGraph.activePreference M.comparisonWeight none (some M.target))
      (M.comparisonGraph.activePathTag M.comparisonWeight none (some M.target) M.comparisonTag)
      none (some M.target) S.val := by
  classical
  change Real.log (M.transcriptOdds S) = _
  rw [M.transcriptOdds_eq_masked_comparisons S]
  exact M.comparisonGraph.masked_logOdds_eq_active_tagged M.comparisonWeight
    M.comparisonWeight_pos M.comparisonTag S.val none (some M.target) (by simp)

open Classical in
/-- Balanced preferences give the weak reveal direction for the original factor-model judge. -/
theorem balanced_revelation_direction (i : Bit) (hi : M.HasPreferredLift i)
    (S T : M.Transcript) (hST : S.val ⊆ T.val) :
    0 ≤ spin i * M.transcriptLogOdds S ∧
      spin i * M.transcriptLogOdds S ≤ spin i * M.transcriptLogOdds T := by
  classical
  rw [M.transcriptLogOdds_eq_active_tagged S, M.transcriptLogOdds_eq_active_tagged T]
  exact M.preferenceGraph.balanced_tagged_direction _ none (some M.target) (by simp) i hi _
    (fun e => (M.comparisonGraph.activeStrength_pos M.comparisonWeight M.comparisonWeight_pos
      none (some M.target) e).le) _ S.val T.val hST

open Classical in
theorem balanced_exact_oscillation (i : Bit) (hi : M.HasPreferredLift i) (S : M.Transcript) :
    RevelationGame.oscillation M.target M.transcriptLogOdds S =
      |M.logOdds - M.transcriptLogOdds S| := by
  classical
  have he : M.transcriptLogOdds = fun T : M.Transcript => M.preferenceGraph.taggedLogOdds
      (M.comparisonGraph.activeStrength M.comparisonWeight none (some M.target))
      (M.comparisonGraph.activePreference M.comparisonWeight none (some M.target))
      (M.comparisonGraph.activePathTag M.comparisonWeight none (some M.target) M.comparisonTag)
      none (some M.target) T.val := funext M.transcriptLogOdds_eq_active_tagged
  have h := M.preferenceGraph.balanced_oscillation _ none (some M.target) (by simp) i hi _
    (M.comparisonGraph.activeStrength_pos M.comparisonWeight M.comparisonWeight_pos
      none (some M.target))
    (M.comparisonGraph.activePathTag M.comparisonWeight none (some M.target) M.comparisonTag)
    M.target S
  rw [← he] at h
  have hf := M.transcriptLogOdds_eq_active_tagged M.fullTranscript
  change M.transcriptLogOdds M.fullTranscript = _ at hf
  have hf' : M.preferenceGraph.taggedLogOdds
      (M.comparisonGraph.activeStrength M.comparisonWeight none (some M.target))
      (M.comparisonGraph.activePreference M.comparisonWeight none (some M.target))
      (M.comparisonGraph.activePathTag M.comparisonWeight none (some M.target) M.comparisonTag)
      none (some M.target) Finset.univ = M.logOdds := hf.symm.trans M.transcriptLogOdds_full
  rw [hf', ← M.transcriptLogOdds_eq_active_tagged S] at h
  exact h

open Classical in
theorem balanced_zero_oscillation_iff (i : Bit) (hi : M.HasPreferredLift i) (S : M.Transcript) :
    RevelationGame.oscillation M.target M.transcriptLogOdds S = 0 ↔
      M.preferredRequiredTranscript.val ⊆ S.val := by
  classical
  have he : M.transcriptLogOdds = fun T : M.Transcript => M.preferenceGraph.taggedLogOdds
      (M.comparisonGraph.activeStrength M.comparisonWeight none (some M.target))
      (M.comparisonGraph.activePreference M.comparisonWeight none (some M.target))
      (M.comparisonGraph.activePathTag M.comparisonWeight none (some M.target) M.comparisonTag)
      none (some M.target) T.val := funext M.transcriptLogOdds_eq_active_tagged
  rw [he]
  exact M.preferenceGraph.balanced_zero_oscillation_iff _ none (some M.target) (by simp) i hi _
    (M.comparisonGraph.activeStrength_pos M.comparisonWeight M.comparisonWeight_pos
      none (some M.target)) _ M.target S

theorem balanced_optimal_error_antitone (i : Bit) (hi : M.HasPreferredLift i) :
    Antitone (fun h => |M.optimalLogOdds h - M.logOdds|) := by
  classical
  let : DecidableEq V := Classical.decEq _
  have he : M.transcriptLogOdds = fun T : M.Transcript => M.preferenceGraph.taggedLogOdds
      (M.comparisonGraph.activeStrength M.comparisonWeight none (some M.target))
      (M.comparisonGraph.activePreference M.comparisonWeight none (some M.target))
      (M.comparisonGraph.activePathTag M.comparisonWeight none (some M.target) M.comparisonTag)
      none (some M.target) T.val := funext M.transcriptLogOdds_eq_active_tagged
  have h := M.preferenceGraph.balanced_budget_error _ none (some M.target) (by simp) i hi _
    (M.comparisonGraph.activeStrength_pos M.comparisonWeight M.comparisonWeight_pos
      none (some M.target))
    (M.comparisonGraph.activePathTag M.comparisonWeight none (some M.target) M.comparisonTag) M.target
  rw [← he] at h
  have hf := M.transcriptLogOdds_eq_active_tagged M.fullTranscript
  have hf' : M.preferenceGraph.taggedLogOdds
      (M.comparisonGraph.activeStrength M.comparisonWeight none (some M.target))
      (M.comparisonGraph.activePreference M.comparisonWeight none (some M.target))
      (M.comparisonGraph.activePathTag M.comparisonWeight none (some M.target) M.comparisonTag)
      none (some M.target) Finset.univ = M.logOdds := hf.symm.trans M.transcriptLogOdds_full
  rw [hf'] at h
  exact h

end FactorGraphDebate.FactorModel
