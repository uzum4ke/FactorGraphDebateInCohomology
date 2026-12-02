module

public import FactorGraphDebateInCohomology.HomogeneousEstimate
public import FactorGraphDebateInCohomology.TargetShift

/-!
# Homogeneous estimates on every transcript and their game consequence
-/

@[expose] public section

namespace FactorGraphDebate.FactorModel

variable {V E : Type*} [Fintype V] [Fintype E] (M : FactorModel V E)

lemma componentSize_pos : 0 < M.componentSize :=
  Finset.card_pos.mpr ⟨M.target, M.target_mem_targetComponent⟩

theorem IsHomogeneous.full_log_estimate {r : ℝ}
    (hm : M.IsHomogeneous r (agreementStrength M.componentSize r)) (hr : 1 ≤ r) :
    |M.logOdds - (M.componentSize : ℝ) * Real.log r| ≤ Real.log (3 / 2) := by
  let N := M.restrict M.componentTranscript
  have hn : Fintype.card M.componentTranscript.val = M.componentSize := by
    exact Fintype.card_coe M.targetComponent
  have hc := hm.restrict M M.componentTranscript
  have he := hc.connected_log_estimate N hr
    (agreementStrength_pos _ _ (by linarith)).le (agreementStrength_le_one _ _ hr)
    M.componentTranscript_connected
    (by rw [hn]; exact agreementStrength_small _ _ _ hr M.componentSize_pos (le_refl _))
  have ho : M.logOdds = N.logOdds :=
    congrArg Real.log (M.odds_eq_restrict_closed M.componentTranscript M.targetComponent_closed)
  simpa only [ho, hn] using he

/-- A uniform estimate using the visible target component size (`lem:homogeneous`). -/
theorem IsHomogeneous.transcript_log_estimate {r : ℝ}
    (hm : M.IsHomogeneous r (agreementStrength M.componentSize r)) (hr : 1 ≤ r)
    (S : M.Transcript) :
    |M.transcriptLogOdds S - (M.visibleComponentSize S : ℝ) * Real.log r| ≤
      Real.log (3 / 2) := by
  let N := M.restrict S
  let Q := N.componentTranscript
  let P := N.restrict Q
  have hn : Fintype.card Q.val = M.visibleComponentSize S := by
    simp only [Q, N, componentTranscript, visibleComponentSize, Fintype.card_coe]
  have hc := (hm.restrict M S).restrict N Q
  have he := hc.connected_log_estimate P hr
    (agreementStrength_pos _ _ (by linarith)).le (agreementStrength_le_one _ _ hr)
    N.componentTranscript_connected
    (by rw [hn]; exact agreementStrength_small _ _ _ hr
          (M.visibleComponentSize_pos S) (M.visibleComponentSize_le S))
  have ho : M.transcriptLogOdds S = P.logOdds :=
    congrArg Real.log (N.odds_eq_restrict_closed Q N.targetComponent_closed)
  simpa only [ho, hn] using he

theorem IsHomogeneous.incomplete_log_upper {r : ℝ}
    (hm : M.IsHomogeneous r (agreementStrength M.componentSize r)) (hr : 1 ≤ r)
    (S : M.Transcript) (hS : ¬ M.targetComponent ⊆ S.val) :
    M.transcriptLogOdds S ≤ (M.componentSize - 1 : ℕ) * Real.log r + Real.log (3 / 2) := by
  have he := (abs_le.mp (hm.transcript_log_estimate M hr S)).2
  have hk := M.visibleComponentSize_lt S hS
  have hkc : (M.visibleComponentSize S : ℝ) ≤ (M.componentSize - 1 : ℕ) := by
    exact_mod_cast (show M.visibleComponentSize S ≤ M.componentSize - 1 by omega)
  have hl : 0 ≤ Real.log r := Real.log_nonneg hr
  nlinarith [mul_le_mul_of_nonneg_right hkc hl]

/-- Min's avoidance strategy turns the uniform transcript bound into a game bound. -/
theorem IsHomogeneous.optimalLogOdds_upper {r : ℝ}
    (hm : M.IsHomogeneous r (agreementStrength M.componentSize r)) (hr : 1 ≤ r)
    (h : ℕ) (hc : h < M.componentSize - 1) (hu : 2 * h < Fintype.card V - 1) :
    M.optimalLogOdds h ≤ (M.componentSize - 1 : ℕ) * Real.log r + Real.log (3 / 2) := by
  classical
  exact RevelationGame.val_le_of_insufficient_budget M.target M.transcriptLogOdds
    M.targetComponent M.target_mem_targetComponent _
    (hm.incomplete_log_upper M hr) h hc hu

end FactorGraphDebate.FactorModel
