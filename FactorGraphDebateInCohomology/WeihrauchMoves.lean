module

public import FactorGraphDebateInCohomology.PolynomialMovesUpper
public import FactorGraphDebateInCohomology.PolynomialMovesLower
public import FactorGraphDebateInCohomology.ExpandedRevelationGame
public import FactorGraphDebateInCohomology.StarTieOptimality

/-! # The finite move-list problem has Weihrauch degree LPO-star

Finite game data are encoded by original-table positive partition polynomials
and min/max programs for the child continuations. `expandedGame_optimal_moves`
checks this representation against arbitrary original factor models.
`encodedStar_parameter_optimal` checks the lower family in original tables.

The two reductions are uniform in the finite description and in the number of
input streams. The upper reduction makes one parallel call. No quotient of
all Weihrauch degrees or general represented-space library is needed.
-/

@[expose] public section

namespace FactorGraphDebate.Effective

/-- The exact, tie-inclusive, discrete move list has degree `LPO*`. -/
theorem optimal_move_lists_weihrauch_LPOStar : WeihrauchEquiv PolynomialMoveLists LPOStar :=
  ⟨polynomialMoveLists_le_LPOStar, LPOStar_le_polynomialMoveLists⟩

/-- The degree remains the same for any subclass containing the lower family. -/
theorem move_list_subclass_weihrauch_LPOStar (C : PolynomialGameCode → Prop)
    (hC : ∀ k, C (lowerGame k)) :
    WeihrauchEquiv (fun p r => PolynomialMoveLists p r ∧ C (gameCode p)) LPOStar := by
  constructor
  · obtain ⟨upper⟩ := polynomialMoveLists_le_LPOStar
    refine ⟨{
      pre := upper.pre, post := upper.post
      pre_computable := upper.pre_computable, post_computable := upper.post_computable
      valid := fun p hp => upper.valid p (by obtain ⟨r, hr, _⟩ := hp; exact ⟨r, hr⟩)
      correct := ?_ }⟩
    intro p hp answer ha
    obtain ⟨r, hr, hc⟩ := hp
    exact ⟨upper.correct p ⟨r, hr⟩ answer ha, hc⟩
  · refine ⟨{
      pre := lowerInstance, post := lowerPost
      pre_computable := lowerInstance_computable, post_computable := lowerPost_computable
      valid := ?_, correct := ?_ }⟩
    · intro p _
      obtain ⟨r, hr⟩ := lowerInstance_domain p
      exact ⟨r, hr, by rw [gameCode_lowerInstance]; exact hC _⟩
    · intro p hp answer ha
      exact lowerPost_correct ((LPOStar.domain_iff p).mp hp) answer ha.1

end FactorGraphDebate.Effective
