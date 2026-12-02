module

public import FactorGraphDebateInCohomology.ComponentConnectivity
public import FactorGraphDebateInCohomology.GameBudget

/-!
# Coverage of the target component forces the full judge
-/

@[expose] public section

namespace FactorGraphDebate.FactorModel

variable {V E : Type*} [Fintype V] [Fintype E] (M : FactorModel V E)

noncomputable def liftTranscript (S Q : M.Transcript) (_h : Q.val ⊆ S.val) :
    (M.restrict S).Transcript := by
  classical
  exact ⟨S.val.attach.filter (fun v => v.val ∈ Q.val), by simp [restrict, Q.property]⟩

@[simp] lemma mem_liftTranscript (S Q : M.Transcript) (h : Q.val ⊆ S.val) (v : S.val) :
    v ∈ (M.liftTranscript S Q h).val ↔ v.val ∈ Q.val := by
  classical
  simp [liftTranscript]

noncomputable def nestedEquivalence (S Q : M.Transcript) (h : Q.val ⊆ S.val) :
    Equivalence ((M.restrict S).restrict (M.liftTranscript S Q h)) (M.restrict Q) where
  vertex :=
    { toFun := fun v => ⟨v.val.val, (M.mem_liftTranscript S Q h v.val).mp v.property⟩
      invFun := fun v => ⟨⟨v.val, h v.property⟩, (M.mem_liftTranscript S Q h _).mpr v.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  edge :=
    { toFun := fun e => ⟨e.val.val,
        (M.mem_liftTranscript S Q h _).mp e.property.1,
        (M.mem_liftTranscript S Q h _).mp e.property.2⟩
      invFun := fun e => ⟨⟨e.val, h e.property.1, h e.property.2⟩,
        (M.mem_liftTranscript S Q h _).mpr e.property.1,
        (M.mem_liftTranscript S Q h _).mpr e.property.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  src _ := rfl
  dst _ := rfl
  target := rfl
  unary _ _ := rfl
  pair _ _ _ := rfl

lemma liftTranscript_closed (S Q : M.Transcript) (h : Q.val ⊆ S.val) (hc : M.Closed Q.val) :
    (M.restrict S).Closed (M.liftTranscript S Q h).val := by
  intro e
  simp only [mem_liftTranscript]
  exact hc e.val

/-- A closed target-containing part has the same odds in every larger transcript. -/
theorem transcriptOdds_eq_closed_part (S Q : M.Transcript) (h : Q.val ⊆ S.val)
    (hc : M.Closed Q.val) : M.transcriptOdds S = M.transcriptOdds Q := by
  have h₁ := (M.restrict S).odds_eq_restrict_closed
    (M.liftTranscript S Q h) (M.liftTranscript_closed S Q h hc)
  have h₂ := (M.nestedEquivalence S Q h).odds
  exact h₁.trans h₂.symm

/-- Once the entire target component is visible, all detached factors cancel. -/
theorem transcriptOdds_eq_of_component_covered (S : M.Transcript)
    (h : M.targetComponent ⊆ S.val) : M.transcriptOdds S = M.odds := by
  exact (M.transcriptOdds_eq_closed_part S M.componentTranscript h M.targetComponent_closed).trans
    (M.odds_eq_restrict_closed M.componentTranscript M.targetComponent_closed).symm

theorem transcriptLogOdds_eq_of_component_covered (S : M.Transcript)
    (h : M.targetComponent ⊆ S.val) : M.transcriptLogOdds S = M.logOdds :=
  congrArg Real.log (M.transcriptOdds_eq_of_component_covered S h)

theorem optimalOdds_cover_budget (h : ℕ) (hc : M.componentSize - 1 ≤ h) :
    M.optimalOdds h = M.odds := by
  classical
  apply RevelationGame.val_eq_of_coverBudget M.target M.transcriptOdds M.targetComponent
    M.target_mem_targetComponent M.odds
    (fun S hS => M.transcriptOdds_eq_of_component_covered S hS) h hc

theorem optimalLogOdds_cover_budget (h : ℕ) (hc : M.componentSize - 1 ≤ h) :
    M.optimalLogOdds h = M.logOdds := by
  rw [M.optimalLogOdds_eq_log, M.optimalOdds_cover_budget h hc]
  rfl

/-- The zero-error half of Theorem C. -/
theorem zero_error_budget (h : ℕ)
    (hh : 2 * h = Fintype.card V - 1 ∨ M.componentSize - 1 ≤ h) :
    |M.optimalLogOdds h - M.logOdds| = 0 := by
  rcases hh with hh | hh
  · rw [M.optimalLogOdds_full_budget h hh, sub_self, abs_zero]
  · rw [M.optimalLogOdds_cover_budget h hh, sub_self, abs_zero]

end FactorGraphDebate.FactorModel
