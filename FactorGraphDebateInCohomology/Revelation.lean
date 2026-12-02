module

public import FactorGraphDebateInCohomology.TranscriptRestriction

/-!
# Compatibility events and the revelation law

All events live on the full relative-class space, whose law is itself the
pushforward of the independent edge law. Thus compatibility is an event about
edge differences, rather than a choice of one old primitive.
-/

@[expose] public section

namespace FactorGraphDebate.FactorModel

variable {V E : Type*} [Fintype V] [Fintype E] (M : FactorModel V E)

abbrev FullClass := M.comparisonGraph.H1 (A := Bit) M.pins

def Compatible (S : M.Transcript) (i : Bit) (γ : M.FullClass) : Prop :=
  M.restrictFullClass S γ = (M.restrict S).comparisonGraph.boundaryClass
    (M.restrict S).pins ((M.restrict S).pinLabel i)

theorem compatible_classOf_iff (S : M.Transcript) (i : Bit)
    (c : ComparisonEdge V E → Bit) :
    M.Compatible S i (M.comparisonGraph.classOf M.pins c) ↔
      Nonempty ((M.restrict S).comparisonGraph.Primitive (M.restrict S).pins
        ((M.restrict S).pinLabel i) (c ∘ M.comparisonEdgeInclusion S)) := by
  exact ((M.restrict S).comparisonGraph.nonempty_primitive_iff _ _ _).symm

theorem compatible_mono (S T : M.Transcript) (h : S.val ⊆ T.val) (i : Bit)
    (γ : M.FullClass) (hT : M.Compatible T i γ) : M.Compatible S i γ := by
  unfold Compatible at hT ⊢
  rw [M.restrictFullClass_comp S T h, AddMonoidHom.comp_apply, hT,
    M.restrictClass_boundary S T h i]

noncomputable def targetMass (S : M.Transcript) (i : Bit) : ℝ :=
  (M.restrict S).comparisonGraph.classProbability (M.restrict S).comparisonWeight
    (M.restrict S).pins ((M.restrict S).comparisonGraph.boundaryClass
      (M.restrict S).pins ((M.restrict S).pinLabel i))

lemma targetMass_pos (S : M.Transcript) (i : Bit) : 0 < M.targetMass S i :=
  (M.restrict S).comparisonGraph.classProbability_pos _ (M.restrict S).comparisonWeight_pos _ _

noncomputable def eventProbability (S : M.Transcript) (i : Bit) : ℝ := by
  classical
  exact M.comparisonGraph.classSum M.pins (fun γ => Graph.eventTerm (M.Compatible S i γ)
    (M.comparisonGraph.classProbability M.comparisonWeight M.pins γ))

theorem eventProbability_eq_targetMass (S : M.Transcript) (i : Bit) :
    M.eventProbability S i = M.targetMass S i :=
  M.full_classProbability_pushforward S _

lemma eventProbability_pos (S : M.Transcript) (i : Bit) : 0 < M.eventProbability S i := by
  rw [M.eventProbability_eq_targetMass]
  exact M.targetMass_pos S i

theorem eventProbability_antitone (S T : M.Transcript) (h : S.val ⊆ T.val) (i : Bit) :
    M.eventProbability T i ≤ M.eventProbability S i := by
  classical
  unfold eventProbability Graph.classSum Graph.eventTerm
  apply Finset.sum_le_sum
  intro γ _
  by_cases hT : M.Compatible T i γ
  · simp only [hT, M.compatible_mono S T h i γ hT, ite_true, le_refl]
  · simp only [hT, ite_false]
    split_ifs
    · exact M.comparisonGraph.classProbability_nonneg _ M.comparisonWeight_pos _ _
    · exact le_refl _

/-- Fraction of the earlier compatibility event that survives the reveal. -/
noncomputable def extensionProbability (S T : M.Transcript) (i : Bit) : ℝ :=
  M.eventProbability T i / M.eventProbability S i

lemma extensionProbability_pos (S T : M.Transcript) (i : Bit) :
    0 < M.extensionProbability S T i :=
  div_pos (M.eventProbability_pos T i) (M.eventProbability_pos S i)

theorem extensionProbability_le_one (S T : M.Transcript) (h : S.val ⊆ T.val) (i : Bit) :
    M.extensionProbability S T i ≤ 1 :=
  (div_le_one (M.eventProbability_pos S i)).2 (M.eventProbability_antitone S T h i)

noncomputable def jointCompatibilityProbability (S T : M.Transcript) (i : Bit) : ℝ := by
  classical
  exact M.comparisonGraph.classSum M.pins (fun γ => Graph.eventTerm (M.Compatible T i γ ∧ M.Compatible S i γ)
    (M.comparisonGraph.classProbability M.comparisonWeight M.pins γ))

theorem jointCompatibilityProbability_eq (S T : M.Transcript) (h : S.val ⊆ T.val) (i : Bit) :
    M.jointCompatibilityProbability S T i = M.eventProbability T i := by
  classical
  unfold jointCompatibilityProbability eventProbability Graph.classSum Graph.eventTerm
  apply Finset.sum_congr rfl
  intro γ _
  by_cases hT : M.Compatible T i γ
  · simp [hT, M.compatible_mono S T h i γ hT]
  · simp [hT]

/-- This is the usual conditional probability Pr(A_T ∩ A_S) / Pr(A_S). -/
theorem extensionProbability_eq_conditional (S T : M.Transcript) (h : S.val ⊆ T.val) (i : Bit) :
    M.extensionProbability S T i =
      M.jointCompatibilityProbability S T i / M.eventProbability S i := by
  rw [M.jointCompatibilityProbability_eq S T h i]
  rfl

theorem extensionProbability_eq_mass_ratio (S T : M.Transcript) (i : Bit) :
    M.extensionProbability S T i = M.targetMass T i / M.targetMass S i := by
  simp only [extensionProbability, M.eventProbability_eq_targetMass]

/-- The multiplicative chain rule for extension probabilities. -/
theorem extensionProbability_chain (S T U : M.Transcript) (i : Bit) :
    M.extensionProbability S U i =
      M.extensionProbability S T i * M.extensionProbability T U i := by
  have hS := ne_of_gt (M.eventProbability_pos S i)
  have hT := ne_of_gt (M.eventProbability_pos T i)
  unfold extensionProbability
  field_simp

lemma transcriptOdds_eq_targetMass (S : M.Transcript) :
    M.transcriptOdds S = M.targetMass S 0 / M.targetMass S 1 := by
  rw [M.transcript_odds_eq_classProbability_ratio]
  simp only [targetMass, (M.restrict S).boundaryClass_pinLabel_zero, lambda]

/-- The revelation law: the odds multiplier is the ratio of survival probabilities. -/
theorem revelation_law (S T : M.Transcript) :
    M.transcriptOdds T / M.transcriptOdds S =
      M.extensionProbability S T 0 / M.extensionProbability S T 1 := by
  rw [M.transcriptOdds_eq_targetMass S, M.transcriptOdds_eq_targetMass T,
    M.extensionProbability_eq_mass_ratio, M.extensionProbability_eq_mass_ratio]
  exact div_div_div_comm _ _ _ _

end FactorGraphDebate.FactorModel
