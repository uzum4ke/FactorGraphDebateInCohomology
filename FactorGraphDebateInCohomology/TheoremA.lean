module

public import FactorGraphDebateInCohomology.Comparison
public import FactorGraphDebateInCohomology.Judge

/-!
# Theorem A for the original factor tables, at every transcript
-/

@[expose] public section

namespace FactorGraphDebate
namespace FactorModel

variable {V E : Type*} [Fintype V] [Fintype E] (M : FactorModel V E)

noncomputable def pins : Finset (Option V) := by
  classical
  exact {none, some M.target}

noncomputable def pinLabel (i : Bit) (v : M.pins) : Bit := by
  classical
  exact if v.val = some M.target then i else 0

noncomputable def lambda : M.comparisonGraph.H1 (A := Bit) M.pins :=
  M.comparisonGraph.boundaryClass M.pins (M.pinLabel 1)

omit [Fintype V] [Fintype E] in
open Classical in
lemma lambda_eq_target_indicator :
    M.lambda = M.comparisonGraph.classOf M.pins
      (M.comparisonGraph.coboundary (Pi.single (some M.target) 1)) := by
  symm
  apply M.comparisonGraph.class_coboundary_eq_boundaryClass
  intro v
  simp [Pi.single_apply, pinLabel]

omit [Fintype V] [Fintype E] in
lemma pin_condition (i : Bit) (s : Option V → Bit) :
    (∀ v : M.pins, s v = M.pinLabel i v) ↔ s none = 0 ∧ s (some M.target) = i := by
  classical
  constructor
  · intro h
    exact ⟨by simpa [pinLabel] using h ⟨none, by simp [pins]⟩,
      by simpa [pinLabel] using h ⟨some M.target, by simp [pins]⟩⟩
  · rintro ⟨hg, ht⟩ ⟨v, hv⟩
    have hv' : v = none ∨ v = some M.target := by simpa [pins] using hv
    rcases hv' with rfl | rfl <;> simp [pinLabel, hg, ht]

omit [Fintype V] [Fintype E] in
lemma boundaryClass_pinLabel_zero :
    M.comparisonGraph.boundaryClass M.pins (M.pinLabel 0) = 0 := by
  classical
  have h : M.comparisonGraph.boundaryExtension M.pins (M.pinLabel 0) = 0 := by
    ext v
    simp [Graph.boundaryExtension, pinLabel]
  simp [Graph.boundaryClass, h]

omit [Fintype V] [Fintype E] in
lemma boundaryClass_pinLabel (i : Bit) :
    M.comparisonGraph.boundaryClass M.pins (M.pinLabel i) =
      if i = 0 then 0 else M.lambda := by
  classical
  rcases bit_eq_zero_or_one i with rfl | rfl
  · simp [M.boundaryClass_pinLabel_zero]
  · simp [lambda]

private def optionAssignmentEquiv (V : Type*) :
    (Option V → Bit) ≃ Bit × (V → Bit) where
  toFun s := (s none, fun v => s (some v))
  invFun p := fun v => v.elim p.1 p.2
  left_inv s := by funext v; cases v <;> rfl
  right_inv p := by cases p; rfl

open Classical in
/-- The reference pin removes exactly the redundant reference bit. -/
lemma comparison_pinnedSum (i : Bit) :
    M.comparisonGraph.pinnedSum M.comparisonWeight M.pins (M.pinLabel i) =
      ∑ s : V → Bit, if s M.target = i then
        M.comparisonAssignmentWeight (M.referenceExtension s) else 0 := by
  classical
  let : DecidableEq (Option V) := Classical.decEq _
  have href (s : V → Bit) :
      (optionAssignmentEquiv V).symm (0, s) = M.referenceExtension s := by
    funext v
    cases v <;> rfl
  have hone (s : V → Bit) : (optionAssignmentEquiv V).symm (1, s) none = 1 := rfl
  unfold Graph.pinnedSum
  simp_rw [M.pin_condition]
  rw [← (optionAssignmentEquiv V).symm.sum_comp
    (fun s => if s none = 0 ∧ s (some M.target) = i then
      M.comparisonGraph.edgeWeight M.comparisonWeight (M.comparisonGraph.coboundary s) else 0),
    Fintype.sum_prod_type, sum_bit]
  simp_rw [href]
  simp [hone, referenceExtension, comparisonAssignmentWeight, Graph.edgeWeight]

lemma partition_eq_kappa_pinnedSum (i : Bit) :
    M.partition i = M.kappa *
      M.comparisonGraph.pinnedSum M.comparisonWeight M.pins (M.pinLabel i) := by
  classical
  rw [M.comparison_pinnedSum, Finset.mul_sum]
  unfold partition
  apply Finset.sum_congr rfl
  intro s _
  split_ifs
  · exact M.assignmentWeight_eq_comparison s
  · simp

/-- The number of comparison components meeting neither pin. -/
noncomputable def unpinnedComponents : ℕ :=
  Fintype.card (M.comparisonGraph.FreeComponent M.pins)

/-- Theorem A: the original pinned sums are two relative-class coefficients. -/
theorem partition_eq_coefficient (i : Bit) :
    M.partition i = M.kappa * (2 : ℝ) ^ M.unpinnedComponents *
      (M.comparisonGraph.enumerator M.comparisonWeight M.pins).coeff
        (if i = 0 then 0 else M.lambda) := by
  rw [M.partition_eq_kappa_pinnedSum,
    M.comparisonGraph.pinnedSum_eq_coefficient, M.boundaryClass_pinLabel]
  simp only [unpinnedComponents, mul_assoc]

theorem partition_eq_classMass (i : Bit) :
    M.partition i = M.kappa * (2 : ℝ) ^ M.unpinnedComponents *
      M.comparisonGraph.classMass M.comparisonWeight M.pins
        (if i = 0 then 0 else M.lambda) := by
  rw [M.partition_eq_coefficient, M.comparisonGraph.enumerator_coeff]

theorem odds_eq_classMass_ratio :
    M.odds = M.comparisonGraph.classMass M.comparisonWeight M.pins 0 /
      M.comparisonGraph.classMass M.comparisonWeight M.pins M.lambda := by
  have hc : M.kappa * (2 : ℝ) ^ M.unpinnedComponents ≠ 0 :=
    ne_of_gt (mul_pos M.kappa_pos (pow_pos (by norm_num) _))
  simp only [odds, M.partition_eq_classMass, ite_eq_right (one_ne_zero : (1 : Bit) ≠ 0)]
  exact mul_div_mul_left _ _ hc

/-- The probability-mass formulation of Theorem A. -/
theorem odds_eq_classProbability_ratio :
    M.odds = M.comparisonGraph.classProbability M.comparisonWeight M.pins 0 /
      M.comparisonGraph.classProbability M.comparisonWeight M.pins M.lambda := by
  have hn : (∏ e, (1 + M.comparisonWeight e)) ≠ 0 :=
    ne_of_gt (Finset.prod_pos fun e _ => by linarith [M.comparisonWeight_pos e])
  rw [M.odds_eq_classMass_ratio]
  simp only [Graph.classProbability]
  rw [div_div_div_comm, div_self hn, div_one]

omit [Fintype V] in
/-- Theorem A on an arbitrary transcript, retaining precisely its visible factors. -/
theorem transcript_partition_eq_coefficient (S : M.Transcript) (i : Bit) :
    M.transcriptPartition S i = (M.restrict S).kappa *
      (2 : ℝ) ^ (M.restrict S).unpinnedComponents *
      ((M.restrict S).comparisonGraph.enumerator (M.restrict S).comparisonWeight
        (M.restrict S).pins).coeff (if i = 0 then 0 else (M.restrict S).lambda) :=
  (M.restrict S).partition_eq_coefficient i

omit [Fintype V] in
theorem transcript_odds_eq_classProbability_ratio (S : M.Transcript) :
    M.transcriptOdds S =
      (M.restrict S).comparisonGraph.classProbability (M.restrict S).comparisonWeight
        (M.restrict S).pins 0 /
      (M.restrict S).comparisonGraph.classProbability (M.restrict S).comparisonWeight
        (M.restrict S).pins (M.restrict S).lambda :=
  (M.restrict S).odds_eq_classProbability_ratio

end FactorModel
end FactorGraphDebate
