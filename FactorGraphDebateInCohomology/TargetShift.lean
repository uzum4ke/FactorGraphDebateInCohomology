module

public import FactorGraphDebateInCohomology.ModelEquivalence
public import FactorGraphDebateInCohomology.Game

/-!
# Shifting the target field

Multiplying the zero entry of the target's unary table shifts every transcript
log odds, and the optimal game value, by the same constant.
-/

@[expose] public section

namespace FactorGraphDebate.FactorModel

variable {V E : Type*} [Fintype V] [Fintype E] (M : FactorModel V E)

open Classical in
@[reducible] noncomputable def shiftField (a : ℝ) (ha : 0 < a) : FactorModel V E where
  graph := M.graph
  target := M.target
  unary v i := (if v = M.target ∧ i = 0 then a else 1) * M.unary v i
  pair := M.pair
  unary_pos v i := mul_pos (by split_ifs <;> positivity) (M.unary_pos v i)
  pair_pos := M.pair_pos

open Classical in
lemma shiftField_assignmentWeight (a : ℝ) (ha : 0 < a) (s : V → Bit) :
    (M.shiftField a ha).assignmentWeight s =
      (if s M.target = 0 then a else 1) * M.assignmentWeight s := by
  have h : (∏ v : V, if v = M.target ∧ s v = 0 then a else 1) =
      if s M.target = 0 then a else 1 := by
    rw [Finset.prod_eq_single M.target]
    · simp
    · intro v _ hv; simp [hv]
    · simp
  simp only [assignmentWeight, shiftField, Finset.prod_mul_distrib, h]
  ring

open Classical in
theorem shiftField_partition (a : ℝ) (ha : 0 < a) (i : Bit) :
    (M.shiftField a ha).partition i = (if i = 0 then a else 1) * M.partition i := by
  classical
  unfold partition
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  change (if s M.target = i then (M.shiftField a ha).assignmentWeight s else 0) = _
  by_cases h : s M.target = i
  · simp only [h, ite_true, M.shiftField_assignmentWeight, h]
  · simp only [h, ite_false, mul_zero]

theorem shiftField_odds (a : ℝ) (ha : 0 < a) :
    (M.shiftField a ha).odds = a * M.odds := by
  simp only [odds, M.shiftField_partition]
  norm_num
  ring

theorem shiftField_logOdds (a : ℝ) (ha : 0 < a) :
    (M.shiftField a ha).logOdds = Real.log a + M.logOdds := by
  unfold logOdds
  rw [M.shiftField_odds, Real.log_mul (ne_of_gt ha) (ne_of_gt M.odds_pos)]

noncomputable def shiftField_restrict_equivalence (a : ℝ) (ha : 0 < a) (S : M.Transcript) :
    Equivalence ((M.shiftField a ha).restrict S) ((M.restrict S).shiftField a ha) where
  vertex := Equiv.refl _
  edge := Equiv.refl _
  src _ := rfl
  dst _ := rfl
  target := rfl
  unary v i := by
    classical
    dsimp only [shiftField, restrict, Equiv.refl_apply]
    have h : v = (M.restrict S).target ↔ v.val = M.target := Subtype.ext_iff
    simp only [restrict] at h
    simp only [h]
  pair _ _ _ := rfl

theorem shiftField_transcriptLogOdds (a : ℝ) (ha : 0 < a) (S : M.Transcript) :
    (M.shiftField a ha).transcriptLogOdds S = Real.log a + M.transcriptLogOdds S := by
  let : Fintype ((M.shiftField a ha).VisibleEdge S) := Fintype.ofFinite _
  exact (M.shiftField_restrict_equivalence a ha S).logOdds.symm.trans
    ((M.restrict S).shiftField_logOdds a ha)

theorem shiftField_optimalLogOdds (a : ℝ) (ha : 0 < a) (h : ℕ) :
    (M.shiftField a ha).optimalLogOdds h = Real.log a + M.optimalLogOdds h := by
  classical
  have hp : (M.shiftField a ha).transcriptLogOdds =
      (fun S : M.Transcript => Real.log a + M.transcriptLogOdds S) := by
    funext S
    exact M.shiftField_transcriptLogOdds a ha S
  change RevelationGame.value M.target (M.shiftField a ha).transcriptLogOdds
    (2 * h) true (RevelationGame.initial M.target) = _
  rw [hp]
  exact RevelationGame.map_value M.target M.transcriptLogOdds (fun x => Real.log a + x)
    (fun _ _ hxy => by dsimp; linarith) _ _ _

end FactorGraphDebate.FactorModel
