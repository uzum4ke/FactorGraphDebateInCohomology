module

public import FactorGraphDebateInCohomology.MaskedModels
public import FactorGraphDebateInCohomology.Revelation
public import Mathlib.Tactic.FinCases
public import FactorGraphDebateInCohomology.ProperGame
public import FactorGraphDebateInCohomology.GameBudget

/-! # The four-cycle whose verdict reverses only when the cycle closes -/

@[expose] public section

namespace FactorGraphDebate.Examples

open FactorModel

def fourCycle : FactorModel (Fin 4) (Fin 4) where
  graph :=
    { src := ![0, 1, 2, 0]
      dst := ![1, 2, 3, 3]
      loopless := by intro e; fin_cases e <;> decide
      simple := by intro e f h; fin_cases e <;> fin_cases f <;> simp_all }
  target := 0
  unary v i := if v = 0 then (if i = 0 then 30 else 29) else 1
  pair e i j := if e = 3 then
      (if i = 0 then (if j = 0 then 7 else 1) else (if j = 0 then 3 else 5))
    else if e = 1 then (if i = j then 1 else 3) else (if i = j then 3 else 1)
  unary_pos := by intro v i; split_ifs <;> norm_num
  pair_pos := by intro e i j; split_ifs <;> norm_num

private def fourAssignments : (Fin 4 → Bit) ≃ Bit × Bit × Bit × Bit where
  toFun s := (s 0, s 1, s 2, s 3)
  invFun x v := if v = 0 then x.1 else if v = 1 then x.2.1 else if v = 2 then x.2.2.1 else x.2.2.2
  left_inv s := by funext v; fin_cases v <;> rfl
  right_inv x := by rcases x with ⟨a, b, c, d⟩; rfl

private theorem partition_four_sum {E : Type*} [Fintype E]
    (M : FactorModel (Fin 4) E) (ht : M.target = 0) (i : Bit) :
    M.partition i = ∑ a : Bit, ∑ b : Bit, ∑ c : Bit, ∑ d : Bit,
      if a = i then M.assignmentWeight (fourAssignments.symm (a, b, c, d)) else 0 := by
  classical
  let : DecidableEq (Fin 4) := Classical.decEq _
  unfold partition
  rw [← fourAssignments.symm.sum_comp]
  simp_rw [Fintype.sum_prod_type]
  simp only [ht]
  rfl

theorem fourCycle_partitions : fourCycle.partition 0 = 6960 ∧ fourCycle.partition 1 = 7192 := by
  constructor <;> rw [partition_four_sum fourCycle rfl] <;>
    norm_num [sum_bit, assignmentWeight, fourAssignments, fourCycle, Fin.prod_univ_succ]

theorem fourCycle_full_odds : fourCycle.odds = 30 / 31 := by
  norm_num [odds, fourCycle_partitions.1, fourCycle_partitions.2]

theorem fourCycle_masked_proper_odds (S : Finset (Fin 4)) (h0 : 0 ∈ S) (hS : S ≠ Finset.univ) :
    (fourCycle.masked S).odds = 30 / 29 := by
  have hU : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  rw [hU] at hS
  unfold odds
  rw [partition_four_sum (fourCycle.masked S) rfl, partition_four_sum (fourCycle.masked S) rfl]
  fin_cases S <;> (try norm_num at h0) <;> (try norm_num at hS) <;>
    norm_num [sum_bit, assignmentWeight, fourAssignments, fourCycle, masked,
      Fin.prod_univ_succ]
  exact (hS (by decide)).elim

theorem fourCycle_proper_odds (S : fourCycle.Transcript) (hS : S.val ≠ Finset.univ) :
    fourCycle.transcriptOdds S = 30 / 29 := by
  rw [← fourCycle.masked_odds S]
  exact fourCycle_masked_proper_odds S.val S.property hS

theorem fourCycle_reveal_multiplier (S : fourCycle.Transcript) (hS : S.val ≠ Finset.univ) :
    fourCycle.extensionProbability S fourCycle.fullTranscript 0 /
      fourCycle.extensionProbability S fourCycle.fullTranscript 1 = 29 / 31 := by
  rw [← fourCycle.revelation_law, fourCycle.transcriptOdds_full,
    fourCycle_full_odds, fourCycle_proper_odds S hS]
  norm_num

theorem fourCycle_game_one : fourCycle.optimalOdds 1 = 30 / 29 := by
  classical
  let : DecidableEq (Fin 4) := Classical.decEq _
  unfold optimalOdds RevelationGame.val
  apply RevelationGame.value_eq_of_proper_constant
  · exact fourCycle_proper_odds
  · rw [RevelationGame.unused_initial_card]
    decide

theorem fourCycle_game_discrepancy : fourCycle.optimalOdds 1 / fourCycle.odds = 31 / 29 := by
  rw [fourCycle_game_one, fourCycle_full_odds]
  norm_num

def symmetricFourCycle (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : FactorModel (Fin 4) (Fin 4) where
  graph := fourCycle.graph
  target := 0
  unary := fourCycle.unary
  pair e i j := if e = 3 then (if i = j then a else b) else fourCycle.pair e i j
  unary_pos := fourCycle.unary_pos
  pair_pos := by intro e i j; split_ifs; exact ha; exact hb; exact fourCycle.pair_pos e i j

theorem symmetricFourCycle_full_odds (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (symmetricFourCycle a b ha hb).odds = 30 / 29 := by
  have h0 : (symmetricFourCycle a b ha hb).partition 0 = 30 * 4 * (7 * a + 9 * b) := by
    rw [partition_four_sum _ rfl]
    norm_num [sum_bit, assignmentWeight, fourAssignments, symmetricFourCycle, fourCycle,
      Fin.prod_univ_succ]
    <;> ring
  have h1 : (symmetricFourCycle a b ha hb).partition 1 = 29 * 4 * (7 * a + 9 * b) := by
    rw [partition_four_sum _ rfl]
    norm_num [sum_bit, assignmentWeight, fourAssignments, symmetricFourCycle, fourCycle,
      Fin.prod_univ_succ]
    <;> ring
  rw [odds, h0, h1]
  have hp : 7 * a + 9 * b ≠ 0 := by positivity
  field_simp
  <;> ring

end FactorGraphDebate.Examples
