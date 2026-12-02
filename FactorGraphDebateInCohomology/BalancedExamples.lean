module

public import FactorGraphDebateInCohomology.FactorSwitching
public import FactorGraphDebateInCohomology.Examples

/-! # The two balanced boundary examples -/

@[expose] public section

namespace FactorGraphDebate.Examples

open FactorModel

def balanced : FactorModel Bool Unit where
  graph := opening.graph
  target := false
  unary v i := if v then (if i = 0 then 2 else 1) else (if i = 0 then 3 else 1)
  pair _ i j := if i = j then 3 else 1
  unary_pos := by intro v i; cases v <;> dsimp <;> split_ifs <;> norm_num
  pair_pos := by intro e i j; split_ifs <;> norm_num

private def assignments : (Bool → Bit) ≃ Bit × Bit where
  toFun s := (s false, s true)
  invFun p b := if b then p.2 else p.1
  left_inv s := by funext b; cases b <;> rfl
  right_inv p := by cases p; rfl

theorem balanced_partition_zero : balanced.partition 0 = 21 := by
  classical
  let : DecidableEq Bool := Classical.decEq Bool
  unfold partition
  rw [← assignments.symm.sum_comp
    (fun s => if s balanced.target = 0 then balanced.assignmentWeight s else 0),
    Fintype.sum_prod_type, sum_bit]
  norm_num [sum_bit, assignments, assignmentWeight, balanced, opening, Fintype.prod_bool]

theorem balanced_partition_one : balanced.partition 1 = 5 := by
  classical
  let : DecidableEq Bool := Classical.decEq Bool
  unfold partition
  rw [← assignments.symm.sum_comp
    (fun s => if s balanced.target = 1 then balanced.assignmentWeight s else 0),
    Fintype.sum_prod_type, sum_bit]
  norm_num [sum_bit, assignments, assignmentWeight, balanced, opening, Fintype.prod_bool]

theorem balanced_full_odds : balanced.odds = 21 / 5 := by
  norm_num [odds, balanced_partition_zero, balanced_partition_one]

def balancedSingleton : balanced.Transcript := ⟨{false}, by simp [balanced]⟩

theorem balanced_singleton_odds : balanced.transcriptOdds balancedSingleton = 3 := by
  let : Unique balancedSingleton.val :=
    { default := ⟨balanced.target, balancedSingleton.property⟩
      uniq v := by apply Subtype.ext; simpa [balancedSingleton, balanced] using v.property }
  let : IsEmpty (balanced.VisibleEdge balancedSingleton) :=
    ⟨fun e => by simpa [balancedSingleton, balanced, opening] using e.property.2⟩
  change (balanced.restrict balancedSingleton).partition 0 /
    (balanced.restrict balancedSingleton).partition 1 = _
  rw [partition_unique, partition_unique]
  norm_num [restrict, balanced]

def targetSwitch : Bool → Bit := fun v => if v then 0 else 1

def balancedOpposite : FactorModel Bool Unit := balanced.switch targetSwitch

theorem balanced_opposite_full_odds : balancedOpposite.odds = 5 / 21 := by
  rw [balancedOpposite, balanced.switch_odds_target_one targetSwitch (by rfl), balanced_full_odds]
  norm_num

theorem balanced_opposite_singleton_odds :
    balancedOpposite.transcriptOdds balancedSingleton = 1 / 3 := by
  change (balanced.switch targetSwitch).transcriptOdds balancedSingleton = 1 / 3
  rw [balanced.switch_transcriptOdds_target_one targetSwitch (by rfl),
    balanced_singleton_odds]
  norm_num

end FactorGraphDebate.Examples
