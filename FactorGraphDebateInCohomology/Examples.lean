module

public import FactorGraphDebateInCohomology.FactorModel
public import Mathlib.Tactic.NormNum

/-!
# Exact checks of the manuscript's opening example
-/

@[expose] public section

namespace FactorGraphDebate.Examples

open FactorModel
/-- `false` is the target and `true` its neighbour. -/
def opening : FactorModel Bool Unit where
  graph :=
    { src := fun _ => false
      dst := fun _ => true
      loopless := by intro e; decide
      simple := by intro e f _; exact Subsingleton.elim e f }
  target := false
  unary v i := if v then (if i = 0 then 3 else 1) else (if i = 0 then 3 else 4)
  pair _ i j := if i = j then 3 else 1
  unary_pos := by intro v i; cases v <;> dsimp <;> split_ifs <;> norm_num
  pair_pos := by intro e i j; split_ifs <;> norm_num

private def boolAssignmentEquiv : (Bool → Bit) ≃ Bit × Bit where
  toFun s := (s false, s true)
  invFun p b := if b then p.2 else p.1
  left_inv s := by funext b; cases b <;> rfl
  right_inv p := by cases p; rfl

lemma opening_partition_zero : opening.partition 0 = 30 := by
  classical
  let : DecidableEq Bool := Classical.decEq Bool
  unfold partition
  rw [← boolAssignmentEquiv.symm.sum_comp
    (fun s => if s opening.target = 0 then opening.assignmentWeight s else 0),
    Fintype.sum_prod_type, sum_bit]
  norm_num [sum_bit, boolAssignmentEquiv, assignmentWeight, opening, Fintype.prod_bool]

lemma opening_partition_one : opening.partition 1 = 24 := by
  classical
  let : DecidableEq Bool := Classical.decEq Bool
  unfold partition
  rw [← boolAssignmentEquiv.symm.sum_comp
    (fun s => if s opening.target = 1 then opening.assignmentWeight s else 0),
    Fintype.sum_prod_type, sum_bit]
  norm_num [sum_bit, boolAssignmentEquiv, assignmentWeight, opening, Fintype.prod_bool]

theorem opening_full_odds : opening.odds = 5 / 4 := by
  norm_num [odds, opening_partition_zero, opening_partition_one]

def openingSingleton : opening.Transcript := ⟨{false}, by simp [opening]⟩

theorem opening_singleton_odds : opening.transcriptOdds openingSingleton = 3 / 4 := by
  let : Unique openingSingleton.val :=
    { default := ⟨opening.target, openingSingleton.property⟩
      uniq v := by
        apply Subtype.ext
        simpa [openingSingleton, opening] using v.property }
  let : IsEmpty (opening.VisibleEdge openingSingleton) :=
    ⟨fun e => by simpa [openingSingleton, opening] using e.property.2⟩
  change (opening.restrict openingSingleton).partition 0 /
    (opening.restrict openingSingleton).partition 1 = _
  rw [partition_unique, partition_unique]
  norm_num [restrict, opening]

end FactorGraphDebate.Examples
