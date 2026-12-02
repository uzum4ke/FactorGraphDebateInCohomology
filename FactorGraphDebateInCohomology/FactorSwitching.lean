module

public import FactorGraphDebateInCohomology.FactorModel
public import FactorGraphDebateInCohomology.BitAlgebra

/-! # Switching original binary table labels -/

@[expose] public section

namespace FactorGraphDebate.FactorModel

variable {V E : Type*} [Fintype V] [Fintype E] (M : FactorModel V E)

def switch (u : V → Bit) : FactorModel V E where
  graph := M.graph
  target := M.target
  unary v i := M.unary v (i + u v)
  pair e i j := M.pair e (i + u (M.graph.src e)) (j + u (M.graph.dst e))
  unary_pos v i := M.unary_pos v _
  pair_pos e i j := M.pair_pos e _ _

theorem switch_assignmentWeight (u : V → Bit) (s : V → Bit) :
    (M.switch u).assignmentWeight s = M.assignmentWeight (s + u) := rfl

theorem switch_partition (u : V → Bit) (i : Bit) :
    (M.switch u).partition i = M.partition (i + u M.target) := by
  classical
  let : DecidableEq V := Classical.decEq _
  unfold partition
  rw [← Equiv.sum_comp (Equiv.addRight u)
    (fun s => if s M.target = i + u M.target then M.assignmentWeight s else 0)]
  apply Finset.sum_congr rfl
  intro s _
  change (if s M.target = i then (M.switch u).assignmentWeight s else 0) =
    (if (s + u) M.target = i + u M.target then M.assignmentWeight (s + u) else 0)
  simp only [switch_assignmentWeight, Pi.add_apply, add_left_inj]

theorem switch_odds_target_zero (u : V → Bit) (hu : u M.target = 0) :
    (M.switch u).odds = M.odds := by
  simp only [odds, M.switch_partition, hu, add_zero]

theorem switch_odds_target_one (u : V → Bit) (hu : u M.target = 1) :
    (M.switch u).odds = M.odds⁻¹ := by
  simp only [odds, M.switch_partition, hu, zero_add, bit_add_self, inv_div]

theorem switch_transcriptOdds_target_one (u : V → Bit) (hu : u M.target = 1)
    (S : M.Transcript) : (M.switch u).transcriptOdds S = (M.transcriptOdds S)⁻¹ := by
  let : Fintype (M.VisibleEdge S) := M.instFintypeVisibleEdge S
  change ((M.restrict S).switch (fun v => u v.val)).odds = ((M.restrict S).odds)⁻¹
  exact (M.restrict S).switch_odds_target_one _ hu

end FactorGraphDebate.FactorModel
