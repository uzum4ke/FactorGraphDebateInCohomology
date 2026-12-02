module

public import FactorGraphDebateInCohomology.FactorModel

/-!
# Relabeling factor models

This transports pinned sums along explicit vertex and edge bijections. In
particular, restriction to the full transcript is equivalent to the original
model, rather than a second choice of full-disclosure payoff.
-/

@[expose] public section

namespace FactorGraphDebate.FactorModel

variable {V E W F : Type*}

structure Equivalence (M : FactorModel V E) (N : FactorModel W F) where
  vertex : V ≃ W
  edge : E ≃ F
  src : ∀ e, N.graph.src (edge e) = vertex (M.graph.src e)
  dst : ∀ e, N.graph.dst (edge e) = vertex (M.graph.dst e)
  target : vertex M.target = N.target
  unary : ∀ v i, N.unary (vertex v) i = M.unary v i
  pair : ∀ e i j, N.pair (edge e) i j = M.pair e i j

namespace Equivalence

variable {M : FactorModel V E} {N : FactorModel W F} (e : Equivalence M N)

def assignments : (V → Bit) ≃ (W → Bit) where
  toFun s := s ∘ e.vertex.symm
  invFun s := s ∘ e.vertex
  left_inv s := by funext v; simp
  right_inv s := by funext v; simp

variable [Fintype V] [Fintype E] [Fintype W] [Fintype F]

theorem assignmentWeight (s : V → Bit) :
    N.assignmentWeight (e.assignments s) = M.assignmentWeight s := by
  unfold FactorModel.assignmentWeight
  rw [← e.vertex.prod_comp, ← e.edge.prod_comp]
  simp [assignments, e.src, e.dst, e.unary, e.pair]

include e in
theorem partition (i : Bit) : N.partition i = M.partition i := by
  classical
  unfold FactorModel.partition
  rw [← e.assignments.sum_comp]
  apply Finset.sum_congr rfl
  intro s _
  have ht : e.assignments s N.target = s M.target := by
    simp [assignments, ← e.target]
  rw [ht, e.assignmentWeight]

include e in
theorem odds : N.odds = M.odds := by
  simp only [FactorModel.odds, e.partition]

include e in
theorem logOdds : N.logOdds = M.logOdds := by
  simp only [FactorModel.logOdds, e.odds]

end Equivalence

variable [Fintype V] [Fintype E] (M : FactorModel V E)

def fullTranscript : M.Transcript := ⟨Finset.univ, Finset.mem_univ _⟩

def fullEquivalence : Equivalence (M.restrict M.fullTranscript) M where
  vertex :=
    { toFun := Subtype.val
      invFun := fun v => ⟨v, Finset.mem_univ _⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  edge :=
    { toFun := Subtype.val
      invFun := fun e => ⟨e, Finset.mem_univ _, Finset.mem_univ _⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  src _ := rfl
  dst _ := rfl
  target := rfl
  unary _ _ := rfl
  pair _ _ _ := rfl

@[simp] theorem transcriptOdds_full : M.transcriptOdds M.fullTranscript = M.odds :=
  M.fullEquivalence.odds.symm

@[simp] theorem transcriptLogOdds_full : M.transcriptLogOdds M.fullTranscript = M.logOdds :=
  M.fullEquivalence.logOdds.symm

end FactorGraphDebate.FactorModel
