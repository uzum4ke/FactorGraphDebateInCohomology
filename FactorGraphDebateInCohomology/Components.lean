module

public import FactorGraphDebateInCohomology.FactorModel

/-!
# Cancellation of detached factor components
-/

@[expose] public section

namespace FactorGraphDebate
namespace FactorModel

variable {V E W F : Type*}

/-- Disjoint union, keeping the target of the first model. -/
def disjointUnion (M : FactorModel V E) (N : FactorModel W F) :
    FactorModel (V ⊕ W) (E ⊕ F) where
  graph :=
    { src := Sum.elim (Sum.inl ∘ M.graph.src) (Sum.inr ∘ N.graph.src)
      dst := Sum.elim (Sum.inl ∘ M.graph.dst) (Sum.inr ∘ N.graph.dst)
      loopless := by
        intro e h
        cases e with
        | inl e => exact M.graph.loopless e (Sum.inl.inj h)
        | inr e => exact N.graph.loopless e (Sum.inr.inj h)
      simple := by
        intro e f h
        cases e <;> cases f
        · apply congrArg Sum.inl
          apply M.graph.simple
          simpa using h
        · simp at h
        · simp at h
        · apply congrArg Sum.inr
          apply N.graph.simple
          simpa using h }
  target := Sum.inl M.target
  unary := Sum.elim M.unary N.unary
  pair := Sum.elim M.pair N.pair
  unary_pos := by intro v i; cases v <;> simp [M.unary_pos, N.unary_pos]
  pair_pos := by intro e i j; cases e <;> simp [M.pair_pos, N.pair_pos]

variable [Fintype V] [Fintype E] [Fintype W] [Fintype F]
  (M : FactorModel V E) (N : FactorModel W F)

lemma disjointUnion_assignmentWeight (s : V ⊕ W → Bit) :
    (M.disjointUnion N).assignmentWeight s =
      M.assignmentWeight (s ∘ Sum.inl) * N.assignmentWeight (s ∘ Sum.inr) := by
  simp only [assignmentWeight, disjointUnion, Fintype.prod_sum_type, Sum.elim_inl,
    Sum.elim_inr, Function.comp_apply]
  ring

private def sumAssignmentEquiv : (V ⊕ W → Bit) ≃ (V → Bit) × (W → Bit) where
  toFun s := (s ∘ Sum.inl, s ∘ Sum.inr)
  invFun p := Sum.elim p.1 p.2
  left_inv s := by funext v; cases v <;> rfl
  right_inv p := rfl

open Classical in
/-- A detached component multiplies both pinned sums by its unpinned sum. -/
theorem disjointUnion_partition (i : Bit) :
    (M.disjointUnion N).partition i = M.partition i * ∑ s : W → Bit, N.assignmentWeight s := by
  classical
  let : DecidableEq (V ⊕ W) := Classical.decEq _
  unfold partition
  change (∑ s : V ⊕ W → Bit, if s (Sum.inl M.target) = i then
    (M.disjointUnion N).assignmentWeight s else 0) = _
  rw [← (sumAssignmentEquiv (V := V) (W := W)).symm.sum_comp
    (fun s => if s (Sum.inl M.target) = i then
      (M.disjointUnion N).assignmentWeight s else 0), Fintype.sum_prod_type,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  change (∑ y : W → Bit, if s M.target = i then
    (M.disjointUnion N).assignmentWeight (Sum.elim s y) else 0) = _
  simp only [disjointUnion_assignmentWeight, Sum.elim_comp_inl, Sum.elim_comp_inr]
  by_cases h : s M.target = i
  · simp only [h, ite_true, ← Finset.mul_sum]
  · simp only [h, ite_false, Finset.sum_const_zero, zero_mul]

theorem disjointUnion_odds : (M.disjointUnion N).odds = M.odds := by
  classical
  have hc : (∑ s : W → Bit, N.assignmentWeight s) ≠ 0 := by
    apply ne_of_gt
    exact Finset.sum_pos (fun s _ => N.assignmentWeight_pos s) Finset.univ_nonempty
  simp only [odds, M.disjointUnion_partition N]
  exact mul_div_mul_right _ _ hc

end FactorModel
end FactorGraphDebate
