module

public import FactorGraphDebateInCohomology.EdgeWalkSubpaths
public import FactorGraphDebateInCohomology.AbsoluteBalance

/-! # Simple cycle balance suffices for every closed walk -/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E : Type*} (K : Graph V E)

/-- The tail of a simple cycle is a simple path. This convention includes
loops and two-edge cycles; a repeated edge in a backtrack has parity zero. -/
def CycleBalanced (α : E → Bit) : Prop :=
  ∀ (u v : V) (e : K.Step u v) (p : K.EdgeWalk v u), p.IsPath → α e.edge + p.parity α = 0

theorem exists_path_same_parity (α : E → Bit) (hα : K.CycleBalanced α)
    {u v : V} (p : K.EdgeWalk u v) :
    ∃ q : K.EdgeWalk u v, q.IsPath ∧ q.parity α = p.parity α := by
  classical
  induction p with
  | nil v => exact ⟨.nil v, by simp [EdgeWalk.IsPath, EdgeWalk.support], rfl⟩
  | @cons a b c e p ih =>
      obtain ⟨q, hq, hpar⟩ := ih
      by_cases ha : a ∈ q.support
      · obtain ⟨l, r, he⟩ := q.split_at_vertex a ha
        subst q
        have hl := hq.of_append_left
        have hr := hq.of_append_right
        have hcycle := hα a b e l hl
        refine ⟨r, hr, ?_⟩
        rw [EdgeWalk.parity_cons, ← hpar, EdgeWalk.parity_append, ← add_assoc, hcycle, zero_add]
      · exact ⟨.cons e q, List.nodup_cons.mpr ⟨ha, hq⟩, by rw [EdgeWalk.parity_cons,
          EdgeWalk.parity_cons, hpar]⟩

theorem cycleBalanced_iff_closedBalanced (α : E → Bit) :
    K.CycleBalanced α ↔ K.ClosedBalanced α := by
  constructor
  · intro h v p
    obtain ⟨q, hq, he⟩ := K.exists_path_same_parity α h p
    rw [hq.eq_nil] at he
    exact he.symm
  · intro h u v e p _
    exact h u (.cons e p)

theorem cycleBalanced_iff_absolute_zero (α : E → Bit) :
    K.CycleBalanced α ↔ K.classOf ∅ α = 0 :=
  (K.cycleBalanced_iff_closedBalanced α).trans (K.absolute_class_zero_iff_closedBalanced α).symm

end FactorGraphDebate.Graph
