module

public import FactorGraphDebateInCohomology.EdgeWalkSubpaths

/-! # Reversing paths and taking first contact with a vertex set -/

@[expose] public section

namespace FactorGraphDebate.Graph.EdgeWalk

variable {V E : Type*} {K : Graph V E} {u v w : V}

theorem support_reverse (p : K.EdgeWalk u v) : p.reverse.support = p.support.reverse := by
  induction p with
  | nil => simp [reverse, support]
  | @cons a b c e p ih =>
      obtain ⟨xs, hxs⟩ : ∃ xs, p.support = b :: xs := by cases p <;> exact ⟨_, rfl⟩
      rw [reverse, support_append, ih]
      simp [support, hxs, List.reverse_cons]

theorem IsPath.reverse {p : K.EdgeWalk u v} (hp : p.IsPath) : p.reverse.IsPath := by
  unfold IsPath
  rw [support_reverse]
  exact List.nodup_reverse.mpr hp

theorem mem_support_reverse (p : K.EdgeWalk u v) (x : V) :
    x ∈ p.reverse.support ↔ x ∈ p.support := by rw [support_reverse, List.mem_reverse]

/-- The first contact retains a simple prefix whose interior avoids the set. -/
theorem first_contact (p : K.EdgeWalk u v) (C : V → Prop) (hv : C v) :
    ∃ (a : V) (l : K.EdgeWalk u a) (r : K.EdgeWalk a v),
      C a ∧ p = l.append r ∧ ∀ x ∈ l.support, x ≠ a → ¬C x := by
  classical
  induction p with
  | nil a =>
      exact ⟨a, .nil a, .nil a, hv, rfl, by
        intro x hx hxa
        exact (hxa (List.mem_singleton.mp hx)).elim⟩
  | @cons a b c e p ih =>
      by_cases ha : C a
      · exact ⟨a, .nil a, .cons e p, ha, rfl, by
          intro x hx hxa
          exact (hxa (List.mem_singleton.mp hx)).elim⟩
      · obtain ⟨d, l, r, hd, hp, hav⟩ := ih hv
        refine ⟨d, .cons e l, r, hd, by rw [hp]; rfl, ?_⟩
        intro x hx hxd
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ha
        · exact hav x hx hxd

end FactorGraphDebate.Graph.EdgeWalk
