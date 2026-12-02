module

public import FactorGraphDebateInCohomology.WalkPrimitives

/-! # Cuts and disjoint outer segments of edge-labelled simple paths -/

@[expose] public section

namespace FactorGraphDebate.Graph.EdgeWalk

variable {V E : Type*} {K : Graph V E} {u v w x : V}

@[simp] theorem start_mem_support (p : K.EdgeWalk u v) : u ∈ p.support := by
  cases p <;> simp [support]

@[simp] theorem end_mem_support (p : K.EdgeWalk u v) : v ∈ p.support := by
  induction p with
  | nil => simp [support]
  | cons e p ih => simp [support, ih]

theorem support_append (p : K.EdgeWalk u v) (q : K.EdgeWalk v w) :
    (p.append q).support = p.support.dropLast ++ q.support := by
  induction p with
  | nil => simp [append, support]
  | cons e p ih =>
      have hn : p.support ≠ [] := List.ne_nil_of_mem p.start_mem_support
      simp only [append, support, ih, List.dropLast_cons_of_ne_nil hn, List.cons_append]

theorem mem_support_append (p : K.EdgeWalk u v) (q : K.EdgeWalk v w) (a : V) :
    a ∈ (p.append q).support ↔ a ∈ p.support ∨ a ∈ q.support := by
  induction p with
  | nil => simp only [append, support, List.mem_singleton]; constructor
           · exact Or.inr
           · rintro (rfl | h); exact q.start_mem_support; exact h
  | cons e p ih => simp only [append, support, List.mem_cons, ih, or_assoc]

theorem endpoints_mem_support {e : E} (p : K.EdgeWalk u v) (he : e ∈ p.edges) :
    K.src e ∈ p.support ∧ K.dst e ∈ p.support := by
  induction p with
  | nil => simp [edges] at he
  | @cons a b c f p ih =>
      rcases List.mem_cons.mp he with rfl | he
      · have hb := p.start_mem_support
        rcases f.ends with hf | hf
        · exact ⟨by simp only [support, hf.1, List.mem_cons, true_or],
            List.mem_cons_of_mem _ (by simpa only [hf.2] using hb)⟩
        · exact ⟨List.mem_cons_of_mem _ (by simpa only [hf.1] using hb),
            by simp only [support, hf.2, List.mem_cons, true_or]⟩
      · obtain ⟨hs, ht⟩ := ih he
        exact ⟨List.mem_cons_of_mem _ hs, List.mem_cons_of_mem _ ht⟩

theorem split_at_edge {e : E} (p : K.EdgeWalk u v) (he : e ∈ p.edges) :
    ∃ (a b : V) (l : K.EdgeWalk u a) (f : K.Step a b) (r : K.EdgeWalk b v),
      f.edge = e ∧ p = l.append (.cons f r) := by
  induction p with
  | nil => simp [edges] at he
  | @cons a b c f p ih =>
      rcases List.mem_cons.mp he with hf | he
      · exact ⟨a, b, .nil a, f, p, hf.symm, rfl⟩
      · obtain ⟨d, d', l, f', r, hf, hp⟩ := ih he
        exact ⟨d, d', .cons f l, f', r, hf, by rw [hp]; rfl⟩

/-- Removing an edge of a simple path separates its two outer segments. -/
theorem disjoint_outer (l : K.EdgeWalk u v) (e : K.Step v w) (r : K.EdgeWalk w x)
    (hp : (l.append (.cons e r)).IsPath) : l.support.Disjoint r.support := by
  induction l with
  | nil a =>
      intro z hz hz'
      have he : z = a := List.mem_singleton.mp hz
      exact (List.nodup_cons.mp hp).1 (he ▸ hz')
  | @cons a b c f l ih =>
      have hp' : (l.append (.cons e r)).IsPath := (List.nodup_cons.mp hp).2
      have hnot : a ∉ r.support := fun h => (List.nodup_cons.mp hp).1
        ((mem_support_append l (.cons e r) a).mpr (Or.inr (List.mem_cons_of_mem _ h)))
      exact List.disjoint_cons_left.mpr ⟨hnot, ih e hp'⟩

end FactorGraphDebate.Graph.EdgeWalk
