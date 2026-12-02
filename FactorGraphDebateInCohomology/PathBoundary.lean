module

public import FactorGraphDebateInCohomology.NoOutsideConnections
public import FactorGraphDebateInCohomology.BoundaryCancellation

/-!
# The relative boundary of the discarded graph
-/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E : Type*} [Fintype V] (K : Graph V E)

noncomputable def pathBoundary (g t : V) : Finset V := by
  classical
  exact Finset.univ.filter (SimplePath.vertexSupport K.simpleGraph g t)

@[simp] theorem mem_pathBoundary (g t x : V) :
    x ∈ K.pathBoundary g t ↔ SimplePath.vertexSupport K.simpleGraph g t x := by
  classical
  simp [pathBoundary]

theorem pathBoundary_src {g t : V} {e : E} (he : K.OnPinPath g t e) :
    K.src e ∈ K.pathBoundary g t := by
  obtain ⟨p, hp, he⟩ := he
  apply (K.mem_pathBoundary g t _).2
  exact ⟨p, hp, SimpleGraph.Walk.mem_support_iff_exists_mem_edges.mpr
    (Or.inr ⟨s(K.src e, K.dst e), he, by simp⟩)⟩

theorem pathBoundary_dst {g t : V} {e : E} (he : K.OnPinPath g t e) :
    K.dst e ∈ K.pathBoundary g t := by
  obtain ⟨p, hp, he⟩ := he
  apply (K.mem_pathBoundary g t _).2
  exact ⟨p, hp, SimpleGraph.Walk.mem_support_iff_exists_mem_edges.mpr
    (Or.inr ⟨s(K.src e, K.dst e), he, by simp⟩)⟩

theorem outsideGraph_le (g t : V) :
    (K.restrictEdges (fun e => ¬ K.OnPinPath g t e)).simpleGraph ≤ K.simpleGraph := by
  rintro u v ⟨hne, e, he⟩
  exact ⟨hne, e.val, he⟩

theorem outsideGraph_no_pin_path (g t : V) {u v : V}
    (h : (K.restrictEdges (fun e => ¬ K.OnPinPath g t e)).simpleGraph.Adj u v) :
    ¬ ∃ p : K.simpleGraph.Walk g t, p.IsPath ∧ s(u, v) ∈ p.edges := by
  rintro ⟨p, hp, he⟩
  obtain ⟨_, e, hef | hef⟩ := h
  · exact e.property ⟨p, hp, by simpa only [← hef.1, ← hef.2, restrictEdges] using he⟩
  · apply e.property
    refine ⟨p, hp, ?_⟩
    simpa only [← hef.1, ← hef.2, restrictEdges, Sym2.eq_swap] using he

/-- Every discarded component meets the path boundary in at most one vertex. -/
theorem outsideGraph_boundary_injective (g t : V) :
    Function.Injective (fun v : K.pathBoundary g t =>
      (K.restrictEdges (fun e => ¬ K.OnPinPath g t e)).component v.val) := by
  intro u v he
  apply Subtype.ext
  apply SimplePath.eq_of_outside_reachable (K.outsideGraph_le g t)
    (fun h => K.outsideGraph_no_pin_path g t h)
    ((K.mem_pathBoundary g t _).mp u.property) ((K.mem_pathBoundary g t _).mp v.property)
  exact (K.restrictEdges (fun e => ¬ K.OnPinPath g t e)).reachable_of_component_eq he

end FactorGraphDebate.Graph
