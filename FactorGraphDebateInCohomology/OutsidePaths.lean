module

public import FactorGraphDebateInCohomology.LinksWithin

/-!
# A path between support vertices with its interior outside is itself relevant
-/

@[expose] public section

namespace FactorGraphDebate.SimplePath

variable {V : Type*} {G : SimpleGraph V} {g t u v : V}

def vertexSupport (G : SimpleGraph V) (g t x : V) : Prop :=
  ∃ p : G.Walk g t, p.IsPath ∧ x ∈ p.support

theorem support_links (hu : vertexSupport G g t u) (hv : vertexSupport G g t v)
    (huv : u ≠ v) : LinksWithin (G := G) (vertexSupport G g t) g t u v := by
  obtain ⟨p, hp, hup⟩ := hu
  obtain ⟨q, hq, hvq⟩ := hv
  rcases linksWithin_two_paths p q hp hq hup hvq huv with h | h
  · obtain ⟨h⟩ := h
    refine Or.inl ⟨h.mapPredicate ?_⟩
    intro x hx
    rcases hx with hx | hx
    · exact ⟨p, hp, hx⟩
    · exact ⟨q, hq, hx⟩
  · obtain ⟨h⟩ := h
    refine Or.inr ⟨h.mapPredicate ?_⟩
    intro x hx
    rcases hx with hx | hx
    · exact ⟨p, hp, hx⟩
    · exact ⟨q, hq, hx⟩

theorem append_between_links {P : V → Prop} (h : LinkPair (G := G) P g t u v)
    (r : G.Walk u v) (hr : r.IsPath)
    (havoid : ∀ x ∈ r.support, P x → x = u ∨ x = v) :
    ((h.left.append r).append h.right).IsPath := by
  have hleft : (h.left.append r).IsPath := by
    apply append_of_single_intersection h.left r h.left_path hr
    intro x hx hxr
    rcases havoid x hxr (h.left_within x hx) with he | he
    · exact he
    · subst x
      exact (h.disjoint hx h.right.start_mem_support).elim
  apply append_of_single_intersection (h.left.append r) h.right hleft h.right_path
  intro x hx hxr
  rcases (SimpleGraph.Walk.mem_support_append_iff h.left r).mp hx with hx | hx
  · exact (h.disjoint hx hxr).elim
  · rcases havoid x hx (h.right_within x hxr) with he | he
    · subst x
      exact (h.disjoint h.left.end_mem_support hxr).elim
    · exact he

theorem outside_path_relevant (r : G.Walk u v) (hr : r.IsPath)
    (hu : vertexSupport G g t u) (hv : vertexSupport G g t v) (huv : u ≠ v)
    (havoid : ∀ x ∈ r.support, vertexSupport G g t x → x = u ∨ x = v) :
    ∃ p : G.Walk g t, p.IsPath ∧ r.edges ⊆ p.edges := by
  rcases support_links hu hv huv with h | h
  · obtain ⟨h⟩ := h
    refine ⟨(h.left.append r).append h.right, append_between_links h r hr havoid, ?_⟩
    intro e he
    simp only [SimpleGraph.Walk.edges_append, List.mem_append]
    exact Or.inl (Or.inr he)
  · obtain ⟨h⟩ := h
    have hav : ∀ x ∈ r.reverse.support, vertexSupport G g t x → x = v ∨ x = u := by
      intro x hx hP
      exact (havoid x (by simpa using hx) hP).symm
    refine ⟨(h.left.append r.reverse).append h.right,
      append_between_links h r.reverse hr.reverse hav, ?_⟩
    intro e he
    simp only [SimpleGraph.Walk.edges_append, List.mem_append]
    exact Or.inl (Or.inr (by simpa using he))

end FactorGraphDebate.SimplePath
