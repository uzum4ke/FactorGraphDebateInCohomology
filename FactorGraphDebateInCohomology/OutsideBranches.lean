module

public import FactorGraphDebateInCohomology.OutsidePaths

/-!
# Outside connected branches have at most one attachment to the path support
-/

@[expose] public section

namespace FactorGraphDebate.SimplePath

variable {V : Type*} {G : SimpleGraph V} {g t u v x y : V}

theorem outside_path_support (r : G.Walk u v) (hr : r.IsPath)
    (hu : vertexSupport G g t u) (hv : vertexSupport G g t v) (huv : u ≠ v)
    (havoid : ∀ x ∈ r.support, vertexSupport G g t x → x = u ∨ x = v) :
    ∀ x ∈ r.support, vertexSupport G g t x := by
  obtain ⟨p, hp, he⟩ := outside_path_relevant r hr hu hv huv havoid
  intro x hx
  rcases SimpleGraph.Walk.mem_support_iff_exists_mem_edges.mp hx with rfl | ⟨e, her, hxe⟩
  · exact hv
  · exact ⟨p, hp, SimpleGraph.Walk.mem_support_iff_exists_mem_edges.mpr
      (Or.inr ⟨e, he her, hxe⟩)⟩

theorem outside_attachment_unique (r : G.Walk x y)
    (hout : ∀ z ∈ r.support, ¬ vertexSupport G g t z)
    (hu : vertexSupport G g t u) (hv : vertexSupport G g t v)
    (hux : G.Adj u x) (hyv : G.Adj y v) : u = v := by
  classical
  by_contra huv
  let a := hux.toWalk
  let b := r.bypass
  let c := hyv.toWalk
  have hb : b.IsPath := r.bypass_isPath
  have hout' : ∀ z ∈ b.support, ¬ vertexSupport G g t z :=
    fun z hz => hout z (r.support_bypass_sublist_support.subset hz)
  have ha : a.IsPath := by simp [a, SimpleGraph.Adj.toWalk, SimpleGraph.Walk.isPath_def, hux.ne]
  have hc : c.IsPath := by simp [c, SimpleGraph.Adj.toWalk, SimpleGraph.Walk.isPath_def, hyv.ne]
  have hab : (a.append b).IsPath := by
    apply append_of_single_intersection a b ha hb
    intro z hza hzb
    have hza' : z = u ∨ z = x := by simpa [a, SimpleGraph.Adj.toWalk] using hza
    rcases hza' with he | he
    · subst z
      exact (hout' u hzb hu).elim
    · exact he
  have habc : ((a.append b).append c).IsPath := by
    apply append_of_single_intersection (a.append b) c hab hc
    intro z hz hzc
    have hzc' : z = y ∨ z = v := by simpa [c, SimpleGraph.Adj.toWalk] using hzc
    rcases hzc' with he | he
    · exact he
    · subst z
      rcases (SimpleGraph.Walk.mem_support_append_iff a b).mp hz with hz | hz
      · have hz' : v = u ∨ v = x := by simpa [a, SimpleGraph.Adj.toWalk] using hz
        rcases hz' with he | he
        · exact (huv he.symm).elim
        · exact (hout x r.start_mem_support (he ▸ hv)).elim
      · exact (hout' v hz hv).elim
  have havoid : ∀ z ∈ ((a.append b).append c).support,
      vertexSupport G g t z → z = u ∨ z = v := by
    intro z hz hP
    simp only [SimpleGraph.Walk.mem_support_append_iff] at hz
    rcases hz with (hz | hz) | hz
    · have hz' : z = u ∨ z = x := by simpa [a, SimpleGraph.Adj.toWalk] using hz
      rcases hz' with he | he
      · exact Or.inl he
      · subst z
        exact (hout x r.start_mem_support hP).elim
    · exact (hout' z hz hP).elim
    · have hz' : z = y ∨ z = v := by simpa [c, SimpleGraph.Adj.toWalk] using hz
      rcases hz' with he | he
      · subst z
        exact (hout y r.end_mem_support hP).elim
      · exact Or.inr he
  have hx : x ∈ ((a.append b).append c).support :=
    SimpleGraph.Walk.support_subset_support_append_left (a.append b) c
      (SimpleGraph.Walk.support_subset_support_append_right a b b.start_mem_support)
  exact hout x r.start_mem_support (outside_path_support _ habc hu hv huv havoid x hx)

end FactorGraphDebate.SimplePath
