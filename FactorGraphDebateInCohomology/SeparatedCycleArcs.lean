module

public import FactorGraphDebateInCohomology.CycleArcs

/-! # Complementary cycle arcs have disjoint interiors -/

@[expose] public section

namespace FactorGraphDebate.Graph.EdgeWalk

variable {V E : Type*} {K : Graph V E} {a b x y : V}

theorem IsPath.intersection {u v w : V} {p : K.EdgeWalk u v} {q : K.EdgeWalk v w}
    (hp : (p.append q).IsPath) (z : V) (hzp : z ∈ p.support) (hzq : z ∈ q.support) : z = v := by
  induction p with
  | nil => exact List.mem_singleton.mp hzp
  | cons e p ih =>
      obtain ⟨hn, ht⟩ := List.nodup_cons.mp hp
      rcases List.mem_cons.mp hzp with rfl | hzp
      · exact (hn ((mem_support_append p q _).mpr (Or.inr hzq))).elim
      · exact ih ht hzp hzq

theorem separated_arcs_ordered (α : E → Bit) (e : K.Step b a)
    (l : K.EdgeWalk a x) (m : K.EdgeWalk x y) (r : K.EdgeWalk y b)
    (hp : (l.append (m.append r)).IsPath) (hxy : x ≠ y) :
    ∃ A B : K.EdgeWalk x y, A.IsPath ∧ B.IsPath ∧
      (∀ z ∈ A.support, z ∈ (l.append (m.append r)).support) ∧
      (∀ z ∈ B.support, z ∈ (l.append (m.append r)).support) ∧
      A.parity α + B.parity α = α e.edge + (l.append (m.append r)).parity α ∧
      (∀ z ∈ A.support, z ∈ B.support → z = x ∨ z = y) := by
  have hl := hp.of_append_left
  have hm := hp.of_append_right.of_append_left
  have hr := hp.of_append_right.of_append_right
  have hdis := disjoint_outer_segment l m r hp hxy
  let B := l.reverse.append (.cons e.symm r.reverse)
  have hbr : (EdgeWalk.cons e.symm r.reverse).IsPath := by
    apply List.nodup_cons.mpr
    refine ⟨?_, hr.reverse⟩
    intro h
    exact hdis l.start_mem_support ((mem_support_reverse r a).mp h)
  have hB : B.IsPath := hl.reverse.append hbr (by
    intro z hz hz'
    have hzl := (mem_support_reverse l z).mp hz
    rcases List.mem_cons.mp hz' with hz' | hz'
    · exact hz'
    · exact (hdis hzl ((mem_support_reverse r z).mp hz')).elim)
  refine ⟨m, B, hm, hB, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact (mem_support_append l (m.append r) z).mpr
      (Or.inr ((mem_support_append m r z).mpr (Or.inl hz)))
  · intro z hz
    rcases (mem_support_append l.reverse (.cons e.symm r.reverse) z).mp hz with hz | hz
    · exact (mem_support_append l (m.append r) z).mpr (Or.inl ((mem_support_reverse l z).mp hz))
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact (l.append (m.append r)).start_mem_support
      · exact (mem_support_append l (m.append r) z).mpr
          (Or.inr ((mem_support_append m r z).mpr (Or.inr ((mem_support_reverse r z).mp hz))))
  · simp only [B, parity_append, parity_reverse, parity_cons, Step.symm]
    abel
  · intro z hzm hzb
    rcases (mem_support_append l.reverse (.cons e.symm r.reverse) z).mp hzb with hzl | hzr
    · exact Or.inl (hp.intersection z ((mem_support_reverse l z).mp hzl)
        ((mem_support_append m r z).mpr (Or.inl hzm)))
    · rcases List.mem_cons.mp hzr with hza | hzr
      · exact Or.inl (hp.intersection z (hza.symm ▸ l.start_mem_support)
          ((mem_support_append m r z).mpr (Or.inl hzm)))
      · exact Or.inr (hp.of_append_right.intersection z hzm ((mem_support_reverse r z).mp hzr))

theorem separated_cycle_arcs (α : E → Bit) (e : K.Step a b) (q : K.EdgeWalk b a)
    (hq : q.IsPath) (hx : x ∈ q.support) (hy : y ∈ q.support) (hxy : x ≠ y) :
    ∃ A B : K.EdgeWalk x y, A.IsPath ∧ B.IsPath ∧
      (∀ z ∈ A.support, z ∈ q.support) ∧ (∀ z ∈ B.support, z ∈ q.support) ∧
      A.parity α + B.parity α = α e.edge + q.parity α ∧
      (∀ z ∈ A.support, z ∈ B.support → z = x ∨ z = y) := by
  classical
  obtain ⟨l, r, he⟩ := q.split_at_vertex x hx
  subst q
  by_cases hyr : y ∈ r.support
  · obtain ⟨m, n, he⟩ := r.split_at_vertex y hyr
    subst r
    exact separated_arcs_ordered α e l m n hq hxy
  · have hyl : y ∈ l.support := ((mem_support_append l r y).mp hy).resolve_right hyr
    obtain ⟨m, n, he⟩ := l.split_at_vertex y hyl
    subst l
    have hp : (m.append (n.append r)).IsPath := by simpa only [append_assoc] using hq
    obtain ⟨A, B, hA, hB, hsA, hsB, hpar, hsep⟩ := separated_arcs_ordered α e m n r hp hxy.symm
    refine ⟨A.reverse, B.reverse, hA.reverse, hB.reverse, ?_, ?_, ?_, ?_⟩
    · intro z hz
      simpa only [append_assoc] using hsA z ((mem_support_reverse A z).mp hz)
    · intro z hz
      simpa only [append_assoc] using hsB z ((mem_support_reverse B z).mp hz)
    · simpa only [parity_reverse, parity_append, add_assoc] using hpar
    · intro z hz hz'
      exact (hsep z ((mem_support_reverse A z).mp hz) ((mem_support_reverse B z).mp hz')).symm

end FactorGraphDebate.Graph.EdgeWalk
