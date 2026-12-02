module

public import FactorGraphDebateInCohomology.EdgeWalkCuts
public import FactorGraphDebateInCohomology.ClusterConnectivity

/-! # Every edge of an edge-labelled simple pin path is pivotal -/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E : Type*} [Fintype V] [Fintype E] (K : Graph V E)

open Classical in
theorem EdgeWalk.selected_connected {g t : V} (p : K.EdgeWalk g t) (A : Finset E)
    (hA : ∀ e ∈ p.edges, e ∈ A) :
    (K.restrictEdges (fun e => e ∈ A)).component g =
      (K.restrictEdges (fun e => e ∈ A)).component t := by
  classical
  induction p with
  | nil => rfl
  | @cons a b c f p ih =>
      have he := hA f.edge (by simp [EdgeWalk.edges])
      have hs := (K.restrictEdges (fun e => e ∈ A)).component_src_eq_dst ⟨f.edge, he⟩
      have hab : (K.restrictEdges (fun e => e ∈ A)).component a =
          (K.restrictEdges (fun e => e ∈ A)).component b := by
        rcases f.ends with hf | hf
        · simpa only [restrictEdges, hf.1, hf.2] using hs
        · simpa only [restrictEdges, hf.1, hf.2] using hs.symm
      exact hab.trans (ih fun e he => hA e (List.mem_cons_of_mem _ he))

open Classical in
theorem outer_path_pivotal {g u v t : V} (l : K.EdgeWalk g u) (f : K.Step u v)
    (r : K.EdgeWalk v t) (hp : (l.append (.cons f r)).IsPath) :
    let A := (l.append (.cons f r)).edges.toFinset.erase f.edge
    K.clusterConnection A g t = 0 ∧ K.clusterConnection (insert f.edge A) g t = 1 := by
  classical
  let p := l.append (.cons f r)
  let A := p.edges.toFinset.erase f.edge
  change K.clusterConnection A g t = 0 ∧ K.clusterConnection (insert f.edge A) g t = 1
  let c : V → Bit := fun x => if x ∈ l.support then 0 else 1
  have hg : c g = 0 := ite_eq_left l.start_mem_support
  have hdis := EdgeWalk.disjoint_outer l f r hp
  have ht : c t = 1 := ite_eq_right (fun h => hdis h r.end_mem_support)
  have hflat : ∀ e ∈ A, c (K.src e) = c (K.dst e) := by
    intro e he
    obtain ⟨hne, hemem⟩ := Finset.mem_erase.mp he
    have hcases : e ∈ l.edges ∨ e = f.edge ∨ e ∈ r.edges := by
      simpa only [p, EdgeWalk.edges_append, EdgeWalk.edges, List.mem_toFinset,
        List.mem_append, List.mem_cons] using hemem
    rcases hcases with he | he | he
    · obtain ⟨hs, hd⟩ := l.endpoints_mem_support he
      simp only [c, ite_eq_left hs, ite_eq_left hd]
    · exact (hne he).elim
    · obtain ⟨hs, hd⟩ := r.endpoints_mem_support he
      have hs' : K.src e ∉ l.support := fun h => hdis h hs
      have hd' : K.dst e ∉ l.support := fun h => hdis h hd
      simp only [c, ite_eq_right hs', ite_eq_right hd']
  constructor
  · have hne : (K.restrictEdges (fun e => e ∈ A)).component g ≠
        (K.restrictEdges (fun e => e ∈ A)).component t := by
      intro h
      have he := (K.restrictEdges (fun e => e ∈ A)).eq_of_component_eq c
        (fun e => hflat e.val e.property) h
      rw [hg, ht] at he
      exact zero_ne_one he
    exact ite_eq_right hne
  · have hc := EdgeWalk.selected_connected K p (insert f.edge A) (by
      intro e he
      by_cases h : e = f.edge
      · exact Finset.mem_insert.mpr (Or.inl h)
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h, List.mem_toFinset.mpr he⟩))
    exact ite_eq_left hc

open Classical in
theorem EdgeWalk.path_pivotal {g t : V} (p : K.EdgeWalk g t) (hp : p.IsPath)
    (e : E) (he : e ∈ p.edges) :
    let A := p.edges.toFinset.erase e
    K.clusterConnection A g t = 0 ∧ K.clusterConnection (insert e A) g t = 1 := by
  classical
  obtain ⟨u, v, l, f, r, hf, heq⟩ := p.split_at_edge he
  subst p
  simpa only [hf] using K.outer_path_pivotal l f r hp

end FactorGraphDebate.Graph
