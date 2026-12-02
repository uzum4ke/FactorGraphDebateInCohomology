module

public import FactorGraphDebateInCohomology.GraphPaths

/-!
# Paths preserve multigraph connected components
-/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E : Type*} (K : Graph V E)

theorem component_eq_of_reachable {u v : V} (h : K.simpleGraph.Reachable u v) :
    K.component u = K.component v := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | @cons u v w hadj p ih =>
      have huv : K.component u = K.component v := by
        obtain ⟨_, e, he | he⟩ := hadj
        · simpa only [he.1, he.2] using K.component_src_eq_dst e
        · simpa only [he.1, he.2] using (K.component_src_eq_dst e).symm
      exact huv.trans ih

end FactorGraphDebate.Graph
