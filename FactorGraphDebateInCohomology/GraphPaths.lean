module

public import FactorGraphDebateInCohomology.PathSupport
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Connectivity in the multigraph and its underlying simple graph
-/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E : Type*} (K : Graph V E)

theorem reachable_of_component_eq {u v : V} (h : K.component u = K.component v) :
    K.simpleGraph.Reachable u v := by
  apply SimpleGraph.ConnectedComponent.exact
  apply K.eq_of_component_eq K.simpleGraph.connectedComponentMk _ h
  intro e
  by_cases he : K.src e = K.dst e
  · rw [he]
  · apply SimpleGraph.ConnectedComponent.sound
    apply SimpleGraph.Adj.reachable
    exact ⟨he, e, Or.inl ⟨rfl, rfl⟩⟩

end FactorGraphDebate.Graph
