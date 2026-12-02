module

public import FactorGraphDebateInCohomology.RandomCluster
public import FactorGraphDebateInCohomology.ComponentConnectivity

/-!
# Connection events are increasing in the selected edges
-/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E : Type*} [Fintype V] [Fintype E] (K : Graph V E)

lemma selected_component_mono {A B : Finset E} (hAB : A ⊆ B) {g t : V}
    (h : (K.restrictEdges (fun e => e ∈ A)).component g =
      (K.restrictEdges (fun e => e ∈ A)).component t) :
    (K.restrictEdges (fun e => e ∈ B)).component g =
      (K.restrictEdges (fun e => e ∈ B)).component t := by
  let f : Inclusion (K.restrictEdges (fun e => e ∈ A)) (K.restrictEdges (fun e => e ∈ B)) :=
    { vertex := id
      edge := fun e => ⟨e.val, hAB e.property⟩
      src _ := rfl
      dst _ := rfl }
  exact f.component_eq h

lemma clusterConnection_nonneg (A : Finset E) (g t : V) : 0 ≤ K.clusterConnection A g t := by
  classical
  unfold clusterConnection
  split_ifs <;> norm_num

lemma clusterConnection_le_one (A : Finset E) (g t : V) : K.clusterConnection A g t ≤ 1 := by
  classical
  unfold clusterConnection
  split_ifs <;> norm_num

lemma clusterConnection_mono (g t : V) : Monotone (fun A : Finset E => K.clusterConnection A g t) := by
  classical
  intro A B hAB
  by_cases hA : (K.restrictEdges (fun e => e ∈ A)).component g =
      (K.restrictEdges (fun e => e ∈ A)).component t
  · have hB := K.selected_component_mono hAB hA
    simp only [clusterConnection, ite_eq_left hA, ite_eq_left hB, le_refl]
  · have hnon := K.clusterConnection_nonneg B g t
    simpa only [clusterConnection, ite_eq_right hA] using hnon

end FactorGraphDebate.Graph
