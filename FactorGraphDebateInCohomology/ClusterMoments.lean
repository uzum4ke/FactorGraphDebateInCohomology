module

public import FactorGraphDebateInCohomology.ClusterCharacters

/-!
# Random-cluster representation of the endpoint correlation
-/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E : Type*} [Fintype V] [Fintype E] (K : Graph V E)

open Classical in
theorem cluster_indicator_moment (A : Finset E) (g t : V) :
    (∑ s : V → Bit, spin (s g + s t) * (if s ∈ K.clusterSpace A then 1 else 0)) =
      K.clusterMultiplicity A * K.clusterConnection A g t := by
  classical
  let : DecidableEq V := Classical.decEq _
  have ht (s : V → Bit) : spin (s g + s t) * (if s ∈ K.clusterSpace A then 1 else 0) =
      if s ∈ K.clusterSpace A then spin (s g + s t) else 0 := by
    split_ifs <;> simp
  simp_rw [ht]
  rw [← Finset.sum_filter]
  have he := Finset.sum_subtype (F := inferInstance) (p := fun s : V → Bit => s ∈ K.clusterSpace A) ((Finset.univ : Finset (V → Bit)).filter
    (fun s => s ∈ K.clusterSpace A)) (by simp) (fun s => spin (s g + s t))
  rw [he]
  exact K.cluster_character_sum A g t

open Classical in
theorem cluster_moment_expansion (v : E → ℝ) (g t : V) :
    (∑ s : V → Bit, spin (s g + s t) * K.clusterSpinWeight v s) =
      ∑ A : Finset E, K.clusterWeight v A * K.clusterConnection A g t := by
  classical
  let : DecidableEq V := Classical.decEq _
  simp_rw [K.clusterSpinWeight_expansion, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro A _
  have ht (s : V → Bit) : spin (s g + s t) *
      ((∏ e ∈ A, v e) * (if s ∈ K.clusterSpace A then 1 else 0)) =
      (∏ e ∈ A, v e) * (spin (s g + s t) * (if s ∈ K.clusterSpace A then 1 else 0)) := by ring
  simp_rw [ht]
  rw [← Finset.mul_sum, K.cluster_indicator_moment]
  unfold clusterWeight
  ring

end FactorGraphDebate.Graph
