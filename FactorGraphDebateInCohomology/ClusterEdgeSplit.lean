module

public import FactorGraphDebateInCohomology.ClusterInsertion
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! # Exact affine dependence on a single random-cluster edge weight -/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E : Type*} [Fintype V] [Fintype E] (K : Graph V E)

noncomputable def clusterJoinRatio (A : Finset E) (e : E) : ℝ :=
  (1 + K.clusterConnection A (K.src e) (K.dst e)) / 2

theorem clusterJoinRatio_bounds (A : Finset E) (e : E) :
    1 / 2 ≤ K.clusterJoinRatio A e ∧ K.clusterJoinRatio A e ≤ 1 := by
  have h0 := K.clusterConnection_nonneg A (K.src e) (K.dst e)
  have h1 := K.clusterConnection_le_one A (K.src e) (K.dst e)
  unfold clusterJoinRatio
  constructor <;> linarith

theorem clusterJoinRatio_mono (e : E) : Monotone (fun A : Finset E => K.clusterJoinRatio A e) := by
  intro A B h
  have hc := K.clusterConnection_mono (K.src e) (K.dst e) h
  unfold clusterJoinRatio
  linarith

open Classical in
theorem clusterWeight_update_of_not_mem (v : E → ℝ) (e : E) (x : ℝ) (A : Finset E)
    (he : e ∉ A) : K.clusterWeight (Function.update v e x) A = K.clusterWeight v A := by
  unfold clusterWeight
  congr 1
  exact Finset.prod_congr rfl fun f hf => Function.update_of_ne
    (show f ≠ e from fun h => he (h ▸ hf)) x v

open Classical in
theorem clusterWeight_update_zero_of_mem (v : E → ℝ) (e : E) (A : Finset E)
    (he : e ∈ A) : K.clusterWeight (Function.update v e 0) A = 0 := by
  unfold clusterWeight
  rw [Finset.prod_eq_zero he (Function.update_self e 0 v), mul_zero]

open Classical in
theorem clusterWeight_update_insert (v : E → ℝ) (e : E) (x : ℝ) (A : Finset E)
    (he : e ∉ A) :
    K.clusterWeight (Function.update v e x) (insert e A) =
      x * K.clusterWeight v A * K.clusterJoinRatio A e := by
  unfold clusterWeight
  rw [Finset.prod_insert he, Function.update_self, K.clusterMultiplicity_insert]
  have hp : (∏ f ∈ A, Function.update v e x f) = ∏ f ∈ A, v f :=
    Finset.prod_congr rfl fun f hf => Function.update_of_ne
      (show f ≠ e from fun h => he (h ▸ hf)) x v
  rw [hp]
  unfold clusterJoinRatio
  ring

open Classical in
theorem cluster_sum_zero_edge (v : E → ℝ) (e : E) (f : Finset E → ℝ) :
    (∑ A : Finset E, K.clusterWeight (Function.update v e 0) A * f A) =
      ∑ A ∈ (Finset.univ.erase e).powerset, K.clusterWeight v A * f A := by
  classical
  have hs : (Finset.univ.erase e).powerset =
      (Finset.univ : Finset (Finset E)).filter (fun A => e ∉ A) := by
    ext A
    simp [Finset.subset_erase]
  rw [hs, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro A _
  by_cases he : e ∈ A
  · rw [K.clusterWeight_update_zero_of_mem v e A he, if_neg (not_not.mpr he), zero_mul]
  · rw [K.clusterWeight_update_of_not_mem v e 0 A he, if_pos he]

open Classical in
/-- All weighted observables split into the edge-absent and edge-present terms. -/
theorem cluster_sum_update (v : E → ℝ) (e : E) (x : ℝ) (f : Finset E → ℝ) :
    (∑ A : Finset E, K.clusterWeight (Function.update v e x) A * f A) =
      (∑ A : Finset E, K.clusterWeight (Function.update v e 0) A * f A) +
        x * ∑ A : Finset E, K.clusterWeight (Function.update v e 0) A *
          (K.clusterJoinRatio A e * f (insert e A)) := by
  classical
  rw [K.cluster_sum_zero_edge v e f, K.cluster_sum_zero_edge v e
    (fun A => K.clusterJoinRatio A e * f (insert e A))]
  conv_lhs =>
    rw [show (Finset.univ : Finset (Finset E)) = (Finset.univ : Finset E).powerset by simp,
      ← Finset.insert_erase (Finset.mem_univ e),
      Finset.sum_powerset_insert (Finset.notMem_erase e _)]
  rw [Finset.mul_sum]
  simp_rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro A hA
  have he : e ∉ A := fun he => Finset.notMem_erase e Finset.univ
    ((Finset.mem_powerset.mp hA) he)
  rw [K.clusterWeight_update_of_not_mem v e x A he,
    K.clusterWeight_update_insert v e x A he]
  ring

end FactorGraphDebate.Graph
