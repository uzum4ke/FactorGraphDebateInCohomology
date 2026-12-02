module

public import FactorGraphDebateInCohomology.ClusterMoments
public import FactorGraphDebateInCohomology.ClusterConnectivity

/-! # Adding one equality constraint to a cluster -/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E : Type*} [Fintype V] [Fintype E] (K : Graph V E)

open Classical in
theorem clusterMultiplicity_insert (A : Finset E) (e : E) :
    K.clusterMultiplicity (insert e A) =
      K.clusterMultiplicity A * (1 + K.clusterConnection A (K.src e) (K.dst e)) / 2 := by
  classical
  let : DecidableEq V := Classical.decEq _
  have hp (s : V → Bit) :
      (if s ∈ K.clusterSpace (insert e A) then (1 : ℝ) else 0) =
        ((if s ∈ K.clusterSpace A then (1 : ℝ) else 0) +
          spin (s (K.src e) + s (K.dst e)) *
            (if s ∈ K.clusterSpace A then 1 else 0)) / 2 := by
    by_cases hA : s ∈ K.clusterSpace A
    · by_cases he : s (K.src e) = s (K.dst e)
      · have hi : s ∈ K.clusterSpace (insert e A) := by
          intro f hf
          rcases Finset.mem_insert.mp hf with rfl | hf
          · exact he
          · exact hA f hf
        simp [hA, hi, he]
      · have hi : s ∉ K.clusterSpace (insert e A) := fun h => he (h e (Finset.mem_insert_self _ _))
        have hs : spin (s (K.src e) + s (K.dst e)) = -1 := by
          rcases bit_eq_zero_or_one (s (K.src e)) with h | h <;>
            rcases bit_eq_zero_or_one (s (K.dst e)) with h' | h' <;> simp_all [spin]
        simp [hA, hi, hs]
    · have hi : s ∉ K.clusterSpace (insert e A) := fun h => hA
          (fun f hf => h f (Finset.mem_insert_of_mem hf))
      simp [hA, hi]
  rw [K.clusterMultiplicity_eq_sum]
  simp_rw [hp]
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← K.clusterMultiplicity_eq_sum,
    K.cluster_indicator_moment]
  ring

open Classical in
theorem clusterMultiplicity_half_le_insert (A : Finset E) (e : E) :
    K.clusterMultiplicity A / 2 ≤ K.clusterMultiplicity (insert e A) := by
  rw [K.clusterMultiplicity_insert]
  have h := mul_nonneg (K.clusterMultiplicity_pos A).le
    (K.clusterConnection_nonneg A (K.src e) (K.dst e))
  linarith

theorem clusterMultiplicity_empty : K.clusterMultiplicity ∅ = (2 : ℝ) ^ Fintype.card V := by
  classical
  rw [K.clusterMultiplicity_eq_sum]
  simp [clusterSpace, Fintype.card_fun, Bit]

open Classical in
theorem clusterMultiplicity_lower (A : Finset E) :
    (2 : ℝ) ^ Fintype.card V ≤ K.clusterMultiplicity A * 2 ^ A.card := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [K.clusterMultiplicity_empty]
  | @insert e A he ih =>
      rw [Finset.card_insert_of_notMem he, pow_succ]
      have h := mul_le_mul_of_nonneg_right (K.clusterMultiplicity_half_le_insert A e)
        (by positivity : (0 : ℝ) ≤ 2 ^ A.card)
      nlinarith

end FactorGraphDebate.Graph
