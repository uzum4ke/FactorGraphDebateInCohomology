module

public import FactorGraphDebateInCohomology.ComparisonSums
public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Algebra and continuity of the finite comparison sums
-/

@[expose] public section

namespace FactorGraphDebate

lemma bitWeight_mul (z w : ℝ) (c : Bit) :
    bitWeight (z * w) c = bitWeight z c * bitWeight w c := by
  by_cases hc : c = 0 <;> simp [bitWeight, hc]

lemma bitWeight_nonneg {z : ℝ} (hz : 0 ≤ z) (c : Bit) : 0 ≤ bitWeight z c := by
  by_cases hc : c = 0 <;> simp [bitWeight, hc, hz]

namespace Graph

variable {V E : Type*} [Fintype V] [Fintype E] (K : Graph V E)

lemma spinWeight_mul (z w : E → ℝ) (s : V → Bit) :
    K.spinWeight (fun e => z e * w e) s = K.spinWeight z s * K.spinWeight w s := by
  simp only [spinWeight, edgeWeight, bitWeight_mul, Finset.prod_mul_distrib]

open Classical in
lemma spinWeight_single (e : E) (a : ℝ) (s : V → Bit) :
    K.spinWeight (fun f => if f = e then a else 1) s =
      bitWeight a (K.coboundary s e) := by
  unfold spinWeight edgeWeight
  rw [Finset.prod_eq_single e]
  · simp
  · intro f _ hf; simp [hf, bitWeight]
  · simp

lemma spinWeight_nonneg (z : E → ℝ) (hz : ∀ e, 0 ≤ z e) (s : V → Bit) :
    0 ≤ K.spinWeight z s := Finset.prod_nonneg fun e _ => bitWeight_nonneg (hz e) _

lemma flat_of_zero_weight_ne_zero (s : V → Bit)
    (hs : K.spinWeight (fun _ => 0) s ≠ 0) : K.coboundary s = 0 := by
  classical
  have hp (e : E) : bitWeight 0 (K.coboundary s e) ≠ 0 :=
    (Finset.prod_ne_zero_iff.mp hs) e (Finset.mem_univ e)
  ext e
  have he := hp e
  by_contra h
  have he' : K.coboundary s e ≠ 0 := h
  exact he (by rw [bitWeight, ite_eq_right he'])

theorem pinPartition_zero_pos (g t : V) : 0 < K.pinPartition (fun _ => 0) g t 0 := by
  classical
  unfold pinPartition
  apply Finset.sum_pos'
  · intro s _
    split_ifs
    · exact K.spinWeight_nonneg _ (fun _ => le_refl _) _
    · exact le_refl _
  · refine ⟨fun _ => 0, Finset.mem_univ _, ?_⟩
    simp [spinWeight, edgeWeight, coboundary_apply]

variable {X : Type*} [TopologicalSpace X]

theorem continuous_spinWeight (z : X → E → ℝ) (hz : ∀ e, Continuous (fun x => z x e))
    (s : V → Bit) : Continuous (fun x => K.spinWeight (z x) s) := by
  unfold spinWeight edgeWeight
  apply continuous_finsetProd
  intro e _
  unfold bitWeight
  split_ifs
  · exact continuous_const
  · exact hz e

theorem continuous_pinPartition (z : X → E → ℝ) (hz : ∀ e, Continuous (fun x => z x e))
    (g t : V) (i : Bit) : Continuous (fun x => K.pinPartition (z x) g t i) := by
  classical
  unfold pinPartition
  apply continuous_finsetSum
  intro s _
  split_ifs
  · exact K.continuous_spinWeight z hz s
  · exact continuous_const

end Graph
end FactorGraphDebate
