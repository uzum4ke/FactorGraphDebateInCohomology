module

public import FactorGraphDebateInCohomology.TwoCutWitness
public import FactorGraphDebateInCohomology.AffinePenalty

/-! # Exact pinned sums on the two-cut face -/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E : Type*} [Fintype V] [Fintype E] {K : Graph V E}
variable {α : E → Bit} {g t : V}

namespace TwoCutWitness

noncomputable def zeroFace (F : K.TwoCutWitness α g t) (h : E) : ℝ := by
  classical
  exact if h ∈ F.zeroEdges then 0 else 1

noncomputable def face (F : K.TwoCutWitness α g t) (δ x : ℝ) : E → ℝ := by
  classical
  exact Function.update (Function.update F.zeroFace F.f δ) F.e x

open Classical in
theorem weight_zeroFace (F : K.TwoCutWitness α g t) (s : V → Bit) :
    K.signedWeight F.zeroFace α s =
      if ∀ h ∈ F.zeroEdges, K.coboundary s h = α h then 1 else 0 := by
  classical
  by_cases hs : ∀ h ∈ F.zeroEdges, K.coboundary s h = α h
  · rw [ite_eq_left hs]
    apply Finset.prod_eq_one
    intro e _
    by_cases he : e ∈ F.zeroEdges
    · simp only [zeroFace, ite_eq_left he, hs e he, bit_add_self, bitWeight_zero]
    · rw [show F.zeroFace e = 1 from ite_eq_right he]
      unfold bitWeight
      split_ifs <;> rfl
  · rw [ite_eq_right hs]
    push_neg at hs
    obtain ⟨e, he, hne⟩ := hs
    have hd : K.coboundary s e + α e ≠ 0 := by
      intro h
      exact hne (by simpa only [bit_neg] using eq_neg_of_add_eq_zero_left h)
    apply Finset.prod_eq_zero (Finset.mem_univ e)
    simp only [zeroFace, ite_eq_left he, bitWeight]
    exact ite_eq_right hd

theorem zeroFace_partition_ge_one (F : K.TwoCutWitness α g t) :
    1 ≤ K.signedPinPartition F.zeroFace α g t 0 := by
  classical
  have hW : K.signedWeight F.zeroFace α F.base = 1 := by
    rw [F.weight_zeroFace, ite_eq_left F.base_flat]
  have hh := Finset.single_le_sum (s := Finset.univ)
    (f := fun u : V → Bit => if u g = 0 ∧ u t = 0 then
      K.signedWeight F.zeroFace α u else 0) (a := F.base) (fun u _ => by
        split_ifs
        · rw [F.weight_zeroFace]; split_ifs <;> norm_num
        · exact le_rfl) (Finset.mem_univ F.base)
  simpa only [signedPinPartition, F.base_g, F.base_t, and_self, ite_true, hW] using hh

theorem zeroFace_partition_eq (F : K.TwoCutWitness α g t) :
    K.signedPinPartition F.zeroFace α g t 1 = K.signedPinPartition F.zeroFace α g t 0 := by
  classical
  have hW (s : V → Bit) : K.signedWeight F.zeroFace α (s + F.flip) =
      K.signedWeight F.zeroFace α s := by
    unfold signedWeight
    apply Finset.prod_congr rfl
    intro e _
    by_cases he : e ∈ F.zeroEdges
    · rw [map_add, Pi.add_apply, F.flip_flat e he, add_zero]
    · simp only [zeroFace, ite_eq_right he, bitWeight]
      split_ifs <;> rfl
  unfold signedPinPartition
  rw [← Equiv.sum_comp (Equiv.addRight F.flip)
    (fun s => if s g = 0 ∧ s t = 1 then K.signedWeight F.zeroFace α s else 0)]
  apply Finset.sum_congr rfl
  intro s _
  change (if (s + F.flip) g = 0 ∧ (s + F.flip) t = 1 then
    K.signedWeight F.zeroFace α (s + F.flip) else 0) = _
  simp only [Pi.add_apply, F.flip_g, F.flip_t, add_zero, add_eq_right, hW]

end TwoCutWitness

open Classical in
theorem signedWeight_update_factor (y : E → ℝ) (α : E → Bit) (s : V → Bit)
    (e : E) (x : ℝ) (he : y e = 1) :
    K.signedWeight (Function.update y e x) α s =
      bitWeight x (K.coboundary s e + α e) * K.signedWeight y α s := by
  classical
  let B := ∏ f ∈ Finset.univ.erase e, bitWeight (y f) (K.coboundary s f + α f)
  have h (u : ℝ) : K.signedWeight (Function.update y e u) α s =
      bitWeight u (K.coboundary s e + α e) * B := by
    unfold signedWeight
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e), Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro f hf
    rw [Function.update_of_ne (Finset.mem_erase.mp hf).1]
  have hself : Function.update y e 1 = y := by
    rw [← he, Function.update_eq_self]
  have h1 := h 1
  rw [hself] at h1
  have hb : bitWeight 1 (K.coboundary s e + α e) = 1 := by
    unfold bitWeight
    split_ifs <;> rfl
  rw [hb, one_mul] at h1
  rw [h x, h1]

namespace TwoCutWitness

theorem weight_face (F : K.TwoCutWitness α g t) (δ x : ℝ) (s : V → Bit) :
    K.signedWeight (F.face δ x) α s =
      bitWeight x (K.coboundary s F.e + α F.e) *
        bitWeight δ (K.coboundary s F.f + α F.f) * K.signedWeight F.zeroFace α s := by
  classical
  rw [face, signedWeight_update_factor (K := K) _ α s F.e x (by
    rw [Function.update_of_ne F.distinct]; exact ite_eq_right F.e_not),
    signedWeight_update_factor (K := K) F.zeroFace α s F.f δ (ite_eq_right F.f_not),
    mul_assoc]

theorem partition_face (F : K.TwoCutWitness α g t) (δ x : ℝ) (i : Bit) :
    K.signedPinPartition (F.face δ x) α g t i =
      (bitWeight x i * bitWeight δ (i + 1)) * K.signedPinPartition F.zeroFace α g t i := by
  classical
  unfold signedPinPartition
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hpin : s g = 0 ∧ s t = i
  · simp only [ite_eq_left hpin, F.weight_face]
    by_cases hf : ∀ h ∈ F.zeroEdges, K.coboundary s h = α h
    · obtain ⟨he, hf'⟩ := F.cut s i hpin.1 hpin.2 hf
      rw [he, hf']
    · rw [F.weight_zeroFace, ite_eq_right hf]
      ring
  · simp only [ite_eq_right hpin, mul_zero]

theorem partition_face_zero (F : K.TwoCutWitness α g t) (δ x : ℝ) :
    K.signedPinPartition (F.face δ x) α g t 0 =
      K.signedPinPartition F.zeroFace α g t 0 * δ := by
  rw [F.partition_face]
  simp only [zero_add, bitWeight_zero, bitWeight_one, one_mul, mul_one, mul_comm]

theorem partition_face_one (F : K.TwoCutWitness α g t) (δ x : ℝ) :
    K.signedPinPartition (F.face δ x) α g t 1 =
      K.signedPinPartition F.zeroFace α g t 0 * x := by
  rw [F.partition_face, bit_add_self, bitWeight_zero, bitWeight_one,
    mul_one, F.zeroFace_partition_eq, mul_comm]

end TwoCutWitness
end FactorGraphDebate.Graph
