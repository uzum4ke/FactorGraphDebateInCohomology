module

public import FactorGraphDebateInCohomology.TwoCutFace
public import FactorGraphDebateInCohomology.PenaltyLipschitz
public import FactorGraphDebateInCohomology.RationalRadius

/-! # A rational interior perturbation with opposite affine endpoint signs -/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E : Type*} [Fintype V] [Fintype E] {K : Graph V E}
variable {α : E → Bit} {g t : V}

noncomputable def spinConfigurationCount (V : Type*) [Fintype V] : ℕ := by
  classical
  exact Fintype.card (V → Bit)

namespace TwoCutWitness

noncomputable def radius (_F : K.TwoCutWitness α g t) (R : ℝ) : ℝ :=
  perturbationRadius (spinConfigurationCount V) (Fintype.card E) R

noncomputable def interior (F : K.TwoCutWitness α g t) (R : ℝ) (h : E) : ℝ := by
  classical
  exact if h = F.f then targetPenalty R else if h ∈ F.zeroEdges then
    F.radius R else 1 - F.radius R

theorem interior_bounds (F : K.TwoCutWitness α g t) (R : ℝ) (hR : 0 < R) (h : E) :
    0 < F.interior R h ∧ F.interior R h < 1 := by
  have hδ := targetPenalty_bounds R hR
  have hε := perturbationRadius_bounds (spinConfigurationCount V) (Fintype.card E) R hR
  unfold interior radius
  split_ifs
  · exact ⟨hδ.1, hδ.2.1⟩
  · exact ⟨hε.1, hε.2.1⟩
  · constructor <;> linarith [hε.1, hε.2.1]

open Classical in
theorem update_interior_dist (F : K.TwoCutWitness α g t) (R x : ℝ) (hR : 0 < R)
    (h : E) : |Function.update (F.interior R) F.e x h - F.face (targetPenalty R) x h| ≤
      F.radius R := by
  classical
  have hε : 0 < F.radius R :=
    (perturbationRadius_bounds (spinConfigurationCount V) (Fintype.card E) R hR).1
  by_cases he : h = F.e
  · subst h
    simp only [face, Function.update_self, sub_self, abs_zero]
    exact hε.le
  · rw [face, Function.update_of_ne he, Function.update_of_ne he]
    by_cases hf : h = F.f
    · subst h
      simp only [interior, ite_true, Function.update_self, sub_self, abs_zero]
      exact hε.le
    · rw [Function.update_of_ne hf]
      by_cases hz : h ∈ F.zeroEdges
      · simp only [interior, zeroFace, ite_eq_right hf, ite_eq_left hz, sub_zero,
          abs_of_pos hε, le_refl]
      · simp only [interior, zeroFace, ite_eq_right hf, ite_eq_right hz]
        rw [show 1 - F.radius R - 1 = -F.radius R by ring, abs_neg, abs_of_pos hε]

theorem face_bounds (F : K.TwoCutWitness α g t) (δ x : ℝ)
    (hδ : 0 ≤ δ ∧ δ ≤ 1) (hx : 0 ≤ x ∧ x ≤ 1) (h : E) :
    0 ≤ F.face δ x h ∧ F.face δ x h ≤ 1 := by
  classical
  unfold face
  by_cases he : h = F.e
  · subst h; simpa only [Function.update_self] using hx
  · rw [Function.update_of_ne he]
    by_cases hf : h = F.f
    · subst h; simpa only [Function.update_self] using hδ
    · rw [Function.update_of_ne hf]
      unfold zeroFace
      split_ifs <;> norm_num

open Classical in
theorem update_interior_bounds (F : K.TwoCutWitness α g t) (R x : ℝ)
    (hR : 0 < R) (hx : 0 ≤ x ∧ x ≤ 1) (h : E) :
    0 ≤ Function.update (F.interior R) F.e x h ∧
      Function.update (F.interior R) F.e x h ≤ 1 := by
  classical
  by_cases he : h = F.e
  · subst h; simpa only [Function.update_self] using hx
  · rw [Function.update_of_ne he]
    exact ⟨(F.interior_bounds R hR h).1.le, (F.interior_bounds R hR h).2.le⟩

open Classical in
theorem endpoint_perturbation (F : K.TwoCutWitness α g t) (R x : ℝ)
    (hR : 0 < R) (hx : 0 ≤ x ∧ x ≤ 1) :
    |(K.signedPinPartition (Function.update (F.interior R) F.e x) α g t 0 -
        R * K.signedPinPartition (Function.update (F.interior R) F.e x) α g t 1) -
      (K.signedPinPartition (F.face (targetPenalty R) x) α g t 0 -
        R * K.signedPinPartition (F.face (targetPenalty R) x) α g t 1)| <
      targetPenalty R / 2 := by
  classical
  have hδ := targetPenalty_bounds R hR
  have hε := perturbationRadius_bounds (spinConfigurationCount V) (Fintype.card E) R hR
  have hh := K.signedDifference_dist_le
    (Function.update (F.interior R) F.e x) (F.face (targetPenalty R) x) α g t R
    (F.radius R) hR.le hε.1.le (F.update_interior_bounds R x hR hx)
    (F.face_bounds _ x ⟨hδ.1.le, hδ.2.1.le⟩ hx) (F.update_interior_dist R x hR)
  apply lt_of_le_of_lt hh
  simpa only [spinConfigurationCount, radius] using hε.2.2

open Classical in
theorem endpoint_signs (F : K.TwoCutWitness α g t) (R : ℝ) (hR : 0 < R) :
    0 < K.signedPinPartition (Function.update (F.interior R) F.e 0) α g t 0 -
      R * K.signedPinPartition (Function.update (F.interior R) F.e 0) α g t 1 ∧
    K.signedPinPartition (Function.update (F.interior R) F.e 1) α g t 0 -
      R * K.signedPinPartition (Function.update (F.interior R) F.e 1) α g t 1 < 0 := by
  classical
  have hδ := targetPenalty_bounds R hR
  have hM := F.zeroFace_partition_ge_one
  have h0 := F.endpoint_perturbation R 0 hR ⟨le_rfl, zero_le_one⟩
  have h1 := F.endpoint_perturbation R 1 hR ⟨zero_le_one, le_rfl⟩
  rw [F.partition_face_zero, F.partition_face_one, mul_zero, mul_zero, sub_zero] at h0
  rw [F.partition_face_zero, F.partition_face_one, mul_one] at h1
  have hMδ : targetPenalty R ≤ K.signedPinPartition F.zeroFace α g t 0 * targetPenalty R :=
    by nlinarith [mul_nonneg (sub_nonneg.mpr hM) hδ.1.le]
  have hMneg : K.signedPinPartition F.zeroFace α g t 0 * targetPenalty R -
      R * K.signedPinPartition F.zeroFace α g t 0 ≤ -targetPenalty R := by
    have hh := mul_le_mul_of_nonneg_left hδ.2.2 (le_trans zero_le_one hM)
    nlinarith
  exact ⟨by linarith [(abs_lt.mp h0).1], by linarith [(abs_lt.mp h1).2]⟩

theorem interior_rational (F : K.TwoCutWitness α g t) (h : E) :
    IsRationalOnPositive (fun R => F.interior R h) := by
  classical
  by_cases hf : h = F.f
  · simpa only [interior, ite_eq_left hf] using targetPenalty_rational
  · by_cases hz : h ∈ F.zeroEdges
    · simpa only [interior, ite_eq_right hf, ite_eq_left hz, radius] using
        perturbationRadius_rational (spinConfigurationCount V) (Fintype.card E)
    · simpa only [interior, ite_eq_right hf, ite_eq_right hz, radius, Rat.cast_one] using
        (IsRationalOnPositive.const 1).sub
          (perturbationRadius_rational (spinConfigurationCount V) (Fintype.card E))

end TwoCutWitness
end FactorGraphDebate.Graph
