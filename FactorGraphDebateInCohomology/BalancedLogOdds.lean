module

public import FactorGraphDebateInCohomology.SignedFerromagnet

/-! # Relative balance gives uniform monotonicity of signed log odds -/

@[expose] public section

namespace FactorGraphDebate

theorem bias_le_bias_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a - 1) / (a + 1) ≤ (b - 1) / (b + 1) ↔ a ≤ b := by
  rw [div_le_div_iff₀ (by linarith : 0 < a + 1) (by linarith : 0 < b + 1)]
  constructor <;> intro h <;> nlinarith

namespace Graph

variable {V E : Type*} [Fintype V] [Fintype E] (K : Graph V E)

theorem signedPinPartition_pos (y : E → ℝ) (hy : ∀ e, 0 < y e)
    (α : E → Bit) (g t : V) (hgt : g ≠ t) (i : Bit) :
    0 < K.signedPinPartition y α g t i := by
  classical
  apply Finset.sum_pos'
  · intro s _
    split_ifs
    · exact (K.signedWeight_pos y hy α s).le
    · exact le_rfl
  · let s : V → Bit := fun v => if v = t then i else 0
    have hg : s g = 0 := ite_eq_right hgt
    have ht : s t = i := ite_eq_left rfl
    refine ⟨s, Finset.mem_univ _, ?_⟩
    rw [ite_eq_left (show s g = 0 ∧ s t = i from ⟨hg, ht⟩)]
    exact K.signedWeight_pos y hy α s

theorem signedOdds_pos (y : E → ℝ) (hy : ∀ e, 0 < y e)
    (α : E → Bit) (g t : V) (hgt : g ≠ t) : 0 < K.signedOdds y α g t :=
  div_pos (K.signedPinPartition_pos y hy α g t hgt 0)
    (K.signedPinPartition_pos y hy α g t hgt 1)

theorem signedBias_eq_odds (y : E → ℝ) (hy : ∀ e, 0 < y e)
    (α : E → Bit) (g t : V) (hgt : g ≠ t) :
    K.signedBias y α g t = (K.signedOdds y α g t - 1) / (K.signedOdds y α g t + 1) := by
  have h0 := K.signedPinPartition_pos y hy α g t hgt 0
  have h1 := K.signedPinPartition_pos y hy α g t hgt 1
  unfold signedBias signedOdds
  field_simp

theorem signedBias_le_iff_logOdds (y w : E → ℝ) (hy : ∀ e, 0 < y e)
    (hw : ∀ e, 0 < w e) (α : E → Bit) (g t : V) (hgt : g ≠ t) (i : Bit) :
    spin i * K.signedBias y α g t ≤ spin i * K.signedBias w α g t ↔
      spin i * Real.log (K.signedOdds y α g t) ≤ spin i * Real.log (K.signedOdds w α g t) := by
  have hO := K.signedOdds_pos y hy α g t hgt
  have hP := K.signedOdds_pos w hw α g t hgt
  rw [K.signedBias_eq_odds y hy α g t hgt, K.signedBias_eq_odds w hw α g t hgt]
  rcases bit_eq_zero_or_one i with rfl | rfl
  · simp only [spin_zero, one_mul]
    rw [bias_le_bias_iff hO hP, Real.log_le_log_iff hO hP]
  · simp only [spin_one, neg_one_mul, neg_le_neg_iff]
    rw [bias_le_bias_iff hP hO, Real.log_le_log_iff hP hO]

theorem signedBias_lt_iff_logOdds (y w : E → ℝ) (hy : ∀ e, 0 < y e)
    (hw : ∀ e, 0 < w e) (α : E → Bit) (g t : V) (hgt : g ≠ t) (i : Bit) :
    spin i * K.signedBias y α g t < spin i * K.signedBias w α g t ↔
      spin i * Real.log (K.signedOdds y α g t) < spin i * Real.log (K.signedOdds w α g t) := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, K.signedBias_le_iff_logOdds y w hy hw α g t hgt i,
    K.signedBias_le_iff_logOdds w y hw hy α g t hgt i]

theorem signedBias_pos_iff_logOdds (y : E → ℝ) (hy : ∀ e, 0 < y e)
    (α : E → Bit) (g t : V) (hgt : g ≠ t) (i : Bit) :
    0 < spin i * K.signedBias y α g t ↔ 0 < spin i * Real.log (K.signedOdds y α g t) := by
  have hO := K.signedOdds_pos y hy α g t hgt
  rw [K.signedBias_eq_odds y hy α g t hgt]
  rcases bit_eq_zero_or_one i with rfl | rfl
  · simp only [spin_zero, one_mul]
    rw [lt_div_iff₀ (by linarith : 0 < K.signedOdds y α g t + 1), zero_mul,
      sub_pos, Real.log_pos_iff hO.le]
  · simp only [spin_one, neg_one_mul, neg_pos]
    rw [div_lt_iff₀ (by linarith : 0 < K.signedOdds y α g t + 1), zero_mul,
      sub_neg, Real.log_neg_iff hO]

theorem balanced_logOdds_nonneg (α : E → Bit) (g t : V) (hgt : g ≠ t) (i : Bit)
    (hα : K.classOf (K.twoBoundary g t) α = K.boundaryClass _ (K.boundaryBit g t i))
    (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e) :
    0 ≤ spin i * Real.log (K.signedOdds (fun e => Real.exp (-2 * J e)) α g t) := by
  obtain ⟨u, hg, ht, hd⟩ := (K.relative_preference_iff g t hgt α i).mp hα
  have hb := K.balanced_signedBias_nonneg α g t hgt i hα J hJ
  have hO := K.signedOdds_pos (fun e => Real.exp (-2 * J e)) (fun _ => Real.exp_pos _) α g t hgt
  rw [K.signedBias_eq_odds _ (fun _ => Real.exp_pos _) α g t hgt] at hb
  rcases bit_eq_zero_or_one i with rfl | rfl
  · simp only [spin_zero, one_mul] at hb ⊢
    apply Real.log_nonneg
    have h := (le_div_iff₀ (by linarith : 0 < K.signedOdds _ α g t + 1)).mp hb
    linarith
  · simp only [spin_one, neg_one_mul] at hb ⊢
    apply neg_nonneg.mpr
    apply Real.log_nonpos hO.le
    have h := (div_le_iff₀ (by linarith : 0 < K.signedOdds _ α g t + 1)).mp (neg_nonneg.mp hb)
    linarith

/-- The direction is uniform in all nonnegative strength assignments. -/
theorem balanced_logOdds_mono (α : E → Bit) (g t : V) (hgt : g ≠ t) (i : Bit)
    (hα : K.classOf (K.twoBoundary g t) α = K.boundaryClass _ (K.boundaryBit g t i))
    (J J' : E → ℝ) (hJ : ∀ e, 0 ≤ J e) (hJJ' : ∀ e, J e ≤ J' e) :
    spin i * Real.log (K.signedOdds (fun e => Real.exp (-2 * J e)) α g t) ≤
      spin i * Real.log (K.signedOdds (fun e => Real.exp (-2 * J' e)) α g t) := by
  apply (K.signedBias_le_iff_logOdds _ _ (fun _ => Real.exp_pos _)
    (fun _ => Real.exp_pos _) α g t hgt i).mp
  exact K.balanced_signedBias_mono α g t hgt i hα J J' hJ hJJ'

end Graph
end FactorGraphDebate
