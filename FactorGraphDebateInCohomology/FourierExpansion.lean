module

public import FactorGraphDebateInCohomology.BoundaryOperator
public import FactorGraphDebateInCohomology.LogBias
public import FactorGraphDebateInCohomology.PathBias

/-!
# The high-temperature expansion and positivity of its even-boundary denominator
-/

@[expose] public section

namespace FactorGraphDebate

lemma bitWeight_fourier (z : ℝ) (hz : 0 < z) (b : Bit) :
    bitWeight z b = ((1 + z) / 2) * (1 + Path.edgeBias z * spin b) := by
  have hn : 1 + z ≠ 0 := by linarith
  rcases bit_eq_zero_or_one b with rfl | rfl <;>
    simp only [bitWeight_zero, bitWeight_one, spin_zero, spin_one, Path.edgeBias] <;>
    field_simp <;> ring

namespace Graph

variable {V E : Type*} [Fintype V] [Fintype E] (K : Graph V E)

noncomputable def fourierScale (_K : Graph V E) (z : E → ℝ) : ℝ := ∏ e, ((1 + z e) / 2)

lemma fourierScale_pos (z : E → ℝ) (hz : ∀ e, 0 < z e) : 0 < K.fourierScale z :=
  Finset.prod_pos (fun e _ => div_pos (by linarith [hz e]) (by norm_num))

lemma spinWeight_fourier (z : E → ℝ) (hz : ∀ e, 0 < z e) (s : V → Bit) :
    K.spinWeight z s = K.fourierScale z *
      ∏ e, (1 + Path.edgeBias (z e) * spin (K.coboundary s e)) := by
  unfold spinWeight edgeWeight fourierScale
  simp_rw [bitWeight_fourier _ (hz _)]
  rw [Finset.prod_mul_distrib]

open Classical in
noncomputable def pinCharacter (_K : Graph V E) (g t : V) : V → Bit := Pi.single g 1 + Pi.single t 1

@[simp] theorem character_pinCharacter (g t : V) (s : V → Bit) :
    character (K.pinCharacter g t) s = spin (s g + s t) := by
  classical
  simp only [pinCharacter, character_add_left, character_single_left, one_mul, spin_add]

theorem fullPartition_pos (z : E → ℝ) (hz : ∀ e, 0 < z e) : 0 < K.fullPartition z := by
  classical
  exact Finset.sum_pos (fun s _ => K.spinWeight_pos z hz s) Finset.univ_nonempty

theorem fullPartition_fourier (z : E → ℝ) (hz : ∀ e, 0 < z e) :
    K.fullPartition z = (K.fourierScale z * (2 : ℝ) ^ Fintype.card V) *
      K.boundaryCoefficient (fun e => Path.edgeBias (z e)) 0 := by
  classical
  unfold fullPartition
  simp_rw [K.spinWeight_fourier z hz]
  rw [← Finset.mul_sum]
  have he := K.twisted_character_expansion (fun e => Path.edgeBias (z e)) 0
  simp only [character_zero, one_mul] at he
  rw [he]
  ring

theorem fullPinMoment_fourier (z : E → ℝ) (hz : ∀ e, 0 < z e) (g t : V) :
    K.fullPinMoment z g t = (K.fourierScale z * (2 : ℝ) ^ Fintype.card V) *
      K.boundaryCoefficient (fun e => Path.edgeBias (z e)) (K.pinCharacter g t) := by
  classical
  unfold fullPinMoment
  simp_rw [K.spinWeight_fourier z hz]
  have he (s : V → Bit) : spin (s g + s t) * (K.fourierScale z *
      ∏ e, (1 + Path.edgeBias (z e) * spin (K.coboundary s e))) =
      K.fourierScale z * (character (K.pinCharacter g t) s *
        ∏ e, (1 + Path.edgeBias (z e) * spin (K.coboundary s e))) := by
    rw [K.character_pinCharacter]
    ring
  simp_rw [he]
  rw [← Finset.mul_sum, K.twisted_character_expansion]
  ring

/-- The even-boundary denominator is positive even when edge biases have mixed signs. -/
theorem fourier_denominator_pos (z : E → ℝ) (hz : ∀ e, 0 < z e) :
    0 < K.boundaryCoefficient (fun e => Path.edgeBias (z e)) 0 := by
  have hp := K.fullPartition_pos z hz
  rw [K.fullPartition_fourier z hz] at hp
  have hC : 0 < K.fourierScale z * (2 : ℝ) ^ Fintype.card V :=
    mul_pos (K.fourierScale_pos z hz) (by positivity)
  by_contra! hn
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hC.le hn)) hp

/-- The signed high-temperature expansion of the endpoint bias. -/
theorem pinBias_fourier (z : E → ℝ) (hz : ∀ e, 0 < z e) (g t : V) :
    K.pinBias z g t =
      K.boundaryCoefficient (fun e => Path.edgeBias (z e)) (K.pinCharacter g t) /
        K.boundaryCoefficient (fun e => Path.edgeBias (z e)) 0 := by
  rw [K.pinBias_eq_free_moment, K.fullPinMoment_fourier z hz g t, K.fullPartition_fourier z hz]
  exact mul_div_mul_left _ _ (ne_of_gt (mul_pos (K.fourierScale_pos z hz) (by positivity)))

theorem tanh_logOdds_fourier (z : E → ℝ) (hz : ∀ e, 0 < z e) (g t : V) (hgt : g ≠ t) :
    Real.tanh (Real.log (K.pinOdds z g t) / 2) =
      K.boundaryCoefficient (fun e => Path.edgeBias (z e)) (K.pinCharacter g t) /
        K.boundaryCoefficient (fun e => Path.edgeBias (z e)) 0 := by
  rw [← K.pinBias_eq_tanh z hz g t hgt, K.pinBias_fourier z hz]

end Graph
end FactorGraphDebate
