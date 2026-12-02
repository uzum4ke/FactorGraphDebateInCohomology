module

public import FactorGraphDebateInCohomology.PreferredSigning
public import FactorGraphDebateInCohomology.IsingPinBias
public import FactorGraphDebateInCohomology.RelativePreference

/-! # Relative balance fixes the direction of ferromagnetic revelation -/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E : Type*} [Fintype V] [Fintype E] (K : Graph V E)

noncomputable def signedBias (y : E → ℝ) (α : E → Bit) (g t : V) : ℝ :=
  (K.signedPinPartition y α g t 0 - K.signedPinPartition y α g t 1) /
    (K.signedPinPartition y α g t 0 + K.signedPinPartition y α g t 1)

theorem signedBias_coboundary (y : E → ℝ) (g t : V) (u : V → Bit) (hg : u g = 0) :
    K.signedBias y (K.coboundary u) g t = spin (u t) * K.pinBias y g t := by
  have h0 := K.signedPinPartition_switch y 0 g t u hg 0
  have h1 := K.signedPinPartition_switch y 0 g t u hg 1
  simp only [zero_add, K.signedPinPartition_zero] at h0 h1
  rcases bit_eq_zero_or_one (u t) with ht | ht
  · simp only [ht, add_zero] at h0 h1
    simp only [signedBias, h0, h1, pinBias, ht, spin_zero, one_mul]
  · simp only [ht, zero_add, bit_add_self] at h0 h1
    simp only [signedBias, h0, h1, pinBias, ht, spin_one]
    ring

/-- The boundary class determines the sign relating the pinned bias and
the free-spin correlation. -/
theorem balanced_signedBias (α : E → Bit) (g t : V) (hgt : g ≠ t) (i : Bit)
    (hα : K.classOf (K.twoBoundary g t) α = K.boundaryClass _ (K.boundaryBit g t i))
    (J : E → ℝ) :
    spin i * K.signedBias (fun e => Real.exp (-2 * J e)) α g t =
      K.isingCorrelation J g t := by
  obtain ⟨u, hg, ht, hd⟩ := (K.relative_preference_iff g t hgt α i).mp hα
  rw [← hd, K.signedBias_coboundary _ g t u hg, ht, ← mul_assoc, ← pow_two, spin_sq, one_mul,
    K.isingCorrelation_eq_pinBias]

theorem balanced_signedBias_nonneg (α : E → Bit) (g t : V) (hgt : g ≠ t) (i : Bit)
    (hα : K.classOf (K.twoBoundary g t) α = K.boundaryClass _ (K.boundaryBit g t i))
    (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e) :
    0 ≤ spin i * K.signedBias (fun e => Real.exp (-2 * J e)) α g t := by
  rw [K.balanced_signedBias α g t hgt i hα J]
  exact K.isingCorrelation_nonneg J hJ g t

/-- A relative primitive fixes one common revelation direction for every
choice of nonnegative strengths, with either boundary lift allowed. -/
theorem balanced_signedBias_mono (α : E → Bit) (g t : V) (hgt : g ≠ t) (i : Bit)
    (hα : K.classOf (K.twoBoundary g t) α = K.boundaryClass _ (K.boundaryBit g t i))
    (J J' : E → ℝ) (hJ : ∀ e, 0 ≤ J e) (hJJ' : ∀ e, J e ≤ J' e) :
    spin i * K.signedBias (fun e => Real.exp (-2 * J e)) α g t ≤
      spin i * K.signedBias (fun e => Real.exp (-2 * J' e)) α g t := by
  rw [K.balanced_signedBias α g t hgt i hα J,
    K.balanced_signedBias α g t hgt i hα J']
  exact K.isingCorrelation_mono J J' hJ hJJ' g t

end FactorGraphDebate.Graph
