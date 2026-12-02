module

public import FactorGraphDebateInCohomology.PinBias
public import Mathlib.Analysis.SpecialFunctions.Artanh

/-!
# Log odds, hyperbolic tangent, and the pin bias
-/

@[expose] public section

namespace FactorGraphDebate

theorem tanh_half_log (x : ℝ) (hx : 0 < x) :
    Real.tanh (Real.log x / 2) = (x - 1) / (x + 1) := by
  have hd : 0 < x + 1 := by linarith
  have hb : (x - 1) / (x + 1) ∈ Set.Ioo (-1 : ℝ) 1 := by
    constructor
    · apply (lt_div_iff₀ hd).mpr
      linarith
    · apply (div_lt_one hd).mpr
      linarith
  rw [Real.log_eq_two_mul_artanh hx.le]
  have he : 2 * Real.artanh ((x - 1) / (x + 1)) / 2 = Real.artanh ((x - 1) / (x + 1)) := by ring
  rw [he, Real.tanh_artanh hb]

namespace Graph

variable {V E : Type*} [Fintype V] [Fintype E] (K : Graph V E)

theorem pinBias_eq_tanh (z : E → ℝ) (hz : ∀ e, 0 < z e) (g t : V) (hgt : g ≠ t) :
    K.pinBias z g t = Real.tanh (Real.log (K.pinOdds z g t) / 2) := by
  rw [K.pinBias_eq_odds z hz g t hgt]
  exact (tanh_half_log _ (div_pos (K.pinPartition_pos z hz g t hgt 0)
    (K.pinPartition_pos z hz g t hgt 1))).symm

end Graph
end FactorGraphDebate
