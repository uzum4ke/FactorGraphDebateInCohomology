module

public import FactorGraphDebateInCohomology.Characters
public import FactorGraphDebateInCohomology.Judge

/-!
# The mod-two edge boundary and discrete integration by parts
-/

@[expose] public section

namespace FactorGraphDebate

variable {I : Type*}

theorem spin_sum (A : Finset I) (f : I → Bit) : spin (∑ i ∈ A, f i) = ∏ i ∈ A, spin (f i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih => simp [hi, ih]

namespace Graph

variable {V E : Type*} [Fintype V] [Fintype E] (K : Graph V E)

noncomputable def edgeBoundary (c : E → Bit) : V → Bit := by
  classical
  exact ∑ e : E, (Pi.single (K.src e) (c e) + Pi.single (K.dst e) (c e))

/-- The character descends according to the odd boundary of the selected edges. -/
theorem boundary_pairing (c : E → Bit) (s : V → Bit) :
    (∑ e, c e * K.coboundary s e) = ∑ v, K.edgeBoundary c v * s v := by
  classical
  unfold edgeBoundary
  simp only [Finset.sum_apply, Pi.add_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp only [add_mul, Finset.sum_add_distrib, Pi.single_apply]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [coboundary_apply, bit_sub_eq_add, mul_add, add_comm]

noncomputable def boundaryCoefficient (x : E → ℝ) (a : V → Bit) : ℝ := by
  classical
  exact ∑ c : E → Bit, if K.edgeBoundary c = a then K.edgeWeight x c else 0

open Classical in
/-- The finite high-temperature product expansion, retaining all edge identifiers. -/
theorem character_product_expansion (x : E → ℝ) (s : V → Bit) :
    (∏ e, (1 + x e * spin (K.coboundary s e))) =
      ∑ c : E → Bit, K.edgeWeight x c * character (K.edgeBoundary c) s := by
  classical
  have he (e : E) : 1 + x e * spin (K.coboundary s e) =
      ∑ b : Bit, bitWeight (x e) b * spin (b * K.coboundary s e) := by
    rw [sum_bit]
    simp
  simp_rw [he]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [← spin_sum, K.boundary_pairing]
  rfl

open Classical in
/-- Fourier inversion of the product at any binary vertex character. -/
theorem twisted_character_expansion (x : E → ℝ) (a : V → Bit) :
    (∑ s : V → Bit, character a s * ∏ e, (1 + x e * spin (K.coboundary s e))) =
      (2 : ℝ) ^ Fintype.card V * K.boundaryCoefficient x a := by
  classical
  let : DecidableEq V := Classical.decEq _
  let : DecidableEq E := Classical.decEq _
  simp_rw [K.character_product_expansion, Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold boundaryCoefficient
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  have hterm (s : V → Bit) : character a s * (K.edgeWeight x c * character (K.edgeBoundary c) s) =
      K.edgeWeight x c * character (a + K.edgeBoundary c) s := by
    rw [character_add_left]
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, sum_character]
  have hzero : a + K.edgeBoundary c = 0 ↔ K.edgeBoundary c = a := by
    constructor
    · intro h
      exact (eq_neg_of_add_eq_zero_right h).trans (by funext v; simp)
    · intro h
      rw [h]
      ext v
      simp
  by_cases hc : K.edgeBoundary c = a
  · rw [ite_eq_left (hzero.mpr hc), ite_eq_left hc]
    ring
  · rw [ite_eq_right (fun h => hc (hzero.mp h)), ite_eq_right hc]
    simp

end Graph
end FactorGraphDebate
