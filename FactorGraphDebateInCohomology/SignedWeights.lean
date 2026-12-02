module

public import FactorGraphDebateInCohomology.SpinWeights
public import FactorGraphDebateInCohomology.BitAlgebra

/-!
# Penalty weights and switching binary vertex labels
-/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E : Type*} [Fintype V] [Fintype E] (K : Graph V E)

noncomputable def signedWeight (y : E → ℝ) (α : E → Bit) (s : V → Bit) : ℝ :=
  ∏ e, bitWeight (y e) (K.coboundary s e + α e)

noncomputable def signedPinPartition (y : E → ℝ) (α : E → Bit) (g t : V) (i : Bit) : ℝ := by
  classical
  exact ∑ s : V → Bit, if s g = 0 ∧ s t = i then K.signedWeight y α s else 0

noncomputable def signedOdds (y : E → ℝ) (α : E → Bit) (g t : V) : ℝ :=
  K.signedPinPartition y α g t 0 / K.signedPinPartition y α g t 1

@[simp] theorem signedWeight_zero (y : E → ℝ) (s : V → Bit) :
    K.signedWeight y 0 s = K.spinWeight y s := by
  simp only [signedWeight, spinWeight, edgeWeight, Pi.zero_apply, add_zero]

@[simp] theorem signedPinPartition_zero (y : E → ℝ) (g t : V) (i : Bit) :
    K.signedPinPartition y 0 g t i = K.pinPartition y g t i := by
  unfold signedPinPartition pinPartition
  simp only [K.signedWeight_zero]

theorem signedWeight_pos (y : E → ℝ) (hy : ∀ e, 0 < y e) (α : E → Bit) (s : V → Bit) :
    0 < K.signedWeight y α s := Finset.prod_pos (fun e _ => bitWeight_pos (hy e) _)

/-- Simultaneously switching the spins and the signing preserves every factor. -/
theorem signedWeight_switch (y : E → ℝ) (α : E → Bit) (s u : V → Bit) :
    K.signedWeight y (α + K.coboundary u) (s + u) = K.signedWeight y α s := by
  unfold signedWeight
  apply Finset.prod_congr rfl
  intro e _
  rw [map_add]
  congr 1
  simp only [Pi.add_apply]
  have h : K.coboundary s e + K.coboundary u e + (α e + K.coboundary u e) =
      K.coboundary s e + α e := by
    calc
      _ = (K.coboundary s e + α e) +
          (K.coboundary u e + K.coboundary u e) := by abel
      _ = _ := by rw [bit_add_self, add_zero]
  exact h

/-- A switch fixing the ground pin transports the target boundary bit. -/
theorem signedPinPartition_switch (y : E → ℝ) (α : E → Bit)
    (g t : V) (u : V → Bit) (hug : u g = 0) (i : Bit) :
    K.signedPinPartition y (α + K.coboundary u) g t (i + u t) =
      K.signedPinPartition y α g t i := by
  classical
  unfold signedPinPartition
  rw [← Equiv.sum_comp (Equiv.addRight u)
    (fun s => if s g = 0 ∧ s t = i + u t then
      K.signedWeight y (α + K.coboundary u) s else 0)]
  apply Finset.sum_congr rfl
  intro s _
  change (if (s + u) g = 0 ∧ (s + u) t = i + u t then
    K.signedWeight y (α + K.coboundary u) (s + u) else 0) = _
  simp only [Pi.add_apply, hug, add_zero, add_left_inj, K.signedWeight_switch]

theorem signedOdds_switch_target (y : E → ℝ) (α : E → Bit)
    (g t : V) (u : V → Bit) (hug : u g = 0) (hut : u t = 1) :
    K.signedOdds y (α + K.coboundary u) g t = (K.signedOdds y α g t)⁻¹ := by
  have h0 := K.signedPinPartition_switch y α g t u hug 0
  have h1 := K.signedPinPartition_switch y α g t u hug 1
  simp only [hut, zero_add, bit_add_self] at h0 h1
  simp only [signedOdds, h0, h1, inv_div]

end FactorGraphDebate.Graph
