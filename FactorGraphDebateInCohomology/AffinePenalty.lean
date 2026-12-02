module

public import FactorGraphDebateInCohomology.BalancedLogOdds

/-! # Exact affine tuning of one normalized penalty -/

@[expose] public section

namespace FactorGraphDebate

theorem affine_root_bounds {a b : ℝ} (ha : 0 < a) (hb : b < 0) :
    0 < a / (a - b) ∧ a / (a - b) < 1 := by
  have hd : 0 < a - b := by linarith
  exact ⟨div_pos ha hd, (div_lt_one hd).mpr (by linarith)⟩

theorem affine_root_eq_zero {a b : ℝ} (ha : 0 < a) (hb : b < 0) :
    a + (a / (a - b)) * (b - a) = 0 := by
  have hd : a - b ≠ 0 := by linarith
  field_simp
  <;> ring

namespace Graph

variable {V E : Type*} [Fintype V] [Fintype E] (K : Graph V E)

open Classical in
theorem signedWeight_update_affine (y : E → ℝ) (α : E → Bit) (s : V → Bit) (e : E) (x : ℝ) :
    K.signedWeight (Function.update y e x) α s =
      K.signedWeight (Function.update y e 0) α s +
        x * (K.signedWeight (Function.update y e 1) α s -
          K.signedWeight (Function.update y e 0) α s) := by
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
  rw [h x, h 0, h 1]
  rcases bit_eq_zero_or_one (K.coboundary s e + α e) with hb | hb <;>
    simp only [hb, bitWeight_zero, bitWeight_one] <;> ring

open Classical in
theorem signedPinPartition_update_affine (y : E → ℝ) (α : E → Bit)
    (g t : V) (i : Bit) (e : E) (x : ℝ) :
    K.signedPinPartition (Function.update y e x) α g t i =
      K.signedPinPartition (Function.update y e 0) α g t i +
        x * (K.signedPinPartition (Function.update y e 1) α g t i -
          K.signedPinPartition (Function.update y e 0) α g t i) := by
  classical
  unfold signedPinPartition
  rw [mul_sub, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  split_ifs
  · rw [K.signedWeight_update_affine y α s e x]
    ring
  · ring

open Classical in
/-- Once opposite endpoint signs are certified, the final penalty is an
explicit rational expression in the two pinned endpoint sums. -/
theorem tune_penalty (y : E → ℝ) (α : E → Bit) (g t : V) (hgt : g ≠ t)
    (e : E) (R : ℝ) (hy : ∀ f, f ≠ e → 0 < y f ∧ y f < 1)
    (h0 : 0 < K.signedPinPartition (Function.update y e 0) α g t 0 -
      R * K.signedPinPartition (Function.update y e 0) α g t 1)
    (h1 : K.signedPinPartition (Function.update y e 1) α g t 0 -
      R * K.signedPinPartition (Function.update y e 1) α g t 1 < 0) :
    let F := fun x => K.signedPinPartition (Function.update y e x) α g t 0 -
      R * K.signedPinPartition (Function.update y e x) α g t 1
    let r := F 0 / (F 0 - F 1)
    (∀ f, 0 < Function.update y e r f ∧ Function.update y e r f < 1) ∧
      K.signedOdds (Function.update y e r) α g t = R := by
  classical
  let F := fun x => K.signedPinPartition (Function.update y e x) α g t 0 -
    R * K.signedPinPartition (Function.update y e x) α g t 1
  let r := F 0 / (F 0 - F 1)
  have hr : 0 < r ∧ r < 1 := affine_root_bounds h0 h1
  have hpos : ∀ f, 0 < Function.update y e r f ∧ Function.update y e r f < 1 := by
    intro f
    by_cases hf : f = e
    · simpa [hf] using hr
    · simpa only [Function.update_of_ne hf] using hy f hf
  refine ⟨hpos, ?_⟩
  apply (div_eq_iff (K.signedPinPartition_pos _ (fun f => (hpos f).1) α g t hgt 1).ne').mpr
  have hF : F r = F 0 + r * (F 1 - F 0) := by
    dsimp only [F]
    rw [K.signedPinPartition_update_affine y α g t 0 e r,
      K.signedPinPartition_update_affine y α g t 1 e r]
    ring
  have hz : F r = 0 := hF.trans (affine_root_eq_zero h0 h1)
  exact sub_eq_zero.mp hz

end Graph
end FactorGraphDebate
