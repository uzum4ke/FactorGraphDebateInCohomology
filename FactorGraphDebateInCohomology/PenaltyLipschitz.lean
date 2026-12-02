module

public import FactorGraphDebateInCohomology.AffinePenalty

/-! # Explicit perturbation bounds on the closed penalty cube -/

@[expose] public section

namespace FactorGraphDebate

theorem abs_prod_sub_prod_le_card {I : Type*} (s : Finset I) (a b : I → ℝ)
    (δ : ℝ) (hδ : 0 ≤ δ) (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1)
    (hb : ∀ i ∈ s, 0 ≤ b i ∧ b i ≤ 1)
    (hd : ∀ i ∈ s, |a i - b i| ≤ δ) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ (s.card : ℝ) * δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      have hai := ha i (Finset.mem_insert_self _ _)
      have hbi := hb i (Finset.mem_insert_self _ _)
      have has := fun j hj => ha j (Finset.mem_insert_of_mem hj)
      have hbs := fun j hj => hb j (Finset.mem_insert_of_mem hj)
      have hds := fun j hj => hd j (Finset.mem_insert_of_mem hj)
      have hprod : |∏ j ∈ s, b j| ≤ 1 := by
        rw [abs_of_nonneg (Finset.prod_nonneg (fun j hj => (hbs j hj).1))]
        exact Finset.prod_le_one₀ (fun j hj => (hbs j hj).1) (fun j hj => (hbs j hj).2)
      rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
        Nat.cast_add, Nat.cast_one]
      calc
        _ = |a i * ((∏ j ∈ s, a j) - ∏ j ∈ s, b j) +
            (a i - b i) * ∏ j ∈ s, b j| := by congr 1; ring
        _ ≤ |a i| * |(∏ j ∈ s, a j) - ∏ j ∈ s, b j| +
            |a i - b i| * |∏ j ∈ s, b j| := by
          simpa only [abs_mul] using abs_add_le
            (a i * ((∏ j ∈ s, a j) - ∏ j ∈ s, b j))
            ((a i - b i) * ∏ j ∈ s, b j)
        _ ≤ 1 * ((s.card : ℝ) * δ) + δ * 1 := by
          exact add_le_add
            (mul_le_mul (by simpa only [abs_of_nonneg hai.1] using hai.2)
              (ih has hbs hds) (abs_nonneg _) zero_le_one)
            (mul_le_mul (hd i (Finset.mem_insert_self _ _)) hprod
              (abs_nonneg _) hδ)
        _ = _ := by ring

namespace Graph

variable {V E : Type*} [Fintype V] [Fintype E] (K : Graph V E)

theorem signedWeight_dist_le (y z : E → ℝ) (α : E → Bit) (s : V → Bit)
    (δ : ℝ) (hδ : 0 ≤ δ) (hy : ∀ e, 0 ≤ y e ∧ y e ≤ 1)
    (hz : ∀ e, 0 ≤ z e ∧ z e ≤ 1) (hd : ∀ e, |y e - z e| ≤ δ) :
    |K.signedWeight y α s - K.signedWeight z α s| ≤ (Fintype.card E : ℝ) * δ := by
  unfold signedWeight
  apply abs_prod_sub_prod_le_card _ _ _ δ hδ
  · intro e _
    unfold bitWeight
    split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact hy e
  · intro e _
    unfold bitWeight
    split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact hz e
  · intro e _
    unfold bitWeight
    split_ifs
    · simpa using hδ
    · exact hd e

open Classical in
theorem signedPinPartition_dist_le (y z : E → ℝ) (α : E → Bit) (g t : V) (i : Bit)
    (δ : ℝ) (hδ : 0 ≤ δ) (hy : ∀ e, 0 ≤ y e ∧ y e ≤ 1)
    (hz : ∀ e, 0 ≤ z e ∧ z e ≤ 1) (hd : ∀ e, |y e - z e| ≤ δ) :
    |K.signedPinPartition y α g t i - K.signedPinPartition z α g t i| ≤
      (Fintype.card (V → Bit) : ℝ) * (Fintype.card E : ℝ) * δ := by
  classical
  unfold signedPinPartition
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ s : V → Bit, |(if s g = 0 ∧ s t = i then K.signedWeight y α s else 0) -
        (if s g = 0 ∧ s t = i then K.signedWeight z α s else 0)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s : V → Bit, (Fintype.card E : ℝ) * δ := by
      apply Finset.sum_le_sum
      intro s _
      split_ifs
      · exact K.signedWeight_dist_le y z α s δ hδ hy hz hd
      · simpa only [sub_self, abs_zero] using
          mul_nonneg (Nat.cast_nonneg (Fintype.card E)) hδ
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

open Classical in
theorem signedDifference_dist_le (y z : E → ℝ) (α : E → Bit) (g t : V)
    (R δ : ℝ) (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hy : ∀ e, 0 ≤ y e ∧ y e ≤ 1)
    (hz : ∀ e, 0 ≤ z e ∧ z e ≤ 1) (hd : ∀ e, |y e - z e| ≤ δ) :
    |(K.signedPinPartition y α g t 0 - R * K.signedPinPartition y α g t 1) -
      (K.signedPinPartition z α g t 0 - R * K.signedPinPartition z α g t 1)| ≤
      (Fintype.card (V → Bit) : ℝ) * (Fintype.card E : ℝ) * (1 + R) * δ := by
  have h0 := K.signedPinPartition_dist_le y z α g t 0 δ hδ hy hz hd
  have h1 := K.signedPinPartition_dist_le y z α g t 1 δ hδ hy hz hd
  calc
    _ = |(K.signedPinPartition y α g t 0 - K.signedPinPartition z α g t 0) -
        R * (K.signedPinPartition y α g t 1 - K.signedPinPartition z α g t 1)| := by
      congr 1; ring
    _ ≤ |K.signedPinPartition y α g t 0 - K.signedPinPartition z α g t 0| +
        R * |K.signedPinPartition y α g t 1 - K.signedPinPartition z α g t 1| := by
      simpa only [sub_eq_add_neg, abs_neg, abs_mul, abs_of_nonneg hR] using
        abs_add_le
          (K.signedPinPartition y α g t 0 - K.signedPinPartition z α g t 0)
          (-(R * (K.signedPinPartition y α g t 1 - K.signedPinPartition z α g t 1)))
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left h1 hR]

end Graph
end FactorGraphDebate
