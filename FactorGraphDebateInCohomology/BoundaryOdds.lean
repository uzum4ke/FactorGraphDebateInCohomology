module

public import FactorGraphDebateInCohomology.BoundaryGluing

/-!
# Cancellation and multiplication at a gluing boundary
-/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {B V E W F : Type*}
  [Fintype B] [Fintype V] [Fintype E] [Fintype W] [Fintype F]

noncomputable def boundaryOdds (K : Graph (B ⊕ V) E) (z : E → ℝ)
    (b₀ b₁ : B → Bit) : ℝ := K.boundaryPartition z b₀ / K.boundaryPartition z b₁

/-- In particular, this is the two-pin gluing rule when `B` consists of the pins. -/
theorem boundaryOdds_glue (K : Graph (B ⊕ V) E) (L : Graph (B ⊕ W) F)
    (z : E → ℝ) (w : F → ℝ) (b₀ b₁ : B → Bit) :
    (K.glueBoundary L).boundaryOdds (Sum.elim z w) b₀ b₁ =
      K.boundaryOdds z b₀ b₁ * L.boundaryOdds w b₀ b₁ := by
  simp only [boundaryOdds, boundaryPartition_glue]
  exact mul_div_mul_comm _ _ _ _

/-- Every boundary partition sum is invariant under simultaneously flipping its bits. -/
theorem boundaryPartition_flip (K : Graph (B ⊕ V) E) (z : E → ℝ) (b : B → Bit) :
    K.boundaryPartition z (fun v => b v + 1) = K.boundaryPartition z b := by
  classical
  let : DecidableEq V := Classical.decEq _
  unfold boundaryPartition
  rw [← Equiv.sum_comp (Equiv.addRight (fun _ : V => (1 : Bit)))
    (fun s => K.spinWeight z (Sum.elim b s))]
  apply Finset.sum_congr rfl
  intro s _
  have h11 : (1 : Bit) + 1 = 0 := by decide
  have h : Sum.elim (fun v => b v + 1) s =
      fun v => Sum.elim b (fun x => s x + 1) v + 1 := by
    funext v
    cases v <;> simp [add_assoc, h11]
  rw [h, K.spinWeight_add_constant]
  rfl

/-- An empty or one-vertex boundary carries no relative preference. -/
theorem boundaryPartition_eq_of_subsingleton [Subsingleton B]
    (K : Graph (B ⊕ V) E) (z : E → ℝ) (b₀ b₁ : B → Bit) :
    K.boundaryPartition z b₀ = K.boundaryPartition z b₁ := by
  classical
  by_cases he : Nonempty B
  · let v := Classical.choice he
    rcases bit_eq_zero_or_one (b₀ v - b₁ v) with h | h
    · have hb : b₀ = b₁ := by
        funext w
        have hw : w = v := Subsingleton.elim _ _
        rw [hw]
        exact sub_eq_zero.mp h
      rw [hb]
    · have hb : b₀ = fun w => b₁ w + 1 := by
        funext w
        have hw : w = v := Subsingleton.elim _ _
        rw [hw]
        calc
          b₀ v = (b₀ v - b₁ v) + b₁ v := by abel
          _ = b₁ v + 1 := by rw [h]; abel
      rw [hb, K.boundaryPartition_flip]
  · have : IsEmpty B := ⟨fun v => he ⟨v⟩⟩
    have hb : b₀ = b₁ := funext fun v => isEmptyElim v
    rw [hb]

theorem boundaryOdds_eq_one_of_subsingleton [Subsingleton B]
    (K : Graph (B ⊕ V) E) (z : E → ℝ) (hz : ∀ e, 0 < z e) (b₀ b₁ : B → Bit) :
    K.boundaryOdds z b₀ b₁ = 1 := by
  rw [boundaryOdds, K.boundaryPartition_eq_of_subsingleton z b₀ b₁]
  exact div_self (ne_of_gt (K.boundaryPartition_pos z hz b₁))

end FactorGraphDebate.Graph
