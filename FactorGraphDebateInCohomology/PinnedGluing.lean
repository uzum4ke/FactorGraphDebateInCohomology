module

public import FactorGraphDebateInCohomology.BoundaryOdds

/-!
# Gluing rules with the pins explicitly retained
-/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {B V E W F : Type*}

def leftGlueVertex : B ⊕ V → B ⊕ (V ⊕ W) := Sum.map id Sum.inl

def glueAssignments : (B ⊕ (V ⊕ W) → Bit) ≃ (B ⊕ V → Bit) × (W → Bit) where
  toFun s := (s ∘ leftGlueVertex, fun w => s (.inr (.inr w)))
  invFun s := Sum.elim (fun b => s.1 (.inl b)) (Sum.elim (fun v => s.1 (.inr v)) s.2)
  left_inv s := by funext v; rcases v with b | (v | w) <;> rfl
  right_inv s := by
    apply Prod.ext
    · funext v; cases v <;> rfl
    · rfl

variable [Fintype B] [Fintype V] [Fintype E] [Fintype W] [Fintype F]

theorem glueAssignments_weight (K : Graph (B ⊕ V) E) (L : Graph (B ⊕ W) F)
    (z : E → ℝ) (w : F → ℝ) (s : B ⊕ V → Bit) (a : W → Bit) :
    (K.glueBoundary L).spinWeight (Sum.elim z w) (glueAssignments.symm (s, a)) =
      K.spinWeight z s * L.spinWeight w (Sum.elim (fun b => s (.inl b)) a) := by
  have hs : Sum.elim (fun b => s (.inl b)) (fun v => s (.inr v)) = s := by
    funext v; cases v <;> rfl
  have hassign : glueAssignments.symm (s, a) =
      Sum.elim (fun b => s (.inl b)) (Sum.elim (fun v => s (.inr v)) a) := rfl
  rw [hassign]
  simpa only [hs] using glueBoundary_weight K L z w
    (fun b => s (.inl b)) (fun v => s (.inr v)) a

theorem pinPartition_glue_subsingleton [Subsingleton B]
    (K : Graph (B ⊕ V) E) (L : Graph (B ⊕ W) F)
    (z : E → ℝ) (w : F → ℝ) (g t : B ⊕ V) (i : Bit) :
    (K.glueBoundary L).pinPartition (Sum.elim z w) (leftGlueVertex g) (leftGlueVertex t) i =
      K.pinPartition z g t i * L.boundaryPartition w (fun _ => 0) := by
  classical
  let : DecidableEq (B ⊕ (V ⊕ W)) := Classical.decEq _
  let : DecidableEq (B ⊕ V) := Classical.decEq _
  let : DecidableEq W := Classical.decEq _
  unfold pinPartition
  rw [← glueAssignments.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  have hp (a : W → Bit) (v : B ⊕ V) :
      glueAssignments.symm (s, a) (leftGlueVertex v) = s v := by cases v <;> rfl
  simp_rw [hp, glueAssignments_weight]
  have hmsg : (∑ a : W → Bit, L.spinWeight w (Sum.elim (fun b => s (.inl b)) a)) =
      L.boundaryPartition w (fun _ => 0) := L.boundaryPartition_eq_of_subsingleton _ _ _
  by_cases hpin : s g = 0 ∧ s t = i
  · simp only [hpin, and_true, true_and, ite_true, ← Finset.mul_sum, hmsg]
  · simp only [hpin, ite_false, zero_mul, Finset.sum_const_zero]

/-- Gluing at an empty or one-vertex intersection cancels from the odds. -/
theorem pinOdds_glue_subsingleton [Subsingleton B]
    (K : Graph (B ⊕ V) E) (L : Graph (B ⊕ W) F)
    (z : E → ℝ) (w : F → ℝ) (hw : ∀ e, 0 < w e) (g t : B ⊕ V) :
    (K.glueBoundary L).pinOdds (Sum.elim z w) (leftGlueVertex g) (leftGlueVertex t) =
      K.pinOdds z g t := by
  simp only [pinOdds, pinPartition_glue_subsingleton]
  exact mul_div_mul_right _ _ (ne_of_gt (L.boundaryPartition_pos w hw _))

def twoPinLabel (i : Bit) (b : Bool) : Bit := if b then i else 0

theorem pinPartition_eq_boundaryPartition (K : Graph (Bool ⊕ V) E) (z : E → ℝ) (i : Bit) :
    K.pinPartition z (.inl false) (.inl true) i = K.boundaryPartition z (twoPinLabel i) := by
  classical
  let : DecidableEq (Bool ⊕ V) := Classical.decEq _
  let : DecidableEq Bool := Classical.decEq _
  let : DecidableEq V := Classical.decEq _
  unfold pinPartition boundaryPartition
  rw [← (Equiv.sumArrowEquivProdArrow Bool V Bit).symm.sum_comp,
    Fintype.sum_prod_type, Finset.sum_eq_single (twoPinLabel i)]
  · simp [twoPinLabel, Equiv.sumArrowEquivProdArrow]
  · intro b _ hb
    have hnot : ¬ (b false = 0 ∧ b true = i) := by
      rintro ⟨h0, h1⟩
      apply hb
      funext j
      cases j <;> simp [twoPinLabel, h0, h1]
    simp [Equiv.sumArrowEquivProdArrow, hnot]
  · simp

/-- Gluing at the two pins multiplies the pinned odds. -/
theorem pinOdds_glue_twoPins (K : Graph (Bool ⊕ V) E) (L : Graph (Bool ⊕ W) F)
    (z : E → ℝ) (w : F → ℝ) :
    (K.glueBoundary L).pinOdds (Sum.elim z w) (.inl false) (.inl true) =
      K.pinOdds z (.inl false) (.inl true) * L.pinOdds w (.inl false) (.inl true) := by
  simp only [pinOdds, pinPartition_eq_boundaryPartition, boundaryPartition_glue]
  exact mul_div_mul_comm _ _ _ _

end FactorGraphDebate.Graph
