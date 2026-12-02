module

public import FactorGraphDebateInCohomology.ComparisonSums

/-!
# Gluing comparison graphs along a shared boundary

`B` indexes shared vertices; `V` and `W` index disjoint interiors. Thus the
construction retains every original edge identity and describes a general
edge-disjoint gluing after relabeling vertices.
-/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {B V E W F : Type*}

def glueBoundary (K : Graph (B ⊕ V) E) (L : Graph (B ⊕ W) F) :
    Graph (B ⊕ (V ⊕ W)) (E ⊕ F) where
  src := Sum.elim
    (fun e => (K.src e).map id Sum.inl) (fun e => (L.src e).map id Sum.inr)
  dst := Sum.elim
    (fun e => (K.dst e).map id Sum.inl) (fun e => (L.dst e).map id Sum.inr)

variable [Fintype B] [Fintype V] [Fintype E] [Fintype W] [Fintype F]

noncomputable def boundaryPartition (K : Graph (B ⊕ V) E) (z : E → ℝ)
    (b : B → Bit) : ℝ := by
  classical
  exact ∑ s : V → Bit, K.spinWeight z (Sum.elim b s)

theorem boundaryPartition_pos (K : Graph (B ⊕ V) E) (z : E → ℝ)
    (hz : ∀ e, 0 < z e) (b : B → Bit) : 0 < K.boundaryPartition z b := by
  classical
  exact Finset.sum_pos (fun s _ => K.spinWeight_pos z hz _) Finset.univ_nonempty

theorem glueBoundary_weight (K : Graph (B ⊕ V) E) (L : Graph (B ⊕ W) F)
    (z : E → ℝ) (w : F → ℝ) (b : B → Bit) (s : V → Bit) (u : W → Bit) :
    (K.glueBoundary L).spinWeight (Sum.elim z w) (Sum.elim b (Sum.elim s u)) =
      K.spinWeight z (Sum.elim b s) * L.spinWeight w (Sum.elim b u) := by
  unfold spinWeight edgeWeight
  rw [Fintype.prod_sum_type]
  congr 1
  · apply Finset.prod_congr rfl
    intro e _
    have hs : Sum.elim b (Sum.elim s u) ((K.src e).map id Sum.inl) =
        Sum.elim b s (K.src e) := by cases K.src e <;> rfl
    have hd : Sum.elim b (Sum.elim s u) ((K.dst e).map id Sum.inl) =
        Sum.elim b s (K.dst e) := by cases K.dst e <;> rfl
    simp only [coboundary_apply, glueBoundary, Sum.elim_inl, hs, hd]
  · apply Finset.prod_congr rfl
    intro e _
    have hs : Sum.elim b (Sum.elim s u) ((L.src e).map id Sum.inr) =
        Sum.elim b u (L.src e) := by cases L.src e <;> rfl
    have hd : Sum.elim b (Sum.elim s u) ((L.dst e).map id Sum.inr) =
        Sum.elim b u (L.dst e) := by cases L.dst e <;> rfl
    simp only [coboundary_apply, glueBoundary, Sum.elim_inr, hs, hd]

/-- Summing the fibre product of labelings multiplies the boundary partition sums. -/
theorem boundaryPartition_glue (K : Graph (B ⊕ V) E) (L : Graph (B ⊕ W) F)
    (z : E → ℝ) (w : F → ℝ) (b : B → Bit) :
    (K.glueBoundary L).boundaryPartition (Sum.elim z w) b =
      K.boundaryPartition z b * L.boundaryPartition w b := by
  classical
  let : DecidableEq (V ⊕ W) := Classical.decEq _
  let : DecidableEq V := Classical.decEq _
  let : DecidableEq W := Classical.decEq _
  unfold boundaryPartition
  rw [← (Equiv.sumArrowEquivProdArrow V W Bit).symm.sum_comp,
    Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  exact glueBoundary_weight K L z w b s u

end FactorGraphDebate.Graph
