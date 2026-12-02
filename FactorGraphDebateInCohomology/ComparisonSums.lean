module

public import FactorGraphDebateInCohomology.Judge
public import Mathlib.Logic.Equiv.Prod

/-!
# Pinned comparison sums and global bit-flip symmetry
-/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E : Type*} [Fintype V] [Fintype E] (K : Graph V E)

noncomputable def spinWeight (z : E → ℝ) (s : V → Bit) : ℝ :=
  K.edgeWeight z (K.coboundary s)

lemma spinWeight_pos (z : E → ℝ) (hz : ∀ e, 0 < z e) (s : V → Bit) :
    0 < K.spinWeight z s := K.edgeWeight_pos z hz _

lemma spinWeight_add_constant (z : E → ℝ) (s : V → Bit) (a : Bit) :
    K.spinWeight z (fun v => s v + a) = K.spinWeight z s := by
  unfold spinWeight
  congr 1
  funext e
  simp [coboundary_apply]

noncomputable def pinPartition (z : E → ℝ) (g t : V) (i : Bit) : ℝ := by
  classical
  exact ∑ s : V → Bit, if s g = 0 ∧ s t = i then K.spinWeight z s else 0

noncomputable def pinOdds (z : E → ℝ) (g t : V) : ℝ :=
  K.pinPartition z g t 0 / K.pinPartition z g t 1

theorem pinPartition_pos (z : E → ℝ) (hz : ∀ e, 0 < z e) (g t : V)
    (hgt : g ≠ t) (i : Bit) : 0 < K.pinPartition z g t i := by
  classical
  unfold pinPartition
  apply Finset.sum_pos'
  · intro s _
    split_ifs
    · exact (K.spinWeight_pos z hz s).le
    · exact le_refl _
  · refine ⟨Function.update (fun _ => 0) t i, Finset.mem_univ _, ?_⟩
    have hpin : Function.update (fun _ : V => (0 : Bit)) t i g = 0 ∧
        Function.update (fun _ : V => (0 : Bit)) t i t = i := by simp [hgt]
    rw [ite_eq_left hpin]
    exact K.spinWeight_pos z hz _

def flipAssignments (_K : Graph V E) : (V → Bit) ≃ (V → Bit) where
  toFun s v := s v + 1
  invFun s v := s v + 1
  left_inv s := by
    funext v
    have h11 : (1 : Bit) + 1 = 0 := by decide
    simp only [add_assoc, h11, add_zero]
  right_inv s := by
    funext v
    have h11 : (1 : Bit) + 1 = 0 := by decide
    simp only [add_assoc, h11, add_zero]

open Classical in
noncomputable def onePinSum (z : E → ℝ) (v : V) (i : Bit) : ℝ :=
  ∑ s : V → Bit, if s v = i then K.spinWeight z s else 0

/-- Flipping every spin pairs the two boundary fibres without changing weights. -/
theorem onePinSum_eq (z : E → ℝ) (v : V) (i : Bit) :
    K.onePinSum z v i = K.onePinSum z v 0 := by
  classical
  rcases bit_eq_zero_or_one i with rfl | rfl
  · rfl
  · unfold onePinSum
    rw [← (K.flipAssignments).sum_comp
      (fun s => if s v = 1 then K.spinWeight z s else 0)]
    apply Finset.sum_congr rfl
    intro s _
    have hi : s v + 1 = 1 ↔ s v = 0 := by simp
    change (if s v + 1 = 1 then K.spinWeight z (fun x => s x + 1) else 0) = _
    simp only [K.spinWeight_add_constant, hi]

end FactorGraphDebate.Graph
