module

public import FactorGraphDebateInCohomology.PathLabeling
public import FactorGraphDebateInCohomology.BalancedLogOdds

/-! # A zero-penalty path face forces its preferred endpoint parity -/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E : Type*} [Fintype V] [Fintype E] (K : Graph V E)

noncomputable def pathFace {g t : V} (p : K.EdgeWalk g t) (e : E) : ℝ := by
  classical
  exact if e ∈ p.edges then 0 else 1

open Classical in
theorem signedWeight_pathFace {g t : V} (p : K.EdgeWalk g t) (α : E → Bit) (s : V → Bit) :
    K.signedWeight (K.pathFace p) α s =
      if ∀ e ∈ p.edges, K.coboundary s e = α e then 1 else 0 := by
  classical
  by_cases hs : ∀ e ∈ p.edges, K.coboundary s e = α e
  · rw [ite_eq_left hs]
    apply Finset.prod_eq_one
    intro e _
    by_cases he : e ∈ p.edges
    · simp only [pathFace, ite_eq_left he, hs e he, bit_add_self, bitWeight_zero]
    · rw [show K.pathFace p e = 1 from ite_eq_right he]
      unfold bitWeight
      split_ifs <;> rfl
  · rw [ite_eq_right hs]
    push_neg at hs
    obtain ⟨e, he, hne⟩ := hs
    have hd : K.coboundary s e + α e ≠ 0 := by
      intro h
      have hh := eq_neg_of_add_eq_zero_left h
      exact hne (by simpa only [bit_neg] using hh)
    apply Finset.prod_eq_zero (Finset.mem_univ e)
    simp only [pathFace, ite_eq_left he, bitWeight]
    exact ite_eq_right hd

theorem pathFace_forces_parity {g t : V} (p : K.EdgeWalk g t) (α : E → Bit)
    (s : V → Bit) (hs : ∀ e ∈ p.edges, K.coboundary s e = α e) :
    s t - s g = p.parity α := by
  rw [← p.parity_coboundary]
  unfold EdgeWalk.parity
  congr 1
  exact List.map_congr_left hs

theorem signedPinPartition_pathFace_wrong {g t : V} (p : K.EdgeWalk g t) (α : E → Bit)
    (j : Bit) (hj : j ≠ p.parity α) : K.signedPinPartition (K.pathFace p) α g t j = 0 := by
  classical
  unfold signedPinPartition
  apply Finset.sum_eq_zero
  intro s _
  by_cases hpin : s g = 0 ∧ s t = j
  · rw [ite_eq_left hpin, K.signedWeight_pathFace]
    apply ite_eq_right
    intro h
    have he := K.pathFace_forces_parity p α s h
    rw [hpin.1, hpin.2, sub_zero] at he
    exact hj he
  · exact ite_eq_right hpin

theorem signedPinPartition_pathFace_correct {g t : V} (p : K.EdgeWalk g t) (hp : p.IsPath)
    (α : E → Bit) : 1 ≤ K.signedPinPartition (K.pathFace p) α g t (p.parity α) := by
  classical
  obtain ⟨s, hg, ht, hs⟩ := p.exists_labeling hp α
  have ht' : K.signedWeight (K.pathFace p) α s = 1 := by
    rw [K.signedWeight_pathFace]
    exact ite_eq_left hs
  have hsum := Finset.single_le_sum (s := Finset.univ)
    (f := fun u : V → Bit => if u g = 0 ∧ u t = p.parity α then
      K.signedWeight (K.pathFace p) α u else 0) (a := s) (fun u _ => by
        split_ifs
        · rw [K.signedWeight_pathFace]
          split_ifs <;> norm_num
        · exact le_rfl) (Finset.mem_univ s)
  simpa only [signedPinPartition, hg, ht, and_self, ite_true, ht'] using hsum

end FactorGraphDebate.Graph
