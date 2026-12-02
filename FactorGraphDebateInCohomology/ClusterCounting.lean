module

public import FactorGraphDebateInCohomology.ClusterSpace
public import FactorGraphDebateInCohomology.SpinWeights
public import Mathlib.FieldTheory.Finiteness

/-!
# Counting assignments constant on selected edges
-/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E : Type*} [Fintype V] [Fintype E] (K : Graph V E)

noncomputable instance clusterSpaceFintype (A : Finset E) : Fintype (K.clusterSpace A) :=
  Fintype.ofFinite _

theorem clusterMultiplicity_eq_card (A : Finset E) :
    K.clusterMultiplicity A = (Fintype.card (K.clusterSpace A) : ℝ) := by
  rw [Module.card_eq_pow_finrank (K := Bit)]
  simp [clusterMultiplicity, Bit]

open Classical in
theorem clusterMultiplicity_eq_sum (A : Finset E) :
    K.clusterMultiplicity A = ∑ s : V → Bit, if s ∈ K.clusterSpace A then 1 else 0 := by
  classical
  let : DecidableEq V := Classical.decEq _
  rw [K.clusterMultiplicity_eq_card]
  have h : Fintype.card (K.clusterSpace A) =
      ∑ s : V → Bit, if s ∈ K.clusterSpace A then (1 : ℕ) else 0 := by
    simp [Fintype.card_subtype]
  exact_mod_cast h

open Classical in
theorem selected_zero_weight (A : Finset E) (s : V → Bit) :
    (K.restrictEdges (fun e => e ∈ A)).spinWeight (fun _ => 0) s =
      if s ∈ K.clusterSpace A then 1 else 0 := by
  classical
  by_cases hs : s ∈ K.clusterSpace A
  · rw [ite_eq_left hs]
    unfold spinWeight edgeWeight
    apply Finset.prod_eq_one
    intro e _
    have he : s (K.dst e.val) - s (K.src e.val) = 0 := by rw [hs e.val e.property, sub_self]
    simp only [coboundary_apply, restrictEdges, he, bitWeight_zero]
  · rw [ite_eq_right hs]
    have hex : ∃ e ∈ A, s (K.src e) ≠ s (K.dst e) := by
      by_contra! h
      exact hs h
    obtain ⟨e, he, hne⟩ := hex
    unfold spinWeight edgeWeight
    apply Finset.prod_eq_zero (Finset.mem_univ (⟨e, he⟩ : {e : E // e ∈ A}))
    have hd : s (K.dst e) - s (K.src e) ≠ 0 := fun h => hne (sub_eq_zero.mp h).symm
    simp only [coboundary_apply, restrictEdges, bitWeight]
    exact ite_eq_right hd

open Classical in
theorem product_agreement_indicator (A : Finset E) (s : V → Bit) :
    (∏ e ∈ A, if s (K.src e) = s (K.dst e) then (1 : ℝ) else 0) =
      if s ∈ K.clusterSpace A then 1 else 0 := by
  classical
  by_cases hs : s ∈ K.clusterSpace A
  · simp only [ite_eq_left hs]
    exact Finset.prod_eq_one (fun e he => ite_eq_left (hs e he))
  · rw [ite_eq_right hs]
    obtain ⟨e, he, hne⟩ : ∃ e ∈ A, s (K.src e) ≠ s (K.dst e) := by
      by_contra! h
      exact hs h
    exact Finset.prod_eq_zero he (ite_eq_right hne)

end FactorGraphDebate.Graph
