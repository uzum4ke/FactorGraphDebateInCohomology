module

public import FactorGraphDebateInCohomology.BoundaryFibres

/-!
# Cancelling discarded components from pinned odds
-/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E : Type*} [Fintype V] [Fintype E] (K : Graph V E)

open Classical in
theorem pinPartition_factor (D : Finset V) (p : E → Prop)
    (hs : ∀ e, p e → K.src e ∈ D) (hd : ∀ e, p e → K.dst e ∈ D)
    (hD : Function.Injective (fun v : D =>
      (K.restrictEdges (fun e => ¬ p e)).component v.val))
    (z : E → ℝ) (g t : V) (hg : g ∈ D) (ht : t ∈ D) (i : Bit) :
    K.pinPartition z g t i =
      (K.boundaryCore D p hs hd).pinPartition (fun e => z e.val) ⟨g, hg⟩ ⟨t, ht⟩ i *
        (K.restrictEdges (fun e => ¬ p e)).pinnedSum (fun e => z e.val) D (fun _ => 0) := by
  classical
  let : DecidableEq D := Classical.decEq _
  rw [K.pinPartition_by_boundary D p hs hd z g t hg ht i]
  unfold boundarySum pinPartition
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  dsimp only
  rw [(K.restrictEdges (fun e => ¬ p e)).pinnedSum_eq_of_boundary_injective D hD
    (fun e => z e.val) a (fun _ => 0)]

open Classical in
theorem pinOdds_eq_core (D : Finset V) (p : E → Prop)
    (hs : ∀ e, p e → K.src e ∈ D) (hd : ∀ e, p e → K.dst e ∈ D)
    (hD : Function.Injective (fun v : D =>
      (K.restrictEdges (fun e => ¬ p e)).component v.val))
    (z : E → ℝ) (hz : ∀ e, 0 < z e) (g t : V) (hgt : g ≠ t)
    (hg : g ∈ D) (ht : t ∈ D) :
    K.pinOdds z g t = (K.boundaryCore D p hs hd).pinOdds
      (fun e => z e.val) ⟨g, hg⟩ ⟨t, ht⟩ := by
  have hC : (K.restrictEdges (fun e => ¬ p e)).pinnedSum
      (fun e => z e.val) D (fun _ => 0) ≠ 0 := by
    intro hzero
    have hp := K.pinPartition_pos z hz g t hgt 1
    rw [K.pinPartition_factor D p hs hd hD z g t hg ht, hzero, mul_zero] at hp
    exact (lt_irrefl 0 hp)
  simp only [pinOdds, K.pinPartition_factor D p hs hd hD z g t hg ht]
  exact mul_div_mul_right _ _ hC

open Classical in
noncomputable def neutralize (p : E → Prop) (z : E → ℝ) (e : E) : ℝ :=
  if p e then z e else 1

lemma neutralize_pos (p : E → Prop) (z : E → ℝ) (hz : ∀ e, 0 < z e) :
    ∀ e, 0 < neutralize p z e := by
  intro e
  unfold neutralize
  split_ifs
  · exact hz e
  · exact zero_lt_one

open Classical in
theorem spinWeight_neutralize (p : E → Prop) (z : E → ℝ) (s : V → Bit) :
    K.spinWeight (neutralize p z) s =
      (K.restrictEdges p).spinWeight (fun e => z e.val) s := by
  classical
  unfold spinWeight edgeWeight
  symm
  apply Fintype.prod_of_injective Subtype.val Subtype.val_injective
  · intro e he
    have hn : ¬ p e := by intro hp; exact he ⟨⟨e, hp⟩, rfl⟩
    simp [neutralize, hn, bitWeight]
  · intro e
    simp only [neutralize, ite_eq_left e.property, coboundary_apply, restrictEdges]

open Classical in
theorem pinOdds_neutralize (p : E → Prop) (z : E → ℝ) (g t : V) :
    K.pinOdds (neutralize p z) g t = (K.restrictEdges p).pinOdds (fun e => z e.val) g t := by
  have h (i : Bit) : K.pinPartition (neutralize p z) g t i =
      (K.restrictEdges p).pinPartition (fun e => z e.val) g t i := by
    unfold pinPartition
    apply Finset.sum_congr rfl
    intro s _
    rw [K.spinWeight_neutralize]
  simp only [pinOdds, h]

open Classical in
/-- A boundary that meets every discarded component at most once permits deletion. -/
theorem pinOdds_delete (D : Finset V) (p : E → Prop)
    (hs : ∀ e, p e → K.src e ∈ D) (hd : ∀ e, p e → K.dst e ∈ D)
    (hD : Function.Injective (fun v : D =>
      (K.restrictEdges (fun e => ¬ p e)).component v.val))
    (z : E → ℝ) (hz : ∀ e, 0 < z e) (g t : V) (hgt : g ≠ t)
    (hg : g ∈ D) (ht : t ∈ D) :
    K.pinOdds z g t = (K.restrictEdges p).pinOdds (fun e => z e.val) g t := by
  have hw : (fun e : {e : E // p e} => neutralize p z e.val) =
      (fun e => z e.val) := by
    funext e
    simp [neutralize, e.property]
  have h₁ := K.pinOdds_eq_core D p hs hd hD z hz g t hgt hg ht
  have h₂ := K.pinOdds_eq_core D p hs hd hD (neutralize p z) (neutralize_pos p z hz)
    g t hgt hg ht
  rw [hw] at h₂
  exact h₁.trans (h₂.symm.trans (K.pinOdds_neutralize p z g t))

end FactorGraphDebate.Graph
