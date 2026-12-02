module

public import FactorGraphDebateInCohomology.BoundaryCancellation

/-!
# Disconnected pins have equal pinned sums
-/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E : Type*} [Fintype V] [Fintype E] (K : Graph V E)

theorem pinPartition_eq_of_disconnected (z : E → ℝ) (g t : V)
    (hgt : K.component g ≠ K.component t) (i j : Bit) :
    K.pinPartition z g t i = K.pinPartition z g t j := by
  classical
  have hne : g ≠ t := by intro h; exact hgt (h ▸ rfl)
  let D : Finset V := {g, t}
  let b : Bit → D → Bit := fun i v => if v.val = t then i else 0
  have hD : Function.Injective (fun v : D => K.component v.val) := by
    intro v w he
    apply Subtype.ext
    have hv : v.val = g ∨ v.val = t := by simpa only [D, Finset.mem_insert, Finset.mem_singleton] using v.property
    have hw : w.val = g ∨ w.val = t := by simpa only [D, Finset.mem_insert, Finset.mem_singleton] using w.property
    rcases hv with hv | hv <;> rcases hw with hw | hw
    · exact hv.trans hw.symm
    · exact (hgt (by simpa only [hv, hw] using he)).elim
    · exact (hgt (by simpa only [hv, hw] using he.symm)).elim
    · exact hv.trans hw.symm
  have hcond (s : V → Bit) (i : Bit) :
      (∀ v : D, s v.val = b i v) ↔ s g = 0 ∧ s t = i := by
    constructor
    · intro h
      exact ⟨by simpa [b, hne] using h ⟨g, by simp [D]⟩,
        by simpa [b] using h ⟨t, by simp [D]⟩⟩
    · rintro ⟨hg, ht⟩ v
      have hv : v.val = g ∨ v.val = t := by simpa only [D, Finset.mem_insert, Finset.mem_singleton] using v.property
      rcases hv with hv | hv <;> simp [b, hv, hg, ht, hne]
  have hp (i : Bit) : K.pinPartition z g t i = K.pinnedSum z D (b i) := by
    unfold pinPartition pinnedSum
    apply Finset.sum_congr rfl
    intro s _
    simp only [hcond]
    rfl
  rw [hp, hp]
  exact K.pinnedSum_eq_of_boundary_injective D hD z _ _

theorem pinOdds_eq_one_of_disconnected (z : E → ℝ) (hz : ∀ e, 0 < z e)
    (g t : V) (hgt : K.component g ≠ K.component t) : K.pinOdds z g t = 1 := by
  have hne : g ≠ t := by intro h; exact hgt (h ▸ rfl)
  rw [pinOdds, K.pinPartition_eq_of_disconnected z g t hgt 0 1]
  exact div_self (ne_of_gt (K.pinPartition_pos z hz g t hne 1))

end FactorGraphDebate.Graph
