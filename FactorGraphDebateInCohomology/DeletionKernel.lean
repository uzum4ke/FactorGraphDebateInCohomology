module

public import FactorGraphDebateInCohomology.UnitDeletionProbability

/-! # Elementary deleted cochains generate the deletion kernel -/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E : Type*} [Fintype V] [Fintype E] (K : Graph V E)

open Classical in
theorem deletion_kernel_generated (p : E → Prop) (D : Finset V) :
    (K.deletionMap p D).ker = AddSubgroup.closure
      {γ | ∃ e, ¬p e ∧ K.classOf D (Pi.single e 1) = γ} := by
  classical
  apply le_antisymm
  · intro γ hγ
    obtain ⟨c, hc, he⟩ := (K.deletionMap_kernel_iff p D γ).mp hγ
    rw [← he]
    have hs : c = ∑ e, Pi.single e (c e) := (Finset.univ_sum_single c).symm
    rw [hs, map_sum]
    apply AddSubgroup.sum_mem
    intro e _
    rcases bit_eq_zero_or_one (c e) with hz | ho
    · simp only [hz, Pi.single_zero, map_zero]
      exact AddSubgroup.zero_mem _
    · rw [ho]
      apply AddSubgroup.subset_closure
      exact ⟨e, fun hp => zero_ne_one ((hc e hp).symm.trans ho), rfl⟩
  · apply (AddSubgroup.closure_le _).2
    rintro γ ⟨e, he, rfl⟩
    change K.deletionMap p D (K.classOf D (Pi.single e 1)) = 0
    rw [K.deletionMap_classOf]
    have h : (fun f : {e // p e} => (Pi.single e (1 : Bit) : E → Bit) f.val) = 0 := by
      funext f
      have hne : f.val ≠ e := fun h => he (h ▸ f.property)
      simp [Pi.single_apply, hne, Ne.symm hne]
    rw [h, map_zero]

open Classical in
/-- The same normalization factor multiplies every boundary extension ratio. -/
theorem unit_deletion_ratio {W F : Type*} [Fintype W] [Fintype F] (L : Graph W F)
    (z : E → ℝ) (w : F → ℝ) (hz : ∀ e, 0 < z e) (hw : ∀ f, 0 < w f)
    (p : E → Prop) (q : F → Prop) (hp : ∀ e, ¬p e → z e = 1)
    (hq : ∀ f, ¬q f → w f = 1) (D : Finset V) (B : Finset W)
    (γ : K.H1 (A := Bit) D) (ν : L.H1 (A := Bit) B) :
    L.classProbability w B ν / K.classProbability z D γ =
      ((K.deletionDegree p D : ℝ) / L.deletionDegree q B) *
        ((L.restrictEdges q).classProbability (fun f => w f.val) B (L.deletionMap q B ν) /
          (K.restrictEdges p).classProbability (fun e => z e.val) D (K.deletionMap p D γ)) := by
  rw [K.classProbability_unit_deletion z hz p hp D γ,
    L.classProbability_unit_deletion w hw q hq B ν]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

end FactorGraphDebate.Graph
