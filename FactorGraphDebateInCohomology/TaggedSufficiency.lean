module

public import FactorGraphDebateInCohomology.EdgeDependence

/-!
# The least universally sufficient set of revelation tags

Deleted vertices are retained as isolated vertices in the revealed graph. Their
free-spin factors cancel in the odds; edge identities and their tags are retained.
-/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E C : Type*} [Fintype V] [Fintype E] (K : Graph V E)

def revealedGraph (tag : E → Finset C) (S : Finset C) : Graph V {e : E // tag e ⊆ S} :=
  K.restrictEdges (fun e => tag e ⊆ S)

open Classical in
def UniversallyTagSufficient (g t : V) (tag : E → Finset C) (S : Finset C) : Prop := by
  let : DecidablePred (fun e => tag e ⊆ S) := fun p => Classical.propDecidable _
  exact ∀ z : E → ℝ, (∀ e, 0 < z e) →
    K.pinOdds z g t = (K.revealedGraph tag S).pinOdds (fun e => z e.val) g t

theorem universallyTagSufficient_iff (g t : V) (hgt : g ≠ t)
    (tag : E → Finset C) (S : Finset C) :
    K.UniversallyTagSufficient g t tag S ↔ ∀ e, K.OnPinPath g t e → tag e ⊆ S := by
  classical
  constructor
  · intro h e hP
    by_contra hnot
    have hd := (K.edgeDepends_iff_onPinPath g t hgt e).2 hP
    obtain ⟨z, hz, a, ha, hne⟩ := hd
    have hza : ∀ f, 0 < Function.update z e a f := by
      intro f
      by_cases hf : f = e
      · subst f; simpa using ha
      · simpa [Function.update_of_ne hf] using hz f
    apply hne
    rw [h _ hza, h z hz]
    have hw : (fun f : {f : E // tag f ⊆ S} => Function.update z e a f.val) =
        (fun f => z f.val) := by
      funext f
      have hf : f.val ≠ e := by intro he; exact hnot (he ▸ f.property)
      exact Function.update_of_ne hf _ _
    rw [hw]
  · intro h z hz
    have hw : (fun f : {f : E // K.OnPinPath g t f} =>
        neutralize (fun e => tag e ⊆ S) z f.val) = (fun f => z f.val) := by
      funext f
      simp only [neutralize, ite_eq_left (h f.val f.property)]
    have heq : K.pinOdds z g t = K.pinOdds (neutralize (fun e => tag e ⊆ S) z) g t := by
      rw [K.pinOdds_eq_pathSupport z hz g t hgt,
        K.pinOdds_eq_pathSupport _ (neutralize_pos _ _ hz) g t hgt, hw]
    exact heq.trans (K.pinOdds_neutralize (fun e => tag e ⊆ S) z g t)

noncomputable def requiredTranscript (g t : V) (claim : C) (tag : E → Finset C) : Finset C := by
  classical
  exact insert claim ((Finset.univ.filter (K.OnPinPath g t)).biUnion tag)

theorem requiredTranscript_subset_iff (g t : V) (claim : C) (tag : E → Finset C) (S : Finset C) :
    K.requiredTranscript g t claim tag ⊆ S ↔
      claim ∈ S ∧ ∀ e, K.OnPinPath g t e → tag e ⊆ S := by
  classical
  constructor
  · intro h
    constructor
    · exact h (Finset.mem_insert_self ..)
    · intro e he v hv
      apply h
      apply Finset.mem_insert_of_mem
      exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, hv⟩
  · rintro ⟨ht, h⟩ v hv
    rcases Finset.mem_insert.mp hv with he | hv
    · exact he ▸ ht
    · obtain ⟨e, he, hv⟩ := Finset.mem_biUnion.mp hv
      exact h e (Finset.mem_filter.mp he).2 hv

/-- The tag union is the least universally sufficient transcript containing the claim. -/
theorem least_universallyTagSufficient (g t : V) (hgt : g ≠ t) (claim : C)
    (tag : E → Finset C) (S : Finset C) (ht : claim ∈ S) :
    K.UniversallyTagSufficient g t tag S ↔ K.requiredTranscript g t claim tag ⊆ S := by
  rw [K.universallyTagSufficient_iff g t hgt, K.requiredTranscript_subset_iff]
  exact (and_iff_right ht).symm

end FactorGraphDebate.Graph
