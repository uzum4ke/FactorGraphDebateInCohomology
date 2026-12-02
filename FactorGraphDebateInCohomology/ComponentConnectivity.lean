module

public import FactorGraphDebateInCohomology.ClosedModels
public import Lean.Elab.Tactic.Omega

/-!
# Target components before and after revelation
-/

@[expose] public section

namespace FactorGraphDebate

namespace Graph.Inclusion

variable {V E W F : Type*} {K : Graph V E} {L : Graph W F}

theorem component_eq (f : Graph.Inclusion K L) {v w : V}
    (h : K.component v = K.component w) : L.component (f.vertex v) = L.component (f.vertex w) := by
  apply K.eq_of_component_eq (L.component ∘ f.vertex) _ h
  intro e
  change L.component (f.vertex (K.src e)) = L.component (f.vertex (K.dst e))
  rw [← f.src, ← f.dst]
  exact L.component_src_eq_dst _

end Graph.Inclusion

namespace FactorModel

variable {V E : Type*} [Fintype V] [Fintype E] (M : FactorModel V E)

noncomputable def collapseTo (S : M.Transcript) (v : V) : S.val := by
  classical
  exact if h : v ∈ S.val then ⟨v, h⟩ else ⟨M.target, S.property⟩

/-- Closed restriction preserves connectivity between its retained vertices. -/
theorem component_eq_restrict_closed (S : M.Transcript) (hc : M.Closed S.val)
    (v w : S.val) (h : M.graph.toGraph.component v = M.graph.toGraph.component w) :
    (M.restrict S).graph.toGraph.component v = (M.restrict S).graph.toGraph.component w := by
  classical
  let u (x : V) := (M.restrict S).graph.toGraph.component (M.collapseTo S x)
  have hu (e : E) : u (M.graph.src e) = u (M.graph.dst e) := by
    by_cases hs : M.graph.src e ∈ S.val
    · have hd := (hc e).mp hs
      have he := (M.restrict S).graph.toGraph.component_src_eq_dst ⟨e, hs, hd⟩
      simpa only [u, collapseTo, dite_eq_left hs, dite_eq_left hd, restrict] using he
    · have hd : M.graph.dst e ∉ S.val := mt (hc e).mpr hs
      simp only [u, collapseTo, dite_eq_right hs, dite_eq_right hd]
  have heq := M.graph.toGraph.eq_of_component_eq u hu h
  simpa only [u, collapseTo, dite_eq_left v.property, dite_eq_left w.property] using heq

noncomputable def componentTranscript : M.Transcript := ⟨M.targetComponent, M.target_mem_targetComponent⟩

theorem componentTranscript_connected (v : M.componentTranscript.val) :
    (M.restrict M.componentTranscript).graph.toGraph.component v =
      (M.restrict M.componentTranscript).graph.toGraph.component
        (M.restrict M.componentTranscript).target := by
  apply M.component_eq_restrict_closed M.componentTranscript M.targetComponent_closed
  exact (M.mem_targetComponent v.val).mp v.property

noncomputable def componentSize : ℕ := M.targetComponent.card

noncomputable def visibleComponentSize (S : M.Transcript) : ℕ :=
  (M.restrict S).targetComponent.card

noncomputable def visibleComponent (S : M.Transcript) : Finset V := by
  classical
  exact (M.restrict S).targetComponent.image Subtype.val

theorem visibleComponent_subset (S : M.Transcript) : M.visibleComponent S ⊆ M.targetComponent := by
  classical
  intro v hv
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
  apply (M.mem_targetComponent w.val).mpr
  exact (M.claimInclusion S).component_eq (((M.restrict S).mem_targetComponent w).mp hw)

theorem visibleComponent_subset_transcript (S : M.Transcript) : M.visibleComponent S ⊆ S.val := by
  classical
  intro v hv
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
  exact w.property

lemma card_visibleComponent (S : M.Transcript) : (M.visibleComponent S).card = M.visibleComponentSize S := by
  classical
  exact Finset.card_image_of_injective _ Subtype.val_injective

theorem visibleComponentSize_pos (S : M.Transcript) : 0 < M.visibleComponentSize S :=
  Finset.card_pos.mpr ⟨(M.restrict S).target, (M.restrict S).target_mem_targetComponent⟩

theorem visibleComponentSize_le (S : M.Transcript) : M.visibleComponentSize S ≤ M.componentSize := by
  rw [← M.card_visibleComponent]
  exact Finset.card_le_card (M.visibleComponent_subset S)

theorem visibleComponentSize_lt (S : M.Transcript) (h : ¬ M.targetComponent ⊆ S.val) :
    M.visibleComponentSize S < M.componentSize := by
  rw [← M.card_visibleComponent]
  apply Finset.card_lt_card
  apply lt_of_le_of_ne (M.visibleComponent_subset S)
  intro heq
  exact h (heq ▸ M.visibleComponent_subset_transcript S)

end FactorModel
end FactorGraphDebate
