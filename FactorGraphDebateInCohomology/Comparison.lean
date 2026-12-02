module

public import FactorGraphDebateInCohomology.PairCoordinates
public import FactorGraphDebateInCohomology.RelativeCohomology

/-!
# Tagged comparison presentation

`none` is the reference vertex. Each unary contributes one edge and each pair
contributes three distinct edges. Restricting the factor model first gives the
comparison presentation of a transcript, with no hidden factors activated.
-/

@[expose] public section

namespace FactorGraphDebate

inductive ComparisonEdge (V E : Type*)
  | unary : V → ComparisonEdge V E
  | leftField : E → ComparisonEdge V E
  | rightField : E → ComparisonEdge V E
  | interaction : E → ComparisonEdge V E
  deriving DecidableEq

namespace ComparisonEdge

def equivSum (V E : Type*) : ComparisonEdge V E ≃ V ⊕ (E ⊕ E ⊕ E) where
  toFun
    | .unary v => .inl v
    | .leftField e => .inr (.inl e)
    | .rightField e => .inr (.inr (.inl e))
    | .interaction e => .inr (.inr (.inr e))
  invFun
    | .inl v => .unary v
    | .inr (.inl e) => .leftField e
    | .inr (.inr (.inl e)) => .rightField e
    | .inr (.inr (.inr e)) => .interaction e
  left_inv e := by cases e <;> rfl
  right_inv e := by rcases e with v | (e | (e | e)) <;> rfl

instance {V E : Type*} [Fintype V] [Fintype E] : Fintype (ComparisonEdge V E) :=
  Fintype.ofEquiv _ (equivSum V E).symm

lemma prod_eq {V E R : Type*} [Fintype V] [Fintype E] [CommMonoid R]
    (f : ComparisonEdge V E → R) :
    ∏ e, f e = (∏ v, f (.unary v)) *
      ((∏ e, f (.leftField e)) * ((∏ e, f (.rightField e)) * ∏ e, f (.interaction e))) := by
  rw [← (equivSum V E).symm.prod_comp f]
  simp [Fintype.prod_sum_type, equivSum]

end ComparisonEdge

namespace FactorModel

variable {V E : Type*} (M : FactorModel V E)

def comparisonGraph : Graph (Option V) (ComparisonEdge V E) where
  src
    | .unary _ | .leftField _ | .rightField _ => none
    | .interaction e => some (M.graph.src e)
  dst
    | .unary v => some v
    | .leftField e => some (M.graph.src e)
    | .rightField e => some (M.graph.dst e)
    | .interaction e => some (M.graph.dst e)

noncomputable def comparisonWeight : ComparisonEdge V E → ℝ
  | .unary v => M.unary v 1 / M.unary v 0
  | .leftField e => (M.pairCoordinates e).a
  | .rightField e => (M.pairCoordinates e).b
  | .interaction e => (M.pairCoordinates e).c

lemma comparisonWeight_pos (e : ComparisonEdge V E) : 0 < M.comparisonWeight e := by
  cases e with
  | unary v => exact div_pos (M.unary_pos v 1) (M.unary_pos v 0)
  | leftField e => exact (M.pairCoordinates e).a_pos
  | rightField e => exact (M.pairCoordinates e).b_pos
  | interaction e => exact (M.pairCoordinates e).c_pos

/-- The active presentation retains all vertices and only non-unit comparisons. -/
noncomputable def activeComparisonGraph :
    Graph (Option V) {e : ComparisonEdge V E // M.comparisonWeight e ≠ 1} :=
  M.comparisonGraph.restrictEdges (fun e => M.comparisonWeight e ≠ 1)

def comparisonTag [DecidableEq V] : ComparisonEdge V E → Finset V
  | .unary v => {v}
  | .leftField e | .rightField e | .interaction e => {M.graph.src e, M.graph.dst e}

def referenceExtension (_M : FactorModel V E) (s : V → Bit) : Option V → Bit
  | none => 0
  | some v => s v

variable [Fintype V] [Fintype E]

noncomputable def kappa : ℝ := (∏ v, M.unary v 0) * ∏ e, M.pair e 0 0

lemma kappa_pos : 0 < M.kappa :=
  mul_pos (Finset.prod_pos fun v _ => M.unary_pos v 0)
    (Finset.prod_pos fun e _ => M.pair_pos e 0 0)

noncomputable def comparisonAssignmentWeight (s : Option V → Bit) : ℝ :=
  ∏ e, bitWeight (M.comparisonWeight e) (M.comparisonGraph.coboundary s e)

/-- The inclusion of a transcript's edge identities into the full presentation. -/
def comparisonEdgeInclusion (S : M.Transcript) :
    ComparisonEdge S.val (M.VisibleEdge S) → ComparisonEdge V E
  | .unary v => .unary v.val
  | .leftField e => .leftField e.val
  | .rightField e => .rightField e.val
  | .interaction e => .interaction e.val

omit [Fintype V] [Fintype E] in
lemma comparisonEdgeInclusion_injective (S : M.Transcript) :
    Function.Injective (M.comparisonEdgeInclusion S) := by
  intro e f h
  cases e <;> cases f <;>
    simp only [comparisonEdgeInclusion, ComparisonEdge.unary.injEq,
      ComparisonEdge.leftField.injEq, ComparisonEdge.rightField.injEq,
      ComparisonEdge.interaction.injEq, reduceCtorEq] at h ⊢
  all_goals exact Subtype.ext h

omit [Fintype V] [Fintype E] in
lemma comparisonEdgeInclusion_src (S : M.Transcript)
    (e : ComparisonEdge S.val (M.VisibleEdge S)) :
    Option.map Subtype.val ((M.restrict S).comparisonGraph.src e) =
      M.comparisonGraph.src (M.comparisonEdgeInclusion S e) := by
  cases e <;> rfl

omit [Fintype V] [Fintype E] in
lemma comparisonEdgeInclusion_dst (S : M.Transcript)
    (e : ComparisonEdge S.val (M.VisibleEdge S)) :
    Option.map Subtype.val ((M.restrict S).comparisonGraph.dst e) =
      M.comparisonGraph.dst (M.comparisonEdgeInclusion S e) := by
  cases e <;> rfl

omit [Fintype V] [Fintype E] in
lemma comparisonEdgeInclusion_weight (S : M.Transcript)
    (e : ComparisonEdge S.val (M.VisibleEdge S)) :
    (M.restrict S).comparisonWeight e =
      M.comparisonWeight (M.comparisonEdgeInclusion S e) := by
  cases e <;> rfl

omit [Fintype V] [Fintype E] in
open Classical in
/-- Every comparison retains the visibility tag of its source factor. -/
lemma comparisonEdgeInclusion_tag (S : M.Transcript)
    (e : ComparisonEdge S.val (M.VisibleEdge S)) :
    M.comparisonTag (M.comparisonEdgeInclusion S e) ⊆ S.val := by
  classical
  cases e with
  | unary v =>
      intro w hw
      have hw' : w = v.val := by simpa [comparisonTag, comparisonEdgeInclusion] using hw
      rw [hw']
      exact v.property
  | leftField e | rightField e | interaction e =>
      intro w hw
      have hw' : w = M.graph.src e.val ∨ w = M.graph.dst e.val := by
        simpa [comparisonTag, comparisonEdgeInclusion] using hw
      rcases hw' with rfl | rfl
      · exact e.property.1
      · exact e.property.2

omit [Fintype V] [Fintype E] in
open Classical in
/-- Conversely, a comparison appears exactly when its entire tag is visible. -/
lemma mem_range_comparisonEdgeInclusion (S : M.Transcript) (e : ComparisonEdge V E) :
    e ∈ Set.range (M.comparisonEdgeInclusion S) ↔ M.comparisonTag e ⊆ S.val := by
  classical
  constructor
  · rintro ⟨e, rfl⟩
    exact M.comparisonEdgeInclusion_tag S e
  · intro h
    cases e with
    | unary v =>
        have hv : v ∈ S.val := h (by simp [comparisonTag])
        exact ⟨.unary ⟨v, hv⟩, rfl⟩
    | leftField e =>
        have hs : M.graph.src e ∈ S.val := h (by simp [comparisonTag])
        have ht : M.graph.dst e ∈ S.val := h (by simp [comparisonTag])
        exact ⟨.leftField ⟨e, hs, ht⟩, rfl⟩
    | rightField e =>
        have hs : M.graph.src e ∈ S.val := h (by simp [comparisonTag])
        have ht : M.graph.dst e ∈ S.val := h (by simp [comparisonTag])
        exact ⟨.rightField ⟨e, hs, ht⟩, rfl⟩
    | interaction e =>
        have hs : M.graph.src e ∈ S.val := h (by simp [comparisonTag])
        have ht : M.graph.dst e ∈ S.val := h (by simp [comparisonTag])
        exact ⟨.interaction ⟨e, hs, ht⟩, rfl⟩

omit [Fintype V] [Fintype E] in
lemma unary_eq_comparison (v : V) (i : Bit) :
    M.unary v i = M.unary v 0 * bitWeight (M.unary v 1 / M.unary v 0) i := by
  rcases bit_eq_zero_or_one i with rfl | rfl
  · simp
  · simp only [bitWeight_one]
    exact (mul_div_cancel₀ _ (ne_of_gt (M.unary_pos v 0))).symm

/-- Comparison coordinates preserve every assignment weight (`eq:comparison-weight`). -/
theorem assignmentWeight_eq_comparison (s : V → Bit) :
    M.assignmentWeight s = M.kappa * M.comparisonAssignmentWeight (M.referenceExtension s) := by
  classical
  have hu : (∏ v, M.unary v (s v)) =
      (∏ v, M.unary v 0) * ∏ v, bitWeight (M.comparisonWeight (.unary v)) (s v) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun v _ => M.unary_eq_comparison v (s v))
  have hp : (∏ e, M.pair e (s (M.graph.src e)) (s (M.graph.dst e))) =
      (∏ e, M.pair e 0 0) *
        ∏ e, (M.pairCoordinates e).table (s (M.graph.src e)) (s (M.graph.dst e)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun e _ => M.pair_eq_comparisons e _ _)
  rw [assignmentWeight, hu, hp]
  simp only [kappa, comparisonAssignmentWeight]
  have he : (∏ e, bitWeight (M.comparisonWeight e)
      (M.comparisonGraph.coboundary (M.referenceExtension s) e)) =
      (∏ v, bitWeight (M.comparisonWeight (.unary v)) (s v)) *
        ∏ e, (M.pairCoordinates e).table (s (M.graph.src e)) (s (M.graph.dst e)) := by
    rw [ComparisonEdge.prod_eq]
    simp only [comparisonGraph, Graph.coboundary_apply, referenceExtension, comparisonWeight,
      sub_zero, PairCoordinates.table, Finset.prod_mul_distrib]
    ring
  rw [he]
  ring

end FactorModel
end FactorGraphDebate
