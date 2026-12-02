module

public import FactorGraphDebateInCohomology.TheoremA
public import FactorGraphDebateInCohomology.ClassLaw

/-!
# Canonical restriction between transcripts
-/

@[expose] public section

namespace FactorGraphDebate.FactorModel

variable {V E : Type*} [Fintype V] [Fintype E] (M : FactorModel V E)

@[reducible] def transcriptInclusion (S T : M.Transcript) (h : S.val ⊆ T.val) :
    Graph.Inclusion (M.restrict S).comparisonGraph (M.restrict T).comparisonGraph where
  vertex := Option.map (fun v => ⟨v.val, h v.property⟩)
  edge
    | .unary v => .unary ⟨v.val, h v.property⟩
    | .leftField e => .leftField ⟨e.val, h e.property.1, h e.property.2⟩
    | .rightField e => .rightField ⟨e.val, h e.property.1, h e.property.2⟩
    | .interaction e => .interaction ⟨e.val, h e.property.1, h e.property.2⟩
  src e := by cases e <;> rfl
  dst e := by cases e <;> rfl

@[reducible] def fullInclusion (S : M.Transcript) : Graph.Inclusion (M.restrict S).comparisonGraph M.comparisonGraph where
  vertex := Option.map Subtype.val
  edge := M.comparisonEdgeInclusion S
  src e := (M.comparisonEdgeInclusion_src S e).symm
  dst e := (M.comparisonEdgeInclusion_dst S e).symm

lemma transcriptInclusion_injective (S T : M.Transcript) (h : S.val ⊆ T.val) :
    Function.Injective (M.transcriptInclusion S T h).edge := by
  intro e f hef
  apply M.comparisonEdgeInclusion_injective S
  have he := congrArg (M.comparisonEdgeInclusion T) hef
  have hcomp (e : ComparisonEdge S.val (M.VisibleEdge S)) :
      M.comparisonEdgeInclusion T ((M.transcriptInclusion S T h).edge e) =
        M.comparisonEdgeInclusion S e := by cases e <;> rfl
  simpa only [hcomp] using he

lemma transcriptInclusion_weight (S T : M.Transcript) (h : S.val ⊆ T.val)
    (e : ComparisonEdge S.val (M.VisibleEdge S)) :
    (M.restrict T).comparisonWeight ((M.transcriptInclusion S T h).edge e) =
      (M.restrict S).comparisonWeight e := by cases e <;> rfl

lemma transcriptInclusion_pins (S T : M.Transcript) (h : S.val ⊆ T.val)
    (v : Option S.val) (hv : v ∈ (M.restrict S).pins) :
    (M.transcriptInclusion S T h).vertex v ∈ (M.restrict T).pins := by
  classical
  have hv' : v = none ∨ v = some (M.restrict S).target := by simpa [pins] using hv
  rcases hv' with rfl | rfl <;> simp [transcriptInclusion, pins, restrict]

lemma fullInclusion_pins (S : M.Transcript) (v : Option S.val)
    (hv : v ∈ (M.restrict S).pins) : (M.fullInclusion S).vertex v ∈ M.pins := by
  classical
  have hv' : v = none ∨ v = some (M.restrict S).target := by simpa [pins] using hv
  rcases hv' with rfl | rfl <;> simp [fullInclusion, pins, restrict]

@[reducible] noncomputable def restrictClass (S T : M.Transcript) (h : S.val ⊆ T.val) :
    (M.restrict T).comparisonGraph.H1 (A := Bit) (M.restrict T).pins →+
      (M.restrict S).comparisonGraph.H1 (A := Bit) (M.restrict S).pins :=
  (M.transcriptInclusion S T h).restriction _ _ (M.transcriptInclusion_pins S T h)

@[reducible] noncomputable def restrictFullClass (S : M.Transcript) : M.comparisonGraph.H1 (A := Bit) M.pins →+
    (M.restrict S).comparisonGraph.H1 (A := Bit) (M.restrict S).pins :=
  (M.fullInclusion S).restriction _ _ (M.fullInclusion_pins S)

lemma restrictClass_boundary (S T : M.Transcript) (h : S.val ⊆ T.val) (i : Bit) :
    M.restrictClass S T h ((M.restrict T).comparisonGraph.boundaryClass
      (M.restrict T).pins ((M.restrict T).pinLabel i)) =
    (M.restrict S).comparisonGraph.boundaryClass (M.restrict S).pins ((M.restrict S).pinLabel i) := by
  classical
  apply Graph.Inclusion.restriction_boundaryClass
  intro v
  have hv : v.val = none ∨ v.val = some (M.restrict S).target := by simpa [pins] using v.property
  rcases hv with hv | hv <;> simp [pinLabel, hv, transcriptInclusion, restrict]

lemma restrictFullClass_boundary (S : M.Transcript) (i : Bit) :
    M.restrictFullClass S (M.comparisonGraph.boundaryClass M.pins (M.pinLabel i)) =
    (M.restrict S).comparisonGraph.boundaryClass (M.restrict S).pins ((M.restrict S).pinLabel i) := by
  classical
  apply Graph.Inclusion.restriction_boundaryClass
  intro v
  have hv : v.val = none ∨ v.val = some (M.restrict S).target := by simpa [pins] using v.property
  rcases hv with hv | hv <;> simp [pinLabel, hv, fullInclusion, restrict]

lemma restrictClass_lambda (S T : M.Transcript) (h : S.val ⊆ T.val) :
    M.restrictClass S T h (M.restrict T).lambda = (M.restrict S).lambda :=
  M.restrictClass_boundary S T h 1

lemma restrictFullClass_comp (S T : M.Transcript) (h : S.val ⊆ T.val) :
    M.restrictFullClass S = (M.restrictClass S T h).comp (M.restrictFullClass T) := by
  apply AddMonoidHom.ext
  intro q
  induction q using Quotient.inductionOn with
  | h c =>
      change (M.restrict S).comparisonGraph.classOf (M.restrict S).pins
          (c ∘ (M.fullInclusion S).edge) =
        (M.restrict S).comparisonGraph.classOf (M.restrict S).pins
          ((c ∘ (M.fullInclusion T).edge) ∘ (M.transcriptInclusion S T h).edge)
      congr 1
      funext e
      cases e <;> rfl

theorem restrictClass_refl (S : M.Transcript) :
    M.restrictClass S S (Finset.Subset.refl _) = AddMonoidHom.id _ := by
  ext c
  change (M.restrict S).comparisonGraph.classOf (M.restrict S).pins
    (c ∘ (M.transcriptInclusion S S (Finset.Subset.refl _)).edge) =
    (M.restrict S).comparisonGraph.classOf (M.restrict S).pins c
  congr 1
  funext e
  cases e <;> rfl

theorem restrictClass_comp (S T U : M.Transcript) (hST : S.val ⊆ T.val)
    (hTU : T.val ⊆ U.val) :
    M.restrictClass S U (hST.trans hTU) =
      (M.restrictClass S T hST).comp (M.restrictClass T U hTU) := by
  apply AddMonoidHom.ext
  intro q
  induction q using Quotient.inductionOn with
  | h c =>
      change (M.restrict S).comparisonGraph.classOf (M.restrict S).pins
        (c ∘ (M.transcriptInclusion S U (hST.trans hTU)).edge) =
        (M.restrict S).comparisonGraph.classOf (M.restrict S).pins
          ((c ∘ (M.transcriptInclusion T U hTU).edge) ∘
            (M.transcriptInclusion S T hST).edge)
      congr 1
      funext e
      cases e <;> rfl

open Classical in
theorem transcript_classProbability_pushforward (S T : M.Transcript) (h : S.val ⊆ T.val)
    (γ : (M.restrict S).comparisonGraph.H1 (A := Bit) (M.restrict S).pins) :
    (M.restrict T).comparisonGraph.classSum (M.restrict T).pins
      (fun ν => Graph.eventTerm (M.restrictClass S T h ν = γ)
        ((M.restrict T).comparisonGraph.classProbability
          (M.restrict T).comparisonWeight (M.restrict T).pins ν)) =
      (M.restrict S).comparisonGraph.classProbability (M.restrict S).comparisonWeight (M.restrict S).pins γ := by
  with_reducible exact (Graph.Inclusion.classProbability_pushforward
    (V := Option S.val) (E := ComparisonEdge S.val (M.VisibleEdge S))
    (W := Option T.val) (F := ComparisonEdge T.val (M.VisibleEdge T))
    (K := (M.restrict S).comparisonGraph) (L := (M.restrict T).comparisonGraph)
    (f := M.transcriptInclusion S T h) (hf := M.transcriptInclusion_injective S T h)
    (D := (M.restrict S).pins) (B := (M.restrict T).pins)
    (hD := M.transcriptInclusion_pins S T h)
    (z := (M.restrict S).comparisonWeight) (w := (M.restrict T).comparisonWeight)
    (hw := (M.restrict T).comparisonWeight_pos) (hz := M.transcriptInclusion_weight S T h) γ)

open Classical in
theorem full_classProbability_pushforward (S : M.Transcript)
    (γ : (M.restrict S).comparisonGraph.H1 (A := Bit) (M.restrict S).pins) :
    M.comparisonGraph.classSum M.pins
      (fun ν => Graph.eventTerm (M.restrictFullClass S ν = γ)
        (M.comparisonGraph.classProbability M.comparisonWeight M.pins ν)) =
      (M.restrict S).comparisonGraph.classProbability (M.restrict S).comparisonWeight (M.restrict S).pins γ := by
  with_reducible exact (Graph.Inclusion.classProbability_pushforward
    (V := Option S.val) (E := ComparisonEdge S.val (M.VisibleEdge S))
    (W := Option V) (F := ComparisonEdge V E)
    (K := (M.restrict S).comparisonGraph) (L := M.comparisonGraph)
    (f := M.fullInclusion S) (hf := M.comparisonEdgeInclusion_injective S)
    (D := (M.restrict S).pins) (B := M.pins) (hD := M.fullInclusion_pins S)
    (z := (M.restrict S).comparisonWeight) (w := M.comparisonWeight)
    (hw := M.comparisonWeight_pos) (hz := fun e => (M.comparisonEdgeInclusion_weight S e).symm) γ)

end FactorGraphDebate.FactorModel
