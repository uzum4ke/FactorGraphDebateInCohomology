module

public import FactorGraphDebateInCohomology.Graph
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Tactic.Abel

/-!
# Relative cohomology of an edge-indexed graph

This is the explicit quotient in the manuscript's relative-cohomology construction. The
prescribed-boundary lemma is proved for every abelian coefficient group.
-/

@[expose] public section

namespace FactorGraphDebate
namespace Graph

variable {V E A : Type*} (K : Graph V E) [AddCommGroup A]

/-- The oriented vertex-to-edge coboundary. -/
def coboundary : (V → A) →+ (E → A) where
  toFun s e := s (K.dst e) - s (K.src e)
  map_zero' := by ext; simp
  map_add' s u := by ext; simp; abel

@[simp] lemma coboundary_apply (s : V → A) (e : E) :
    K.coboundary s e = s (K.dst e) - s (K.src e) := rfl

/-- Vertex cochains that vanish at every boundary vertex. -/
def relativeCochains (_K : Graph V E) (D : Finset V) : AddSubgroup (V → A) where
  carrier := {u | ∀ v ∈ D, u v = 0}
  zero_mem' := by simp
  add_mem' := by intro u w hu hw v hv; simp [hu v hv, hw v hv]
  neg_mem' := by intro u hu v hv; simp [hu v hv]

@[simp] lemma mem_relativeCochains (D : Finset V) (u : V → A) :
    u ∈ K.relativeCochains D ↔ ∀ v ∈ D, u v = 0 := Iff.rfl

def relativeCoboundary (D : Finset V) : K.relativeCochains (A := A) D →+ (E → A) :=
  K.coboundary.comp (K.relativeCochains (A := A) D).subtype

abbrev H0 (D : Finset V) := (K.relativeCoboundary (A := A) D).ker

/-- Relative first cohomology: edge cochains modulo relative coboundaries. -/
abbrev H1 (D : Finset V) := (E → A) ⧸ (K.relativeCoboundary (A := A) D).range

def classOf (D : Finset V) : (E → A) →+ K.H1 (A := A) D :=
  QuotientAddGroup.mk' _

noncomputable def boundaryExtension (_K : Graph V E) (D : Finset V) (b : D → A) (v : V) : A := by
  classical
  exact if h : v ∈ D then b ⟨v, h⟩ else 0

@[simp] lemma boundaryExtension_apply (D : Finset V) (b : D → A) (v : D) :
    K.boundaryExtension D b v = b v := by
  classical
  simp [boundaryExtension]

/-- The relative class selected by a boundary labeling. -/
noncomputable def boundaryClass (D : Finset V) (b : D → A) : K.H1 (A := A) D :=
  K.classOf D (K.coboundary (K.boundaryExtension D b))

/-- A pinned primitive of a given edge cochain. -/
abbrev Primitive (D : Finset V) (b : D → A) (c : E → A) :=
  {s : V → A // (∀ v : D, s v = b v) ∧ K.coboundary s = c}

/-- A prescribed boundary is tested by its relative class (`lem:pinned`). -/
theorem nonempty_primitive_iff (D : Finset V) (b : D → A) (c : E → A) :
    Nonempty (K.Primitive D b c) ↔ K.classOf D c = K.boundaryClass D b := by
  classical
  constructor
  · rintro ⟨⟨s, hs, hc⟩⟩
    let u : K.relativeCochains (A := A) D :=
      ⟨s - K.boundaryExtension D b, by
        intro v hv
        simp only [Pi.sub_apply]
        rw [hs ⟨v, hv⟩, K.boundaryExtension_apply D b ⟨v, hv⟩, sub_self]⟩
    have hd : K.relativeCoboundary D u = c - K.coboundary (K.boundaryExtension D b) := by
      change K.coboundary (s - K.boundaryExtension D b) = _
      rw [map_sub, hc]
    change K.classOf D c = K.classOf D (K.coboundary (K.boundaryExtension D b))
    apply Eq.symm
    apply (QuotientAddGroup.mk'_eq_mk' _).2
    refine ⟨K.relativeCoboundary D u, ⟨u, rfl⟩, ?_⟩
    rw [hd]
    abel
  · intro h
    have h' : K.classOf D (K.coboundary (K.boundaryExtension D b)) = K.classOf D c := h.symm
    obtain ⟨z, ⟨u, rfl⟩, hu⟩ := (QuotientAddGroup.mk'_eq_mk' _).1 h'
    refine ⟨⟨K.boundaryExtension D b + u, ?_, ?_⟩⟩
    · intro v
      simp only [Pi.add_apply, K.boundaryExtension_apply D b v, u.property v v.property,
        add_zero]
    · rw [map_add]
      change K.coboundary (K.boundaryExtension D b) + K.coboundary u.val = c at hu
      exact hu

/-- Any extension of the boundary defines the same connecting class. -/
theorem class_coboundary_eq_boundaryClass (D : Finset V) (b : D → A)
    (s : V → A) (hs : ∀ v : D, s v = b v) :
    K.classOf D (K.coboundary s) = K.boundaryClass D b :=
  (K.nonempty_primitive_iff D b (K.coboundary s)).1 ⟨⟨s, hs, rfl⟩⟩

/-- Translation by one pinned primitive identifies its entire fibre with H⁰. -/
def primitiveEquivH0 (D : Finset V) (b : D → A) (c : E → A)
    (s₀ : K.Primitive D b c) : K.Primitive D b c ≃ K.H0 (A := A) D where
  toFun s :=
    ⟨⟨s.val - s₀.val, by
      intro v hv
      simp only [Pi.sub_apply, s.property.1 ⟨v, hv⟩, s₀.property.1 ⟨v, hv⟩, sub_self]⟩,
      by
        change K.coboundary (s.val - s₀.val) = 0
        rw [map_sub, s.property.2, s₀.property.2, sub_self]⟩
  invFun u :=
    ⟨s₀.val + u.val.val, by
      constructor
      · intro v
        simp only [Pi.add_apply, s₀.property.1 v, u.val.property v v.property, add_zero]
      · rw [map_add, s₀.property.2]
        have hu : K.coboundary u.val.val = 0 := u.property
        rw [hu, add_zero]⟩
  left_inv s := by apply Subtype.ext; ext v; dsimp; abel
  right_inv u := by apply Subtype.ext; apply Subtype.ext; ext v; dsimp; abel

lemma h0_endpoint_eq (D : Finset V) (u : K.H0 (A := A) D) (e : E) :
    u.val.val (K.src e) = u.val.val (K.dst e) := by
  have hz : K.coboundary u.val.val = 0 := u.property
  exact (sub_eq_zero.mp (congrFun hz e)).symm

/-- The componentwise constant represented by a relative zero-cocycle. -/
def h0Value (D : Finset V) (u : K.H0 (A := A) D) : K.Component → A :=
  Quotient.lift u.val.val (fun _ _ h =>
    K.eq_of_component_eq u.val.val (K.h0_endpoint_eq D u) (Quotient.sound h))

@[simp] lemma h0Value_component (D : Finset V) (u : K.H0 (A := A) D) (v : V) :
    K.h0Value D u (K.component v) = u.val.val v := rfl

variable [Fintype V]

noncomputable def extendComponentValues (D : Finset V) (f : K.FreeComponent D → A)
    (q : K.Component) : A := by
  classical
  exact if h : ∀ v ∈ D, K.component v ≠ q then f ⟨q, h⟩ else 0

noncomputable def h0OfValues (D : Finset V) (f : K.FreeComponent D → A) : K.H0 (A := A) D := by
  classical
  refine ⟨⟨fun v => K.extendComponentValues D f (K.component v), ?_⟩, ?_⟩
  · intro v hv
    have h : ¬ (∀ w ∈ D, K.component w ≠ K.component v) := fun h => h v hv rfl
    simp [extendComponentValues, h]
  · change K.coboundary (fun v => K.extendComponentValues D f (K.component v)) = 0
    ext e
    simp only [coboundary_apply, K.component_src_eq_dst e, sub_self, Pi.zero_apply]

lemma h0Value_h0OfValues (D : Finset V) (f : K.FreeComponent D → A) (q : K.Component) :
    K.h0Value D (K.h0OfValues D f) q = K.extendComponentValues D f q := by
  induction q using Quotient.inductionOn
  rfl

/-- H⁰ has one freely chosen value on each component disjoint from the boundary. -/
noncomputable def h0EquivComponentValues (D : Finset V) :
    K.H0 (A := A) D ≃ (K.FreeComponent D → A) where
  toFun u q := K.h0Value D u q.val
  invFun := K.h0OfValues D
  left_inv u := by
    classical
    apply Subtype.ext
    apply Subtype.ext
    funext v
    change K.extendComponentValues D (fun q => K.h0Value D u q.val) (K.component v) = u.val.val v
    unfold extendComponentValues
    split_ifs with h
    · rfl
    · have hz : u.val.val v = 0 := by
        by_contra hn
        apply h
        intro w hw heq
        have he := K.eq_of_component_eq u.val.val (K.h0_endpoint_eq D u) heq
        exact hn (he.symm.trans (u.val.property w hw))
      exact hz.symm
  right_inv f := by
    classical
    funext q
    change K.h0Value D (K.h0OfValues D f) q.val = f q
    rw [K.h0Value_h0OfValues]
    simp only [extendComponentValues, dite_eq_left q.property]

variable [Fintype A]

noncomputable instance (D : Finset V) : Fintype (K.H0 (A := A) D) := Fintype.ofFinite _

noncomputable instance (D : Finset V) (b : D → A) (c : E → A) :
    Fintype (K.Primitive D b c) := Fintype.ofFinite _

theorem card_h0 (D : Finset V) :
    Fintype.card (K.H0 (A := A) D) =
      Fintype.card A ^ Fintype.card (K.FreeComponent D) := by
  classical
  rw [Fintype.card_congr (K.h0EquivComponentValues (A := A) D), Fintype.card_fun]

theorem card_primitive (D : Finset V) (b : D → A) (c : E → A)
    (s₀ : K.Primitive D b c) :
    Fintype.card (K.Primitive D b c) =
      Fintype.card A ^ Fintype.card (K.FreeComponent D) := by
  rw [Fintype.card_congr (K.primitiveEquivH0 D b c s₀), K.card_h0]

variable [Fintype E]

noncomputable instance (D : Finset V) : Fintype (K.H1 (A := A) D) := Fintype.ofFinite _

end Graph
end FactorGraphDebate
