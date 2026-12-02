module

public import FactorGraphDebateInCohomology.Judge
public import Mathlib.Algebra.MonoidAlgebra.MapDomain

/-!
# Restriction of relative classes

Endpoint-preserving maps give contravariant maps on relative cohomology when
they carry the smaller boundary into the larger boundary.
-/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E W F X Y A : Type*}

structure Inclusion (K : Graph V E) (L : Graph W F) where
  vertex : V → W
  edge : E → F
  src : ∀ e, L.src (edge e) = vertex (K.src e)
  dst : ∀ e, L.dst (edge e) = vertex (K.dst e)

namespace Inclusion

variable {K : Graph V E} {L : Graph W F} {N : Graph X Y}

def refl (K : Graph V E) : Inclusion K K where
  vertex := id
  edge := id
  src _ := rfl
  dst _ := rfl

def comp (g : Inclusion L N) (f : Inclusion K L) : Inclusion K N where
  vertex := g.vertex ∘ f.vertex
  edge := g.edge ∘ f.edge
  src e := by simp only [Function.comp_apply, g.src, f.src]
  dst e := by simp only [Function.comp_apply, g.dst, f.dst]

variable (f : Inclusion K L) [AddCommGroup A]

def restrictCochain : (F → A) →+ (E → A) where
  toFun c := c ∘ f.edge
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma restrictCochain_apply (c : F → A) (e : E) :
    f.restrictCochain c e = c (f.edge e) := rfl

lemma restrict_coboundary (s : W → A) :
    f.restrictCochain (L.coboundary s) = K.coboundary (s ∘ f.vertex) := by
  ext e
  simp only [restrictCochain_apply, coboundary_apply, f.src, f.dst, Function.comp_apply]

def restriction (D : Finset V) (B : Finset W)
    (hD : ∀ v ∈ D, f.vertex v ∈ B) : L.H1 (A := A) B →+ K.H1 (A := A) D :=
  QuotientAddGroup.lift (L.relativeCoboundary (A := A) B).range
    ((K.classOf D).comp f.restrictCochain) (by
      rintro c ⟨u, rfl⟩
      change K.classOf D (f.restrictCochain (L.coboundary u.val)) = 0
      rw [f.restrict_coboundary]
      apply (QuotientAddGroup.eq_zero_iff _).2
      exact ⟨⟨u.val ∘ f.vertex, fun v hv => u.property _ (hD v hv)⟩, rfl⟩)

@[simp] lemma restriction_classOf (D : Finset V) (B : Finset W)
    (hD : ∀ v ∈ D, f.vertex v ∈ B) (c : F → A) :
    f.restriction D B hD (L.classOf B c) = K.classOf D (c ∘ f.edge) := rfl

/-- The connecting class is natural under restriction. -/
theorem restriction_boundaryClass (D : Finset V) (B : Finset W)
    (hD : ∀ v ∈ D, f.vertex v ∈ B) (b : D → A) (a : B → A)
    (hab : ∀ v : D, a ⟨f.vertex v, hD v v.property⟩ = b v) :
    f.restriction D B hD (L.boundaryClass B a) = K.boundaryClass D b := by
  unfold boundaryClass
  rw [f.restriction_classOf]
  change K.classOf D (f.restrictCochain (L.coboundary (L.boundaryExtension B a))) = _
  rw [f.restrict_coboundary]
  apply K.class_coboundary_eq_boundaryClass
  intro v
  exact (L.boundaryExtension_apply B a ⟨f.vertex v, hD v v.property⟩).trans (hab v)

theorem restriction_refl (D : Finset V) :
    (refl K).restriction (A := A) D D (fun _ h => h) = AddMonoidHom.id _ := by
  ext q
  rfl

theorem restriction_comp (g : Inclusion L N) (D : Finset V) (B : Finset W) (C : Finset X)
    (hD : ∀ v ∈ D, f.vertex v ∈ B) (hB : ∀ w ∈ B, g.vertex w ∈ C) :
    (g.comp f).restriction (A := A) D C (fun v hv => hB _ (hD v hv)) =
      (f.restriction D B hD).comp (g.restriction B C hB) := by
  ext q
  rfl

end Inclusion
end FactorGraphDebate.Graph
