module

public import FactorGraphDebateInCohomology.BoundaryOperator

/-! # Which edge characters descend to relative cohomology? -/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E : Type*} [Fintype V] [Fintype E] (K : Graph V E)

def edgePairing (_K : Graph V E) (c : E → Bit) : (E → Bit) →+ Bit where
  toFun ξ := ∑ e, c e * ξ e
  map_zero' := by simp
  map_add' ξ η := by simp [mul_add, Finset.sum_add_distrib]

theorem relative_annihilator_iff (D : Finset V) (c : E → Bit) :
    (∀ u : K.relativeCochains (A := Bit) D, K.edgePairing c (K.coboundary u.val) = 0) ↔
      ∀ v ∉ D, K.edgeBoundary c v = 0 := by
  classical
  constructor
  · intro h v hv
    let u : K.relativeCochains (A := Bit) D :=
      ⟨Pi.single v 1, fun w hw => by simp [Pi.single_apply, show v ≠ w from fun he => hv (he ▸ hw)]⟩
    have he := h u
    change (∑ e, c e * K.coboundary u.val e) = 0 at he
    rw [K.boundary_pairing] at he
    simpa [u, Pi.single_apply, mul_ite, Finset.sum_ite_eq'] using he
  · intro h u
    change (∑ e, c e * K.coboundary u.val e) = 0
    rw [K.boundary_pairing]
    apply Finset.sum_eq_zero
    intro v _
    by_cases hv : v ∈ D
    · rw [u.property v hv, mul_zero]
    · rw [h v hv, zero_mul]

/-- A character descends precisely when its odd boundary is contained in D. -/
def relativePairing (D : Finset V) (c : E → Bit)
    (h : ∀ v ∉ D, K.edgeBoundary c v = 0) : K.H1 (A := Bit) D →+ Bit :=
  QuotientAddGroup.lift (K.relativeCoboundary (A := Bit) D).range (K.edgePairing c) (by
    rintro ξ ⟨u, rfl⟩
    exact (K.relative_annihilator_iff D c).mpr h u)

@[simp] theorem relativePairing_classOf (D : Finset V) (c ξ : E → Bit)
    (h : ∀ v ∉ D, K.edgeBoundary c v = 0) :
    K.relativePairing D c h (K.classOf D ξ) = ∑ e, c e * ξ e := rfl

end FactorGraphDebate.Graph
