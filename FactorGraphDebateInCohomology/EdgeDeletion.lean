module

public import FactorGraphDebateInCohomology.ClassLaw

/-! # The cohomology map induced by deleting edges and retaining vertices -/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E : Type*} (K : Graph V E) (p : E → Prop)

def deletionInclusion : Inclusion (K.restrictEdges p) K where
  vertex := id
  edge := Subtype.val
  src _ := rfl
  dst _ := rfl

def deletionMap (D : Finset V) : K.H1 (A := Bit) D →+ (K.restrictEdges p).H1 (A := Bit) D :=
  (K.deletionInclusion p).restriction D D (fun _ h => h)

@[simp] theorem deletionMap_classOf (D : Finset V) (c : E → Bit) :
    K.deletionMap p D (K.classOf D c) = (K.restrictEdges p).classOf D (fun e => c e.val) := rfl

theorem deletionMap_surjective (D : Finset V) : Function.Surjective (K.deletionMap p D) := by
  classical
  intro γ
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective
    ((K.restrictEdges p).relativeCoboundary (A := Bit) D).range γ
  let c' : E → Bit := fun e => if h : p e then c ⟨e, h⟩ else 0
  refine ⟨K.classOf D c', ?_⟩
  rw [K.deletionMap_classOf]
  congr 1
  funext e
  exact dif_pos e.property

/-- A kernel class has a representative supported entirely on deleted edges. -/
theorem deletionMap_kernel_iff (D : Finset V) (γ : K.H1 (A := Bit) D) :
    K.deletionMap p D γ = 0 ↔
      ∃ c : E → Bit, (∀ e, p e → c e = 0) ∧ K.classOf D c = γ := by
  constructor
  · intro h
    obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective (K.relativeCoboundary (A := Bit) D).range γ
    change K.deletionMap p D (K.classOf D c) = 0 at h
    rw [K.deletionMap_classOf] at h
    obtain ⟨u, hu⟩ := (QuotientAddGroup.eq_zero_iff _).mp h
    let c' := c - K.coboundary u.val
    refine ⟨c', ?_, ?_⟩
    · intro e he
      have hh := congrFun hu (⟨e, he⟩ : {e // p e})
      change u.val (K.dst e) - u.val (K.src e) = c e at hh
      exact sub_eq_zero.mpr hh.symm
    · have hz : K.classOf D (K.coboundary u.val) = 0 :=
        (QuotientAddGroup.eq_zero_iff _).mpr ⟨u, rfl⟩
      simp only [c', map_sub, hz, sub_zero]
      rfl
  · rintro ⟨c, hc, rfl⟩
    rw [K.deletionMap_classOf]
    have he : (fun e : {e // p e} => c e.val) = 0 := funext fun e => hc e.val e.property
    rw [he, map_zero]

end FactorGraphDebate.Graph
