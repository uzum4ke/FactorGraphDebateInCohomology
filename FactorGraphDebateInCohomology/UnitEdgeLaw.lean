module

public import FactorGraphDebateInCohomology.EdgeDeletion

/-! # Unit-edge translations leave the class law uniform on deletion fibres -/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E : Type*} [Fintype V] [Fintype E] (K : Graph V E)

theorem edgeWeight_add_unit (z : E → ℝ) (p : E → Prop)
    (hz : ∀ e, ¬p e → z e = 1) (c : E → Bit) (hc : ∀ e, p e → c e = 0) (ξ : E → Bit) :
    K.edgeWeight z (ξ + c) = K.edgeWeight z ξ := by
  classical
  apply Finset.prod_congr rfl
  intro e _
  by_cases he : p e
  · simp only [Pi.add_apply, hc e he, add_zero]
  · rw [hz e he]
    rcases bit_eq_zero_or_one ((ξ + c) e) with h | h <;>
      rcases bit_eq_zero_or_one (ξ e) with h' | h' <;> simp [h, h']

theorem classMass_add_unit (z : E → ℝ) (p : E → Prop)
    (hz : ∀ e, ¬p e → z e = 1) (D : Finset V) (γ : K.H1 (A := Bit) D)
    (c : E → Bit) (hc : ∀ e, p e → c e = 0) :
    K.classMass z D (γ + K.classOf D c) = K.classMass z D γ := by
  classical
  let : DecidableEq E := Classical.decEq _
  unfold classMass
  rw [← Equiv.sum_comp (Equiv.addRight c)
    (fun ξ => if K.classOf D ξ = γ + K.classOf D c then K.edgeWeight z ξ else 0)]
  apply Finset.sum_congr rfl
  intro ξ _
  change (if K.classOf D (ξ + c) = γ + K.classOf D c then K.edgeWeight z (ξ + c) else 0) = _
  rw [map_add, K.edgeWeight_add_unit z p hz c hc ξ]
  simp only [add_left_inj]

/-- Any two classes with the same reduced class have identical probability. -/
theorem classProbability_eq_of_deletion_eq (z : E → ℝ) (p : E → Prop)
    (hz : ∀ e, ¬p e → z e = 1) (D : Finset V) (γ ν : K.H1 (A := Bit) D)
    (h : K.deletionMap p D γ = K.deletionMap p D ν) :
    K.classProbability z D γ = K.classProbability z D ν := by
  have hzero : K.deletionMap p D (ν - γ) = 0 := by rw [map_sub, h, sub_self]
  obtain ⟨c, hc, he⟩ := (K.deletionMap_kernel_iff p D (ν - γ)).mp hzero
  have hν : ν = γ + K.classOf D c := by rw [he]; abel
  rw [hν, classProbability, classProbability, K.classMass_add_unit z p hz D γ c hc]

end FactorGraphDebate.Graph

namespace FactorGraphDebate

def addHomFiberEquivKer {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) (γ : G) : f.ker ≃ {ν : G // f ν = f γ} where
  toFun k := ⟨k.val + γ, by rw [map_add, k.property, zero_add]⟩
  invFun ν := ⟨ν.val - γ, by change f (ν.val - γ) = 0; rw [map_sub, ν.property, sub_self]⟩
  left_inv k := by apply Subtype.ext; simp
  right_inv ν := by apply Subtype.ext; simp

end FactorGraphDebate
