module

public import FactorGraphDebateInCohomology.ComparisonSums

/-!
# Boundary classes vanish when a component meets the boundary at most once
-/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E A : Type*} (K : Graph V E) [AddCommGroup A]

theorem boundaryClass_zero_of_injective (D : Finset V)
    (hD : Function.Injective (fun v : D => K.component v.val)) (b : D → A) :
    K.boundaryClass D b = 0 := by
  classical
  let f : K.Component → A := fun q =>
    if h : ∃ v : D, K.component v.val = q then b (Classical.choose h) else 0
  let s : V → A := fun v => f (K.component v)
  have hs (v : D) : s v.val = b v := by
    have hex : ∃ w : D, K.component w.val = K.component v.val := ⟨v, rfl⟩
    have hw : Classical.choose hex = v := hD (Classical.choose_spec hex)
    simp only [s, f, dite_eq_left hex, hw]
  have hd : K.coboundary s = 0 := by
    ext e
    simp only [coboundary_apply, s, K.component_src_eq_dst e, sub_self, Pi.zero_apply]
  rw [← K.class_coboundary_eq_boundaryClass D b s hs, hd, map_zero]

variable [Fintype V] [Fintype E]

theorem pinnedSum_eq_of_boundary_injective (D : Finset V)
    (hD : Function.Injective (fun v : D => K.component v.val)) (z : E → ℝ)
    (a b : D → Bit) : K.pinnedSum z D a = K.pinnedSum z D b := by
  rw [K.pinnedSum_eq_classMass, K.pinnedSum_eq_classMass,
    K.boundaryClass_zero_of_injective D hD a, K.boundaryClass_zero_of_injective D hD b]

end FactorGraphDebate.Graph
