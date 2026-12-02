module

public import FactorGraphDebateInCohomology.Comparison
public import FactorGraphDebateInCohomology.AbsoluteBalance
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Even triangle parity and descent from comparison coordinates -/

@[expose] public section

namespace FactorGraphDebate

theorem even_triangle_monomials (a b c : ℝ) (i j k : Bit) (h : i + j + k = 0) :
    bitWeight a i * bitWeight b j * bitWeight c k = 1 ∨
      bitWeight a i * bitWeight b j * bitWeight c k = b * c ∨
      bitWeight a i * bitWeight b j * bitWeight c k = a * c ∨
      bitWeight a i * bitWeight b j * bitWeight c k = a * b := by
  rcases bit_eq_zero_or_one i with rfl | rfl <;>
    rcases bit_eq_zero_or_one j with rfl | rfl <;>
      rcases bit_eq_zero_or_one k with rfl | rfl <;> simp_all

theorem torus_exponent_determinant :
    Matrix.det (!![0, 1, 1; 1, 0, 1; 1, 1, 0] : Matrix (Fin 3) (Fin 3) ℤ) = 2 := by
  norm_num [Matrix.det_fin_three]

theorem torus_kernel (a b c : ℝ) :
    (b * c = 1 ∧ a * c = 1 ∧ a * b = 1) ↔
      (a = b ∧ b = c ∧ a ^ 2 = 1) := by
  constructor
  · rintro ⟨hbc, hac, hab⟩
    have hc : c ≠ 0 := by intro h; simp [h] at hac
    have ha : a ≠ 0 := by intro h; simp [h] at hac
    have hab' : a = b := mul_right_cancel₀ hc (hac.trans hbc.symm)
    have hbc' : b = c := mul_left_cancel₀ ha (hab.trans hac.symm)
    exact ⟨hab', hbc', by simpa only [pow_two, ← hab'] using hab⟩
  · rintro ⟨rfl, rfl, ha⟩
    simpa only [pow_two] using And.intro ha (And.intro ha ha)

namespace FactorModel

variable {V E : Type*} [Fintype V] [Fintype E] (M : FactorModel V E)

theorem comparison_triangle_parity (s : Option V → Bit) (e : E) :
    M.comparisonGraph.coboundary s (.leftField e) +
      M.comparisonGraph.coboundary s (.rightField e) +
      M.comparisonGraph.coboundary s (.interaction e) = 0 := by
  simp only [Graph.coboundary_apply, comparisonGraph]
  rcases bit_eq_zero_or_one (s none) with h | h <;>
    rcases bit_eq_zero_or_one (s (some (M.graph.src e))) with h' | h' <;>
      rcases bit_eq_zero_or_one (s (some (M.graph.dst e))) with h'' | h'' <;>
        norm_num [h, h', h'']

/-- Every cochain that contributes to either pinned boundary coefficient
has even sum on every original factor triangle. -/
theorem contributing_triangle_parity (D : Finset (Option V)) (b : D → Bit)
    (c : ComparisonEdge V E → Bit)
    (hc : M.comparisonGraph.classOf D c = M.comparisonGraph.boundaryClass D b) (e : E) :
    c (.leftField e) + c (.rightField e) + c (.interaction e) = 0 := by
  obtain ⟨s, _, hs⟩ := M.comparisonGraph.nonempty_primitive_iff D b c |>.mpr hc
  rw [← hs]
  exact M.comparison_triangle_parity s e

end FactorModel
end FactorGraphDebate
