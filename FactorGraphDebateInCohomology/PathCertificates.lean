module

public import FactorGraphDebateInCohomology.EdgeWalkCuts
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Finite positive-part certificates for path signs -/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E : Type*} [Fintype V] [Fintype E] (K : Graph V E)

noncomputable def pathEdgeSets (g t : V) : Finset (Finset E) := by
  classical
  exact Finset.univ.filter (fun A => ∃ p : K.EdgeWalk g t, p.IsPath ∧ p.edges.toFinset = A)

noncomputable def pathSignCertificate (x : E → ℝ) (g t : V) (η : ℝ) : ℝ :=
  ∑ A ∈ K.pathEdgeSets g t, max (η * ∏ e ∈ A, x e) 0

theorem pathSignCertificate_nonneg (x : E → ℝ) (g t : V) (η : ℝ) :
    0 ≤ K.pathSignCertificate x g t η :=
  Finset.sum_nonneg fun A _ => le_max_right _ _

open Classical in
/-- Inactive comparisons contribute zero automatically. The certificate is
positive exactly when a simple edge-labelled path has the requested strict sign. -/
theorem pathSignCertificate_pos_iff (x : E → ℝ) (g t : V) (η : ℝ) :
    0 < K.pathSignCertificate x g t η ↔
      ∃ p : K.EdgeWalk g t, p.IsPath ∧ 0 < η * ∏ e ∈ p.edges.toFinset, x e := by
  classical
  rw [pathSignCertificate, Finset.sum_pos_iff_of_nonneg (fun A _ => le_max_right _ _)]
  constructor
  · rintro ⟨A, hA, hp⟩
    obtain ⟨p, hpath, he⟩ := (Finset.mem_filter.mp hA).2
    refine ⟨p, hpath, ?_⟩
    rw [he]
    simpa only [lt_max_iff, lt_self_iff_false, or_false] using hp
  · rintro ⟨p, hp, hs⟩
    exact ⟨p.edges.toFinset, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, hp, rfl⟩,
      lt_of_lt_of_le hs (le_max_left _ _)⟩

open Classical in
theorem pathSignCertificate_zero_iff (x : E → ℝ) (g t : V) (η : ℝ) :
    K.pathSignCertificate x g t η = 0 ↔
      ∀ p : K.EdgeWalk g t, p.IsPath → η * (∏ e ∈ p.edges.toFinset, x e) ≤ 0 := by
  have h := K.pathSignCertificate_pos_iff x g t η
  constructor
  · intro hz p hp
    by_contra! hs
    have hh := h.mpr ⟨p, hp, hs⟩
    linarith
  · intro hz
    apply le_antisymm _ (K.pathSignCertificate_nonneg x g t η)
    by_contra! hs
    obtain ⟨p, hp, hpos⟩ := h.mp hs
    exact not_lt_of_ge (hz p hp) hpos

open Classical in
theorem pathSignCertificate_active (x : E → ℝ) (g t : V) (η : ℝ)
    (h : 0 < K.pathSignCertificate x g t η) :
    ∃ p : K.EdgeWalk g t, p.IsPath ∧
      (∀ e ∈ p.edges, x e ≠ 0) ∧ 0 < η * ∏ e ∈ p.edges.toFinset, x e := by
  classical
  obtain ⟨p, hp, hs⟩ := (K.pathSignCertificate_pos_iff x g t η).mp h
  refine ⟨p, hp, ?_, hs⟩
  intro e he hzero
  have hprod : (∏ f ∈ p.edges.toFinset, x f) = 0 :=
    Finset.prod_eq_zero (List.mem_toFinset.mpr he) hzero
  rw [hprod, mul_zero] at hs
  exact lt_irrefl _ hs

end FactorGraphDebate.Graph
