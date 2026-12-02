module

public import FactorGraphDebateInCohomology.FourierExpansion

/-! # The odd-boundary subset form of the finite Fourier expansion -/

@[expose] public section

namespace FactorGraphDebate

open Path

noncomputable def bitSubsetEquiv (E : Type*) [Fintype E] : (E → Bit) ≃ Finset E := by
  classical
  exact
    { toFun := fun c => Finset.univ.filter (fun e => c e = 1)
      invFun := fun A e => if e ∈ A then 1 else 0
      left_inv := by
        intro c
        funext e
        rcases bit_eq_zero_or_one (c e) with h | h <;> simp [h]
      right_inv := by intro A; ext e; by_cases h : e ∈ A <;> simp [h] }

namespace Graph

variable {V E : Type*} [Fintype V] [Fintype E] (K : Graph V E)

/-- Odd degree modulo two, with parallel edges counted separately and loops twice. -/
noncomputable def subsetBoundary (A : Finset E) : V → Bit :=
  K.edgeBoundary ((bitSubsetEquiv E).symm A)

noncomputable def subsetCoefficient (x : E → ℝ) (a : V → Bit) : ℝ := by
  classical
  exact ∑ A : Finset E, if K.subsetBoundary A = a then ∏ e ∈ A, x e else 0

open Classical in
theorem edgeWeight_subset (x : E → ℝ) (A : Finset E) :
    K.edgeWeight x ((bitSubsetEquiv E).symm A) = ∏ e ∈ A, x e := by
  classical
  unfold edgeWeight
  rw [← Fintype.prod_ite_mem A]
  apply Finset.prod_congr rfl
  intro e _
  change bitWeight (x e) (if e ∈ A then 1 else 0) = _
  by_cases h : e ∈ A <;> simp [h]

theorem boundaryCoefficient_eq_subsets (x : E → ℝ) (a : V → Bit) :
    K.boundaryCoefficient x a = K.subsetCoefficient x a := by
  classical
  let : DecidableEq E := Classical.decEq _
  unfold boundaryCoefficient subsetCoefficient
  rw [← Equiv.sum_comp (bitSubsetEquiv E).symm]
  simp only [subsetBoundary, K.edgeWeight_subset]
  congr 1

theorem subset_fourier_denominator_pos (z : E → ℝ) (hz : ∀ e, 0 < z e) :
    0 < K.subsetCoefficient (fun e => edgeBias (z e)) 0 := by
  rw [← K.boundaryCoefficient_eq_subsets]
  exact K.fourier_denominator_pos z hz

/-- High-temperature expansion in finite subsets, rather than binary selectors. -/
theorem pinBias_fourier_subsets (z : E → ℝ) (hz : ∀ e, 0 < z e) (g t : V) :
    K.pinBias z g t =
      K.subsetCoefficient (fun e => edgeBias (z e)) (K.pinCharacter g t) /
        K.subsetCoefficient (fun e => edgeBias (z e)) 0 := by
  rw [K.pinBias_fourier z hz, K.boundaryCoefficient_eq_subsets,
    K.boundaryCoefficient_eq_subsets]

end Graph
end FactorGraphDebate
