module

public import FactorGraphDebateInCohomology.StarTieModel
public import FactorGraphDebateInCohomology.BinarySeriesPrograms

/-! # The lower-bound bits are exactly the optimal original-table moves -/

@[expose] public section

namespace FactorGraphDebate.Effective

open RevelationGame

theorem tieStar_unused (k : ℕ) (r : Fin k → ℝ) (hr : ∀ j, 0 < r j)
    (v : Fin (k + 3)) :
    v ∈ unused (tieStar k r hr).target (tieHistory k r hr) ↔ 2 ≤ v.val := by
  simp only [unused, Finset.mem_sdiff, Finset.mem_univ, true_and, tieHistory,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    have h0 : v.val ≠ 0 := fun he => h (Or.inl (Fin.ext he))
    have h1 : v.val ≠ 1 := fun he => h (Or.inr (Fin.ext he))
    omega
  · intro h hv
    rcases hv with hv | hv <;> have hh := congrArg Fin.val hv <;>
      simp only [Fin.val_zero, Fin.val_one] at hh <;> omega

theorem tieStar_child_ge_one (k : ℕ) (r : Fin k → ℝ) (hr : ∀ j, 0 < r j)
    (hmin : ∀ j, 1 ≤ r j) (v : Fin (k + 3))
    (hv : v ∈ unused (tieStar k r hr).target (tieHistory k r hr)) :
    1 ≤ (tieStar k r hr).transcriptOdds
      (reveal (tieStar k r hr).target (tieHistory k r hr) v) := by
  have hv' := (tieStar_unused k r hr v).mp hv
  by_cases he : v.val = 2
  · have he' : v = 2 := Fin.ext he
    rw [he', tieStar_dummy_odds]
  · let j : Fin k := ⟨v.val - 3, by omega⟩
    have hj : v = starVariable j := by apply Fin.ext; dsimp [starVariable, j]; omega
    rw [hj, tieStar_parameter_odds]
    exact hmin j

theorem tieStar_min_value (k : ℕ) (r : Fin k → ℝ) (hr : ∀ j, 0 < r j)
    (hmin : ∀ j, 1 ≤ r j) :
    value (tieStar k r hr).target (tieStar k r hr).transcriptOdds 1 false
      (tieHistory k r hr) = 1 := by
  classical
  have hd : (2 : Fin (k + 3)) ∈ unused (tieStar k r hr).target (tieHistory k r hr) :=
    (tieStar_unused k r hr 2).mpr (by simp only [Fin.val_two]; exact le_rfl)
  have hn : (unused (tieStar k r hr).target (tieHistory k r hr)).Nonempty := ⟨2, hd⟩
  rw [value_succ, dif_pos hn]
  simp only [Bool.false_eq_true, ite_false, value_zero]
  apply le_antisymm
  · exact (Finset.inf'_le _ hd).trans_eq (tieStar_dummy_odds k r hr)
  · exact Finset.le_inf' _ _ (fun v hv => tieStar_child_ge_one k r hr hmin v hv)

theorem tieStar_parameter_optimal (k : ℕ) (r : Fin k → ℝ) (hr : ∀ j, 0 < r j)
    (hmin : ∀ j, 1 ≤ r j) (j : Fin k) :
    starVariable j ∈ optimalMoves (tieStar k r hr).target
      (tieStar k r hr).transcriptOdds 0 false (tieHistory k r hr) ↔ r j = 1 := by
  classical
  simp only [optimalMoves, Finset.mem_filter, value_zero, tieStar_parameter_odds,
    tieStar_min_value k r hr hmin]
  have hj : starVariable j ∈ unused (tieStar k r hr).target (tieHistory k r hr) :=
    (tieStar_unused k r hr _).mpr (by dsimp [starVariable]; omega)
  exact and_iff_right hj

theorem encodedStar_parameter_optimal (p : Baire) (j : Fin (p 0)) :
    starVariable j ∈ optimalMoves
      (tieStar (p 0) (fun j => encodedParameter p j.val)
        (fun j => encodedParameter_pos p j.val)).target
      (tieStar (p 0) (fun j => encodedParameter p j.val)
        (fun j => encodedParameter_pos p j.val)).transcriptOdds 0 false
      (tieHistory (p 0) (fun j => encodedParameter p j.val)
        (fun j => encodedParameter_pos p j.val)) ↔
      ∀ n, p (Nat.pair j.val n + 1) = 0 := by
  rw [tieStar_parameter_optimal _ _ _ (fun j => encodedParameter_ge_one p j.val)]
  exact encodedParameter_eq_one_iff p j.val

end FactorGraphDebate.Effective
