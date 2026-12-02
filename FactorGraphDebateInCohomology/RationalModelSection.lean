module

public import FactorGraphDebateInCohomology.RationalWeightSection
public import FactorGraphDebateInCohomology.UnitWeightExtension
public import FactorGraphDebateInCohomology.NormalizedTables
public import FactorGraphDebateInCohomology.ModelBalance

/-! # Rational odds sections and rational normalized tables in the original stratum -/

@[expose] public section

namespace FactorGraphDebate

theorem bitWeight_rational {f : ℝ → ℝ} (hf : IsRationalOnPositive f) (i : Bit) :
    IsRationalOnPositive (fun R => bitWeight (f R) i) := by
  rcases bit_eq_zero_or_one i with rfl | rfl
  · simpa only [bitWeight_zero, Rat.cast_one] using IsRationalOnPositive.const 1
  · simpa only [bitWeight_one] using hf

namespace FactorModel

variable {V E : Type*} [Fintype V] [Fintype E] (M : FactorModel V E)

structure RationalModelSection where
  coordinate : ℝ → ComparisonEdge V E → ℝ
  positive : ∀ R, 0 < R → ∀ e, 0 < coordinate R e
  active_iff : ∀ R, 0 < R → ∀ e, coordinate R e ≠ 1 ↔ M.comparisonWeight e ≠ 1
  preferred : ∀ R, 0 < R → ∀ e, preferredBit (coordinate R e) = preferredBit (M.comparisonWeight e)
  right_inverse : ∀ R, 0 < R → M.comparisonGraph.pinOdds (coordinate R) none (some M.target) = R
  rational : ∀ e, IsRationalOnPositive (fun R => coordinate R e)

theorem exists_rationalModelSection
    (hunbal : M.preferenceGraph.classOf ∅
      (fun e => preferredBit (M.comparisonWeight e.val.val)) ≠ 0) :
    Nonempty M.RationalModelSection := by
  classical
  let p : ComparisonEdge V E → Prop := fun e => M.comparisonWeight e ≠ 1
  let α : {e // p e} → Bit := fun e => preferredBit (M.comparisonWeight e.val)
  obtain ⟨S⟩ := M.activeComparisonGraph.exists_rationalWeightSection_of_path_unbalanced
    α none (some M.target) (by simp) hunbal
  let w (R : ℝ) := extendByOne p (S.weight R)
  refine ⟨{
    coordinate := w
    positive := fun R hR e => extendByOne_pos p _ (S.positive R hR) e
    active_iff := ?_
    preferred := ?_
    right_inverse := ?_
    rational := extendByOne_rational p S.weight S.rational }⟩
  · intro R hR e
    by_cases he : p e
    · rw [show w R e = S.weight R ⟨e, he⟩ from extendByOne_active p _ e he]
      exact iff_of_true (S.active R hR _) he
    · rw [show w R e = 1 from extendByOne_inactive p _ e he]
      exact iff_of_false (fun h => h rfl) he
  · intro R hR e
    by_cases he : p e
    · rw [show w R e = S.weight R ⟨e, he⟩ from extendByOne_active p _ e he]
      exact S.preferred R hR _
    · rw [show w R e = 1 from extendByOne_inactive p _ e he,
        show M.comparisonWeight e = 1 from not_not.mp he]
  · intro R hR
    exact (M.comparisonGraph.pinOdds_extendByOne p (S.weight R) none (some M.target)).trans
      ((Graph.pinOdds_congr_fintype (M.comparisonGraph.restrictEdges p) _ _
        (S.weight R) (S.weight R) rfl none (some M.target)).trans (S.right_inverse R hR))

namespace RationalModelSection

variable {M} (S : M.RationalModelSection)

noncomputable def model (R : ℝ) (hR : 0 < R) : FactorModel V E :=
  M.fromComparisonWeights (S.coordinate R) (S.positive R hR)

theorem model_odds (R : ℝ) (hR : 0 < R) : (S.model R hR).odds = R := by
  rw [model, M.fromComparisonWeights_odds]
  exact S.right_inverse R hR

theorem model_normalized (R : ℝ) (hR : 0 < R) :
    (∀ v, (S.model R hR).unary v 0 = 1) ∧
      (∀ e, (S.model R hR).pair e 0 0 = 1) :=
  M.fromComparisonWeights_normalized _ _

theorem unary_rational (v : V) (i : Bit) :
    IsRationalOnPositive (fun R => bitWeight (S.coordinate R (.unary v)) i) :=
  bitWeight_rational (S.rational _) i

theorem pair_rational (e : E) (i j : Bit) :
    IsRationalOnPositive (fun R => bitWeight (S.coordinate R (.leftField e)) i *
      bitWeight (S.coordinate R (.rightField e)) j *
      bitWeight (S.coordinate R (.interaction e)) (j - i)) :=
  ((bitWeight_rational (S.rational _) i).mul (bitWeight_rational (S.rational _) j)).mul
    (bitWeight_rational (S.rational _) (j - i))

theorem rational_target (R : ℚ) (hR : 0 < R) :
    let N := S.model R (by exact_mod_cast hR)
    N.odds = R ∧ (∀ v i, ∃ q : ℚ, N.unary v i = q) ∧
      (∀ e i j, ∃ q : ℚ, N.pair e i j = q) ∧
      (∀ v, N.unary v 0 = 1) ∧ (∀ e, N.pair e 0 0 = 1) ∧
      (∀ e, N.comparisonWeight e ≠ 1 ↔ M.comparisonWeight e ≠ 1) ∧
      (∀ e, preferredBit (N.comparisonWeight e) = preferredBit (M.comparisonWeight e)) := by
  refine ⟨S.model_odds R (by exact_mod_cast hR), ?_, ?_,
    (S.model_normalized R (by exact_mod_cast hR)).1,
    (S.model_normalized R (by exact_mod_cast hR)).2, ?_, ?_⟩
  · intro v i
    exact (S.unary_rational v i).exists_rat_value R hR
  · intro e i j
    exact (S.pair_rational e i j).exists_rat_value R hR
  · intro e
    rw [model, M.fromComparisonWeights_coordinates]
    exact S.active_iff R (by exact_mod_cast hR) e
  · intro e
    rw [model, M.fromComparisonWeights_coordinates]
    exact S.preferred R (by exact_mod_cast hR) e

end RationalModelSection
end FactorModel
end FactorGraphDebate
