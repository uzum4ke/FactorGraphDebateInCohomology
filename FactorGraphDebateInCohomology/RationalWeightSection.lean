module

public import FactorGraphDebateInCohomology.RestrictedCutWitness
public import FactorGraphDebateInCohomology.PreferredSigning

/-! # Rational realization in the original positive comparison coordinates -/

@[expose] public section

namespace FactorGraphDebate

noncomputable def weightFromPenalty (a : Bit) (y : ℝ) : ℝ :=
  if a = 0 then y else y⁻¹

theorem weightFromPenalty_properties (a : Bit) (y : ℝ) (hy : 0 < y ∧ y < 1) :
    0 < weightFromPenalty a y ∧ weightFromPenalty a y ≠ 1 ∧
      preferredBit (weightFromPenalty a y) = a ∧ penalty (weightFromPenalty a y) = y := by
  rcases bit_eq_zero_or_one a with rfl | rfl
  · simp only [weightFromPenalty, ite_true]
    have hnot : ¬1 < y := by linarith
    exact ⟨hy.1, ne_of_lt hy.2, ite_eq_right hnot, ite_eq_right hnot⟩
  · have hi : 1 < y⁻¹ := (one_lt_inv₀ hy.1).mpr hy.2
    simp only [weightFromPenalty, one_ne_zero, ite_false]
    exact ⟨inv_pos.mpr hy.1, ne_of_gt hi, ite_eq_left hi,
      by rw [penalty, ite_eq_left hi, inv_inv]⟩

namespace Graph

variable {V E : Type*} [Fintype V] [Fintype E] (K : Graph V E)

structure RationalWeightSection (α : E → Bit) (g t : V) where
  weight : ℝ → E → ℝ
  positive : ∀ R, 0 < R → ∀ e, 0 < weight R e
  active : ∀ R, 0 < R → ∀ e, weight R e ≠ 1
  preferred : ∀ R, 0 < R → ∀ e, preferredBit (weight R e) = α e
  right_inverse : ∀ R, 0 < R → K.pinOdds (weight R) g t = R
  rational : ∀ e, IsRationalOnPositive (fun R => weight R e)

noncomputable def RationalOddsSection.toWeights {α : E → Bit} {g t : V}
    (S : K.RationalOddsSection α g t) : K.RationalWeightSection α g t := by
  let w (R : ℝ) (e : E) := weightFromPenalty (α e) (S.penalty R e)
  have hp (R : ℝ) (hR : 0 < R) (e : E) :=
    weightFromPenalty_properties (α e) (S.penalty R e) (S.bounds R hR e)
  refine {
    weight := w
    positive := fun R hR e => (hp R hR e).1
    active := fun R hR e => (hp R hR e).2.1
    preferred := fun R hR e => (hp R hR e).2.2.1
    right_inverse := ?_
    rational := ?_ }
  · intro R hR
    rw [K.pinOdds_preferred (w R) (fun e => (hp R hR e).1)]
    have hpen : (fun e => FactorGraphDebate.penalty (w R e)) = S.penalty R :=
      funext (fun e => (hp R hR e).2.2.2)
    have hsign : (fun e => preferredBit (w R e)) = α :=
      funext (fun e => (hp R hR e).2.2.1)
    rw [hpen, hsign]
    exact S.right_inverse R hR
  · intro e
    by_cases ha : α e = 0
    · simpa only [w, weightFromPenalty, ite_eq_left ha] using S.rational e
    · simpa only [w, weightFromPenalty, ite_eq_right ha] using
        (S.rational e).inv (fun R hR => (S.bounds R hR e).1.ne')

theorem exists_rationalWeightSection_of_path_unbalanced (α : E → Bit) (g t : V)
    (hgt : g ≠ t)
    (hunbal : (K.pinPathSupport g t).classOf ∅ (fun e => α e.val) ≠ 0) :
    Nonempty (K.RationalWeightSection α g t) := by
  obtain ⟨S⟩ := K.exists_rationalOddsSection_of_path_unbalanced α g t hgt hunbal
  exact ⟨S.toWeights K⟩

end Graph
end FactorGraphDebate
