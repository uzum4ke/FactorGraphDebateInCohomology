module

public import FactorGraphDebateInCohomology.TwoCutInterior
public import FactorGraphDebateInCohomology.RationalPartitions
public import FactorGraphDebateInCohomology.ForkToCut

/-! # A global rational right inverse for the odds on an unbalanced support -/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E : Type*} [Fintype V] [Fintype E] (K : Graph V E)

/-- One fixed rational map, defined for every positive target odds. -/
structure RationalOddsSection (α : E → Bit) (g t : V) where
  penalty : ℝ → E → ℝ
  bounds : ∀ R, 0 < R → ∀ e, 0 < penalty R e ∧ penalty R e < 1
  right_inverse : ∀ R, 0 < R → K.signedOdds (penalty R) α g t = R
  rational : ∀ e, IsRationalOnPositive (fun R => penalty R e)

namespace TwoCutWitness

variable {K} {α : E → Bit} {g t : V}

noncomputable def defect (F : K.TwoCutWitness α g t) (R x : ℝ) : ℝ := by
  classical
  exact K.signedPinPartition (Function.update (F.interior R) F.e x) α g t 0 -
    R * K.signedPinPartition (Function.update (F.interior R) F.e x) α g t 1

theorem defect_rational (F : K.TwoCutWitness α g t) (x : ℚ) :
    IsRationalOnPositive (fun R => F.defect R x) := by
  classical
  have hy (h : E) : IsRationalOnPositive
      (fun R => Function.update (F.interior R) F.e (x : ℝ) h) := by
    by_cases hh : h = F.e
    · simpa only [hh, Function.update_self] using IsRationalOnPositive.const x
    · simpa only [Function.update_of_ne hh] using F.interior_rational h
  exact (K.signedPinPartition_rational _ hy α g t 0).sub
    (IsRationalOnPositive.id.mul (K.signedPinPartition_rational _ hy α g t 1))

noncomputable def rationalSection (F : K.TwoCutWitness α g t) (hgt : g ≠ t) :
    K.RationalOddsSection α g t := by
  classical
  let root (R : ℝ) := F.defect R 0 / (F.defect R 0 - F.defect R 1)
  have hr0 : IsRationalOnPositive (fun R => F.defect R 0) := by
    simpa only [Rat.cast_zero] using F.defect_rational 0
  have hr1 : IsRationalOnPositive (fun R => F.defect R 1) := by
    simpa only [Rat.cast_one] using F.defect_rational 1
  have hroot : IsRationalOnPositive root :=
    hr0.div (hr0.sub hr1) (by
      intro R hR
      have hh := F.endpoint_signs R hR
      change F.defect R 0 - F.defect R 1 ≠ 0
      change 0 < F.defect R 0 ∧ F.defect R 1 < 0 at hh
      linarith)
  have htune (R : ℝ) (hR : 0 < R) :=
    K.tune_penalty (F.interior R) α g t hgt F.e R
      (fun h _ => F.interior_bounds R hR h) (F.endpoint_signs R hR).1
      (F.endpoint_signs R hR).2
  refine {
    penalty := fun R => Function.update (F.interior R) F.e (root R)
    bounds := fun R hR => (htune R hR).1
    right_inverse := fun R hR => (htune R hR).2
    rational := ?_ }
  intro h
  by_cases hh : h = F.e
  · simpa only [hh, Function.update_self] using hroot
  · simpa only [Function.update_of_ne hh] using F.interior_rational h

end TwoCutWitness

/-- Unbalance on the union of simple pin paths admits a single rational
right inverse, with every normalized penalty strictly between zero and one. -/
theorem exists_rationalOddsSection (α : E → Bit) (g t : V) (hgt : g ≠ t)
    (hcore : K.AllEdgesOnPaths g t) (hunbal : K.classOf ∅ α ≠ 0) :
    Nonempty (K.RationalOddsSection α g t) := by
  obtain ⟨F⟩ := K.exists_conflictingFork α g t hcore hunbal
  obtain ⟨W⟩ := F.exists_twoCutWitness
  exact ⟨W.rationalSection hgt⟩

theorem RationalOddsSection.rational_target {α : E → Bit} {g t : V}
    (S : K.RationalOddsSection α g t) (R : ℚ) (hR : 0 < R) :
    (∀ e, ∃ q : ℚ, S.penalty R e = q) ∧ K.signedOdds (S.penalty R) α g t = R := by
  exact ⟨fun e => (S.rational e).exists_rat_value R hR,
    S.right_inverse R (by exact_mod_cast hR)⟩

end FactorGraphDebate.Graph
