module

public import FactorGraphDebateInCohomology.PathDominance
public import FactorGraphDebateInCohomology.PathCycleBalance
public import FactorGraphDebateInCohomology.PreferenceClass
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.Convex.Basic

/-! # Conflicting path parities realize every positive full odds value -/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E : Type*} [Fintype V] [Fintype E] (K : Graph V E)

theorem conflicting_paths_of_unbalanced (α : E → Bit) (g t : V)
    (hcore : K.AllEdgesOnPaths g t) (hunbal : K.classOf ∅ α ≠ 0) :
    (∃ p : K.EdgeWalk g t, p.IsPath ∧ p.parity α = 0) ∧
      (∃ p : K.EdgeWalk g t, p.IsPath ∧ p.parity α = 1) := by
  classical
  have hn (i : Bit) : ¬∀ p : K.EdgeWalk g t, p.IsPath → p.parity α = i := by
    intro h
    exact hunbal ((K.cycleBalanced_iff_absolute_zero α).mp
      (K.cycleBalanced_of_common_path_parity α g t hcore i h))
  constructor
  · have h := hn 1
    push_neg at h
    obtain ⟨p, hp, he⟩ := h
    rcases bit_eq_zero_or_one (p.parity α) with h0 | h1
    · exact ⟨p, hp, h0⟩
    · exact (he h1).elim
  · have h := hn 0
    push_neg at h
    obtain ⟨p, hp, he⟩ := h
    rcases bit_eq_zero_or_one (p.parity α) with h0 | h1
    · exact (he h0).elim
    · exact ⟨p, hp, h1⟩

/-- The odds map on the open penalty cube is onto as soon as two simple
pin paths have conflicting preferred parities. -/
theorem signedOdds_surjective_of_paths (α : E → Bit) (g t : V) (hgt : g ≠ t)
    (p₀ p₁ : K.EdgeWalk g t) (hp₀ : p₀.IsPath) (hp₁ : p₁.IsPath)
    (hpar₀ : p₀.parity α = 0) (hpar₁ : p₁.parity α = 1) (R : ℝ) (hR : 0 < R) :
    ∃ y : E → ℝ, (∀ e, 0 < y e ∧ y e < 1) ∧ K.signedOdds y α g t = R := by
  classical
  obtain ⟨a, ha, hFa⟩ := K.path_dominates_odds_zero p₀ hp₀ α hpar₀ R
  obtain ⟨b, hb, hFb⟩ := K.path_dominates_odds_one p₁ hp₁ α hpar₁ R hR
  let y (u : ℝ) (e : E) := (1 - u) * a e + u * b e
  let F (u : ℝ) := K.signedPinPartition (y u) α g t 0 -
    R * K.signedPinPartition (y u) α g t 1
  have hy (e : E) : Continuous (fun u => y u e) :=
    ((continuous_const.sub continuous_id).mul_const _).add (continuous_id.mul_const _)
  have hF : Continuous F :=
    (K.continuous_signedPinPartition y hy α g t 0).sub
      ((K.continuous_signedPinPartition y hy α g t 1).const_mul R)
  have h0 : 0 < F 0 := by simpa [F, y] using hFa
  have h1 : F 1 < 0 := by simpa [F, y] using hFb
  obtain ⟨u, hu, hFu⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1)
    hF.continuousOn ⟨h1.le, h0.le⟩
  have hyint : ∀ e, 0 < y u e ∧ y u e < 1 := by
    intro e
    have h := (convex_Ioo (0 : ℝ) 1) (ha e) (hb e)
      (sub_nonneg.mpr hu.2) hu.1 (by ring : 1 - u + u = 1)
    exact h
  refine ⟨y u, hyint, ?_⟩
  apply (div_eq_iff (K.signedPinPartition_pos (y u) (fun e => (hyint e).1) α g t hgt 1).ne').mpr
  change K.signedPinPartition (y u) α g t 0 - R * K.signedPinPartition (y u) α g t 1 = 0 at hFu
  exact sub_eq_zero.mp hFu

theorem signedOdds_surjective_of_unbalanced (α : E → Bit) (g t : V) (hgt : g ≠ t)
    (hcore : K.AllEdgesOnPaths g t) (hunbal : K.classOf ∅ α ≠ 0) (R : ℝ) (hR : 0 < R) :
    ∃ y : E → ℝ, (∀ e, 0 < y e ∧ y e < 1) ∧ K.signedOdds y α g t = R := by
  obtain ⟨⟨p₀, hp₀, hpar₀⟩, ⟨p₁, hp₁, hpar₁⟩⟩ := K.conflicting_paths_of_unbalanced α g t hcore hunbal
  exact K.signedOdds_surjective_of_paths α g t hgt p₀ p₁ hp₀ hp₁ hpar₀ hpar₁ R hR

/-- Every real full log verdict occurs at strictly positive strengths. -/
theorem logOdds_surjective_of_unbalanced (α : E → Bit) (g t : V) (hgt : g ≠ t)
    (hcore : K.AllEdgesOnPaths g t) (hunbal : K.classOf ∅ α ≠ 0) (ℓ : ℝ) :
    ∃ ρ : E → ℝ, (∀ e, 0 < ρ e) ∧
      Real.log (K.signedOdds (fun e => Real.exp (-ρ e)) α g t) = ℓ := by
  obtain ⟨y, hy, hO⟩ := K.signedOdds_surjective_of_unbalanced α g t hgt hcore hunbal
    (Real.exp ℓ) (Real.exp_pos _)
  let ρ : E → ℝ := fun e => -Real.log (y e)
  have hρ : ∀ e, 0 < ρ e := fun e => neg_pos.mpr (Real.log_neg (hy e).1 (hy e).2)
  have heq : (fun e => Real.exp (-ρ e)) = y := by
    funext e
    exact (by simp only [ρ, neg_neg, Real.exp_log (hy e).1])
  refine ⟨ρ, hρ, ?_⟩
  rw [heq, hO, Real.log_exp]

end FactorGraphDebate.Graph
