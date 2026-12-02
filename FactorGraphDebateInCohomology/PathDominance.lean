module

public import FactorGraphDebateInCohomology.PathFace
public import FactorGraphDebateInCohomology.SignedContinuity

/-! # Any active path can determine a strict full verdict at suitable strengths -/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E : Type*} [Fintype V] [Fintype E] (K : Graph V E)

noncomputable def pathInterior {g t : V} (p : K.EdgeWalk g t) (ε : ℝ) (e : E) : ℝ := by
  classical
  exact if e ∈ p.edges then ε else 1 - ε

theorem continuous_pathInterior {g t : V} (p : K.EdgeWalk g t) (e : E) :
    Continuous (fun ε => K.pathInterior p ε e) := by
  classical
  unfold pathInterior
  split_ifs
  · exact continuous_id
  · exact continuous_const.sub continuous_id

theorem pathInterior_zero {g t : V} (p : K.EdgeWalk g t) : K.pathInterior p 0 = K.pathFace p := by
  classical
  funext e
  by_cases he : e ∈ p.edges <;> simp [pathInterior, pathFace, he]

theorem pathInterior_bounds {g t : V} (p : K.EdgeWalk g t) (ε : ℝ) (hε : 0 < ε)
    (hε1 : ε < 1) : ∀ e, 0 < K.pathInterior p ε e ∧ K.pathInterior p ε e < 1 := by
  classical
  intro e
  unfold pathInterior
  split_ifs <;> constructor <;> linarith

theorem path_dominates_odds_zero {g t : V} (p : K.EdgeWalk g t) (hp : p.IsPath)
    (α : E → Bit) (hpar : p.parity α = 0) (R : ℝ) :
    ∃ y : E → ℝ, (∀ e, 0 < y e ∧ y e < 1) ∧
      0 < K.signedPinPartition y α g t 0 - R * K.signedPinPartition y α g t 1 := by
  classical
  let F (ε : ℝ) := K.signedPinPartition (K.pathInterior p ε) α g t 0 -
    R * K.signedPinPartition (K.pathInterior p ε) α g t 1
  have hF : Continuous F :=
    (K.continuous_signedPinPartition _ (K.continuous_pathInterior p) α g t 0).sub
      ((K.continuous_signedPinPartition _ (K.continuous_pathInterior p) α g t 1).const_mul R)
  have hgood := K.signedPinPartition_pathFace_correct p hp α
  have hbad := K.signedPinPartition_pathFace_wrong p α 1 (by rw [hpar]; exact one_ne_zero)
  rw [hpar] at hgood
  have h0 : 0 < F 0 := by
    dsimp only [F]
    rw [K.pathInterior_zero, hbad, mul_zero, sub_zero]
    linarith
  obtain ⟨ε, hε, hε1, hpos⟩ := exists_positive_near_zero F hF.continuousAt h0
  exact ⟨K.pathInterior p ε, K.pathInterior_bounds p ε hε hε1, hpos⟩

theorem path_dominates_odds_one {g t : V} (p : K.EdgeWalk g t) (hp : p.IsPath)
    (α : E → Bit) (hpar : p.parity α = 1) (R : ℝ) (hR : 0 < R) :
    ∃ y : E → ℝ, (∀ e, 0 < y e ∧ y e < 1) ∧
      K.signedPinPartition y α g t 0 - R * K.signedPinPartition y α g t 1 < 0 := by
  classical
  let F (ε : ℝ) := R * K.signedPinPartition (K.pathInterior p ε) α g t 1 -
    K.signedPinPartition (K.pathInterior p ε) α g t 0
  have hF : Continuous F :=
    ((K.continuous_signedPinPartition _ (K.continuous_pathInterior p) α g t 1).const_mul R).sub
      (K.continuous_signedPinPartition _ (K.continuous_pathInterior p) α g t 0)
  have hgood := K.signedPinPartition_pathFace_correct p hp α
  have hbad := K.signedPinPartition_pathFace_wrong p α 0 (by rw [hpar]; exact zero_ne_one)
  rw [hpar] at hgood
  have h0 : 0 < F 0 := by
    dsimp only [F]
    rw [K.pathInterior_zero, hbad, sub_zero]
    exact mul_pos hR (lt_of_lt_of_le zero_lt_one hgood)
  obtain ⟨ε, hε, hε1, hpos⟩ := exists_positive_near_zero F hF.continuousAt h0
  refine ⟨K.pathInterior p ε, K.pathInterior_bounds p ε hε hε1, ?_⟩
  change 0 < R * _ - _ at hpos
  linarith

end FactorGraphDebate.Graph
