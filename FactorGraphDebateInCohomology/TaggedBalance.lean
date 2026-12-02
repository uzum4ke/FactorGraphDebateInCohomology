module

public import FactorGraphDebateInCohomology.BalancedLogOdds
public import FactorGraphDebateInCohomology.MaskedIsing
public import FactorGraphDebateInCohomology.TaggedSufficiency

/-! # Uniform direction, strict movement, and full verdict for tagged balanced models -/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E C : Type*} [Fintype V] [Fintype E] (K : Graph V E)

noncomputable def taggedCoupling (ρ : E → ℝ) (tag : E → Finset C) (S : Finset C) (e : E) : ℝ :=
  @ite ℝ (tag e ⊆ S) (Classical.propDecidable _) (ρ e / 2) 0

noncomputable def taggedLogOdds (ρ : E → ℝ) (α : E → Bit) (tag : E → Finset C)
    (g t : V) (S : Finset C) : ℝ :=
  Real.log (K.signedOdds (fun e => Real.exp (-2 * taggedCoupling ρ tag S e)) α g t)

theorem taggedCoupling_nonneg (ρ : E → ℝ) (hρ : ∀ e, 0 ≤ ρ e)
    (tag : E → Finset C) (S : Finset C) : ∀ e, 0 ≤ taggedCoupling ρ tag S e := by
  classical
  intro e
  unfold taggedCoupling
  split_ifs
  · exact div_nonneg (hρ e) (by norm_num)
  · exact le_rfl

theorem taggedCoupling_mono (ρ : E → ℝ) (hρ : ∀ e, 0 ≤ ρ e)
    (tag : E → Finset C) (S T : Finset C) (hST : S ⊆ T) :
    ∀ e, taggedCoupling ρ tag S e ≤ taggedCoupling ρ tag T e := by
  classical
  intro e
  unfold taggedCoupling
  by_cases hs : tag e ⊆ S
  · rw [ite_eq_left hs, ite_eq_left (hs.trans hST)]
  · rw [ite_eq_right hs]
    split_ifs
    · exact div_nonneg (hρ e) (by norm_num)
    · exact le_rfl

theorem balanced_tagged_direction (α : E → Bit) (g t : V) (hgt : g ≠ t) (i : Bit)
    (hα : K.classOf (K.twoBoundary g t) α = K.boundaryClass _ (K.boundaryBit g t i))
    (ρ : E → ℝ) (hρ : ∀ e, 0 ≤ ρ e) (tag : E → Finset C)
    (S T : Finset C) (hST : S ⊆ T) :
    0 ≤ spin i * K.taggedLogOdds ρ α tag g t S ∧
      spin i * K.taggedLogOdds ρ α tag g t S ≤ spin i * K.taggedLogOdds ρ α tag g t T :=
  ⟨K.balanced_logOdds_nonneg α g t hgt i hα _ (taggedCoupling_nonneg ρ hρ tag S),
    K.balanced_logOdds_mono α g t hgt i hα _ _ (taggedCoupling_nonneg ρ hρ tag S)
      (taggedCoupling_mono ρ hρ tag S T hST)⟩

open Classical in
/-- The strictness criterion uses the later active graph and preserves tags. -/
theorem balanced_tagged_strict_iff (α : E → Bit) (g t : V) (hgt : g ≠ t) (i : Bit)
    (hα : K.classOf (K.twoBoundary g t) α = K.boundaryClass _ (K.boundaryBit g t i))
    (ρ : E → ℝ) (hρ : ∀ e, 0 < ρ e) (tag : E → Finset C)
    (S T : Finset C) (hST : S ⊆ T) :
    spin i * K.taggedLogOdds ρ α tag g t S < spin i * K.taggedLogOdds ρ α tag g t T ↔
      ∃ e : {e // tag e ⊆ T}, (K.revealedGraph tag T).OnPinPath g t e ∧ ¬tag e.val ⊆ S := by
  classical
  rw [taggedLogOdds, taggedLogOdds, ← K.signedBias_lt_iff_logOdds _ _
    (fun _ => Real.exp_pos _) (fun _ => Real.exp_pos _) α g t hgt i,
    K.balanced_signedBias α g t hgt i hα, K.balanced_signedBias α g t hgt i hα]
  exact K.isingCorrelation_masks_strict_iff (fun e => ρ e / 2)
    (fun e => div_pos (hρ e) (by norm_num)) (fun e => tag e ⊆ S) (fun e => tag e ⊆ T)
    (fun _ h => h.trans hST) g t hgt

theorem balanced_full_verdict [Fintype C] (α : E → Bit) (g t : V) (hgt : g ≠ t)
    (hc : K.component g = K.component t) (i : Bit)
    (hα : K.classOf (K.twoBoundary g t) α = K.boundaryClass _ (K.boundaryBit g t i))
    (ρ : E → ℝ) (hρ : ∀ e, 0 < ρ e) (tag : E → Finset C) :
    0 < spin i * K.taggedLogOdds ρ α tag g t Finset.univ := by
  classical
  unfold taggedLogOdds
  apply (K.signedBias_pos_iff_logOdds _ (fun _ => Real.exp_pos _) α g t hgt i).mp
  rw [K.balanced_signedBias α g t hgt i hα]
  have heq : taggedCoupling ρ tag Finset.univ = fun e => ρ e / 2 := by
    funext e
    exact ite_eq_left (Finset.subset_univ _)
  rw [heq]
  exact K.isingCorrelation_pos_of_connected _ (fun e => div_pos (hρ e) (by norm_num)) g t hgt hc

theorem balanced_full_eq_iff [Fintype C] (α : E → Bit) (g t : V) (hgt : g ≠ t) (i : Bit)
    (hα : K.classOf (K.twoBoundary g t) α = K.boundaryClass _ (K.boundaryBit g t i))
    (ρ : E → ℝ) (hρ : ∀ e, 0 < ρ e) (tag : E → Finset C) (S : Finset C) :
    K.taggedLogOdds ρ α tag g t S = K.taggedLogOdds ρ α tag g t Finset.univ ↔
      ∀ e, K.OnPinPath g t e → tag e ⊆ S := by
  classical
  have hfull : taggedCoupling ρ tag Finset.univ = fun e => ρ e / 2 := by
    funext e
    exact ite_eq_left (Finset.subset_univ _)
  have hstrict : spin i * K.taggedLogOdds ρ α tag g t S <
        spin i * K.taggedLogOdds ρ α tag g t Finset.univ ↔
      ∃ e, K.OnPinPath g t e ∧ ¬tag e ⊆ S := by
    rw [taggedLogOdds, taggedLogOdds, ← K.signedBias_lt_iff_logOdds _ _
      (fun _ => Real.exp_pos _) (fun _ => Real.exp_pos _) α g t hgt i,
      K.balanced_signedBias α g t hgt i hα, K.balanced_signedBias α g t hgt i hα, hfull]
    exact K.isingCorrelation_mask_strict_iff (fun e => ρ e / 2)
      (fun e => div_pos (hρ e) (by norm_num)) (fun e => tag e ⊆ S) g t hgt
  constructor
  · intro he e hp
    by_contra ht
    have h := hstrict.mpr ⟨e, hp, ht⟩
    rw [he] at h
    exact lt_irrefl _ h
  · intro h
    have hnot : ¬spin i * K.taggedLogOdds ρ α tag g t S <
        spin i * K.taggedLogOdds ρ α tag g t Finset.univ := by
      rw [hstrict]
      rintro ⟨e, he, hn⟩
      exact hn (h e he)
    have hm := (K.balanced_tagged_direction α g t hgt i hα ρ (fun e => (hρ e).le)
      tag S Finset.univ (Finset.subset_univ _)).2
    exact mul_left_cancel₀ (spin_ne_zero i) (le_antisymm hm (not_lt.mp hnot))

end FactorGraphDebate.Graph
