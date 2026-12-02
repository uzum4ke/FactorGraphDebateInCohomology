module

public import FactorGraphDebateInCohomology.TaggedBalance
public import FactorGraphDebateInCohomology.ConflictSurjectivity

/-! # The balance / parity / uniform verdict / uniform revelation equivalence

The graph parameter is the active pin-path support. Thus `AllEdgesOnPaths`
is the structural support hypothesis, rather than an assumption of balance.
The converse is proved using the actual surjectivity of the odds map.
-/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E C : Type*} [Fintype V] [Fintype E] (K : Graph V E)

def UniformFullVerdict (α : E → Bit) (g t : V) : Prop :=
  ∃ i : Bit, ∀ ρ : E → ℝ, (∀ e, 0 < ρ e) →
    0 < spin i * Real.log (K.signedOdds (fun e => Real.exp (-ρ e)) α g t)

def UniformRevelationDirection (α : E → Bit) (g t : V) (tag : E → Finset C) : Prop :=
  ∃ i : Bit, ∀ ρ : E → ℝ, (∀ e, 0 < ρ e) → ∀ S T : Finset C, S ⊆ T →
    0 ≤ spin i * K.taggedLogOdds ρ α tag g t S ∧
      spin i * K.taggedLogOdds ρ α tag g t S ≤ spin i * K.taggedLogOdds ρ α tag g t T

theorem absolute_zero_iff_boundary_lift (α : E → Bit) (g t : V) (hgt : g ≠ t) :
    K.classOf ∅ α = 0 ↔
      ∃ i : Bit, K.classOf (K.twoBoundary g t) α = K.boundaryClass _ (K.boundaryBit g t i) := by
  constructor
  · intro h
    have h' : K.absoluteImage (K.twoBoundary g t) (K.classOf _ α) = 0 := h
    rcases (K.absolute_zero_iff_two_lifts g t hgt α).mp h' with h0 | h1
    · exact ⟨0, by rw [K.boundaryBit_zero]; exact h0⟩
    · exact ⟨1, h1⟩
  · rintro ⟨i, hi⟩
    have h := congrArg (K.absoluteImage (K.twoBoundary g t)) hi
    simpa only [K.absoluteImage_classOf, K.absoluteImage_boundaryClass] using h

theorem balance_iff_common_path_parity (α : E → Bit) (g t : V) (hgt : g ≠ t)
    (hc : K.component g = K.component t) (hcore : K.AllEdgesOnPaths g t) :
    K.classOf ∅ α = 0 ↔ ∃ i : Bit, ∀ p : K.EdgeWalk g t, p.IsPath → p.parity α = i := by
  rw [K.absolute_zero_iff_boundary_lift α g t hgt]
  exact exists_congr fun i => (K.common_path_parity_iff_relative α g t hgt hcore
    (K.nonempty_edgeWalk_iff.mpr hc) i).symm

theorem balance_iff_uniform_verdict (α : E → Bit) (g t : V) (hgt : g ≠ t)
    (hc : K.component g = K.component t) (hcore : K.AllEdgesOnPaths g t) :
    K.classOf ∅ α = 0 ↔ K.UniformFullVerdict α g t := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := (K.absolute_zero_iff_boundary_lift α g t hgt).mp h
    refine ⟨i, ?_⟩
    intro ρ hρ
    have hm := K.isingCorrelation_pos_of_connected (fun e => ρ e / 2)
      (fun e => div_pos (hρ e) (by norm_num)) g t hgt hc
    rw [← K.balanced_signedBias α g t hgt i hi] at hm
    have heq : (fun e => Real.exp (-2 * (ρ e / 2))) = fun e => Real.exp (-ρ e) := by
      funext e
      congr 1
      ring
    rw [heq] at hm
    exact (K.signedBias_pos_iff_logOdds _ (fun _ => Real.exp_pos _) α g t hgt i).mp hm
  · rintro ⟨i, hi⟩
    by_contra h
    obtain ⟨ρ, hρ, hL⟩ := K.logOdds_surjective_of_unbalanced α g t hgt hcore h (-spin i)
    have hv := hi ρ hρ
    rw [hL] at hv
    nlinarith [spin_sq i]

theorem taggedLogOdds_full [Fintype C] (ρ : E → ℝ) (α : E → Bit)
    (tag : E → Finset C) (g t : V) :
    K.taggedLogOdds ρ α tag g t Finset.univ =
      Real.log (K.signedOdds (fun e => Real.exp (-ρ e)) α g t) := by
  unfold taggedLogOdds
  congr 1
  congr 1
  funext e
  rw [taggedCoupling, ite_eq_left (Finset.subset_univ _)]
  congr 1
  ring

theorem balance_iff_uniform_direction [Fintype C] (α : E → Bit) (g t : V) (hgt : g ≠ t)
    (hcore : K.AllEdgesOnPaths g t) (tag : E → Finset C) :
    K.classOf ∅ α = 0 ↔ K.UniformRevelationDirection α g t tag := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := (K.absolute_zero_iff_boundary_lift α g t hgt).mp h
    exact ⟨i, fun ρ hρ S T hST => K.balanced_tagged_direction α g t hgt i hi ρ
      (fun e => (hρ e).le) tag S T hST⟩
  · rintro ⟨i, hi⟩
    by_contra h
    obtain ⟨ρ, hρ, hL⟩ := K.logOdds_surjective_of_unbalanced α g t hgt hcore h (-spin i)
    have hv := (hi ρ hρ Finset.univ Finset.univ (Finset.Subset.refl _)).1
    rw [K.taggedLogOdds_full, hL] at hv
    nlinarith [spin_sq i]

/-- The four equivalent conditions of Theorem B. Strict movement is supplied
by `balanced_tagged_strict_iff`, and `isingCorrelation_reveal_margin` gives
the quantitative margin. -/
theorem theoremB [Fintype C] (α : E → Bit) (g t : V) (hgt : g ≠ t)
    (hc : K.component g = K.component t) (hcore : K.AllEdgesOnPaths g t) (tag : E → Finset C) :
    (K.classOf ∅ α = 0 ↔ ∃ i : Bit, ∀ p : K.EdgeWalk g t, p.IsPath → p.parity α = i) ∧
      (K.classOf ∅ α = 0 ↔ K.UniformFullVerdict α g t) ∧
      (K.classOf ∅ α = 0 ↔ K.UniformRevelationDirection α g t tag) :=
  ⟨K.balance_iff_common_path_parity α g t hgt hc hcore,
    K.balance_iff_uniform_verdict α g t hgt hc hcore,
    K.balance_iff_uniform_direction α g t hgt hcore tag⟩

end FactorGraphDebate.Graph
