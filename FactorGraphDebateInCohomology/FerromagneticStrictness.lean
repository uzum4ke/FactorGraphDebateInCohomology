module

public import FactorGraphDebateInCohomology.StrictRevealMargin
public import FactorGraphDebateInCohomology.PathSupportEquivalence
public import FactorGraphDebateInCohomology.IsingPinBias
public import FactorGraphDebateInCohomology.PathCancellation

/-! # Strict ferromagnetic revelation is determined by the later path support -/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E : Type*} [Fintype V] [Fintype E] (K : Graph V E)

theorem isingCorrelation_eq_of_path_eq (J J' : E → ℝ) (g t : V) (hgt : g ≠ t)
    (h : ∀ e, K.OnPinPath g t e → J e = J' e) :
    K.isingCorrelation J g t = K.isingCorrelation J' g t := by
  classical
  rw [K.isingCorrelation_eq_pinBias, K.isingCorrelation_eq_pinBias,
    K.pinBias_eq_odds _ (fun _ => Real.exp_pos _) g t hgt,
    K.pinBias_eq_odds _ (fun _ => Real.exp_pos _) g t hgt]
  have heq : K.pinOdds (fun e => Real.exp (-2 * J e)) g t =
      K.pinOdds (fun e => Real.exp (-2 * J' e)) g t := by
    rw [K.pinOdds_eq_pathSupport _ (fun _ => Real.exp_pos _) g t hgt,
      K.pinOdds_eq_pathSupport _ (fun _ => Real.exp_pos _) g t hgt]
    congr 1
    funext e
    rw [h e.val e.property]
  rw [heq]

open Classical in
/-- If `e` is absent initially, one later simple path supplies a uniform
positive reveal margin, even when other couplings change as well. -/
theorem isingCorrelation_reveal_margin (J J' : E → ℝ) (hJ : ∀ e, 0 ≤ J e)
    (hJJ' : ∀ e, J e ≤ J' e) (g t : V) (p : K.EdgeWalk g t) (hp : p.IsPath)
    (e : E) (he : e ∈ p.edges) (hJe : J e = 0) :
    Real.exp (-2 * ∑ f, J' f) * (∏ f ∈ p.edges.toFinset, J' f) ≤
      K.isingCorrelation J' g t - K.isingCorrelation J g t := by
  classical
  have hJ' : ∀ f, 0 ≤ J' f := fun f => (hJ f).trans (hJJ' f)
  have hle : ∀ f, J f ≤ Function.update J' e 0 f := by
    intro f
    by_cases hf : f = e
    · subst f
      simp [hJe]
    · simpa only [Function.update_of_ne hf] using hJJ' f
  have hm := K.isingCorrelation_mono J (Function.update J' e 0) hJ hle g t
  have hmargin := K.isingCorrelation_edge_margin J' hJ' g t p hp e he
  have he' := List.mem_toFinset.mpr he
  rw [← Finset.mul_prod_erase p.edges.toFinset J' he']
  nlinarith only [hm, hmargin]

open Classical in
theorem isingCorrelation_mask_strict_iff (J : E → ℝ) (hJ : ∀ e, 0 < J e)
    (visible : E → Prop) (g t : V) (hgt : g ≠ t) :
    K.isingCorrelation (fun e => if visible e then J e else 0) g t < K.isingCorrelation J g t ↔
      ∃ e, K.OnPinPath g t e ∧ ¬visible e := by
  classical
  constructor
  · intro h
    by_contra! hn
    have heq := K.isingCorrelation_eq_of_path_eq
      (fun e => if visible e then J e else 0) J g t hgt (fun e he => ite_eq_left (hn e he))
    exact (ne_of_lt h) heq
  · rintro ⟨e, he, hnot⟩
    obtain ⟨p, hp, hep⟩ := (K.onEdgePath_iff_onPinPath g t e).mpr he
    have hnonneg : ∀ f, 0 ≤ (if visible f then J f else 0) := by
      intro f
      split_ifs
      · exact (hJ f).le
      · exact le_rfl
    have hle : ∀ f, (if visible f then J f else 0) ≤ J f := by
      intro f
      split_ifs
      · exact le_rfl
      · exact (hJ f).le
    have hm := K.isingCorrelation_reveal_margin _ J hnonneg hle g t p hp e hep (ite_eq_right hnot)
    have hpos : 0 < Real.exp (-2 * ∑ f, J f) * ∏ f ∈ p.edges.toFinset, J f :=
      mul_pos (Real.exp_pos _) (Finset.prod_pos fun f _ => hJ f)
    linarith

end FactorGraphDebate.Graph
