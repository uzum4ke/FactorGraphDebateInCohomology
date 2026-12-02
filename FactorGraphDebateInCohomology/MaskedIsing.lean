module

public import FactorGraphDebateInCohomology.FerromagneticStrictness
public import FactorGraphDebateInCohomology.PreferenceClass
public import FactorGraphDebateInCohomology.FourierExpansion

/-! # Masked couplings and the strictness criterion in the later active graph -/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E : Type*} [Fintype V] [Fintype E] (K : Graph V E)

open Classical in
theorem isingCorrelation_mask_restrict (J : E → ℝ) (p : E → Prop)
    (g t : V) (hgt : g ≠ t) :
    K.isingCorrelation (fun e => if p e then J e else 0) g t =
      (K.restrictEdges p).isingCorrelation (fun e => J e.val) g t := by
  classical
  rw [K.isingCorrelation_eq_pinBias, (K.restrictEdges p).isingCorrelation_eq_pinBias,
    K.pinBias_eq_odds _ (fun _ => Real.exp_pos _) g t hgt,
    (K.restrictEdges p).pinBias_eq_odds _ (fun _ => Real.exp_pos _) g t hgt]
  have hw : (fun e => Real.exp (-2 * (if p e then J e else 0))) =
      neutralize p (fun e => Real.exp (-2 * J e)) := by
    funext e
    by_cases he : p e <;> simp [neutralize, he]
  rw [hw, K.pinOdds_neutralize]

theorem isingCorrelation_eq_zero_of_disconnected (J : E → ℝ) (g t : V) (hgt : g ≠ t)
    (hc : K.component g ≠ K.component t) : K.isingCorrelation J g t = 0 := by
  rw [K.isingCorrelation_eq_pinBias, K.pinBias_eq_odds _ (fun _ => Real.exp_pos _) g t hgt,
    K.pinOdds_eq_one_of_disconnected _ (fun _ => Real.exp_pos _) g t hc]
  norm_num

theorem isingCorrelation_zero (g t : V) (hgt : g ≠ t) :
    K.isingCorrelation 0 g t = 0 := by
  classical
  let : DecidableEq V := Classical.decEq _
  have hw (s : V → Bit) : K.isingWeight 0 s = 1 := by
    simp only [isingWeight, Pi.zero_apply, zero_mul, Finset.sum_const_zero, Real.exp_zero]
  have hc : K.pinCharacter g t ≠ 0 := by
    intro h
    have he := congrFun h g
    simp [pinCharacter, Pi.single_apply, hgt, Ne.symm hgt] at he
  unfold isingCorrelation isingMoment
  simp_rw [hw, mul_one, ← K.character_pinCharacter g t]
  rw [sum_character, ite_eq_right hc, zero_div]

open Classical in
theorem isingCorrelation_pos_of_connected (J : E → ℝ) (hJ : ∀ e, 0 < J e)
    (g t : V) (hgt : g ≠ t) (hc : K.component g = K.component t) :
    0 < K.isingCorrelation J g t := by
  obtain ⟨p, hp⟩ := K.exists_edgePath_of_component_eq g t hc
  have hex : ∃ e, e ∈ p.edges := by
    cases p with
    | nil => exact (hgt rfl).elim
    | cons e p => exact ⟨e.edge, List.mem_cons_self⟩
  obtain ⟨e, he⟩ := hex
  have hm := K.isingCorrelation_reveal_margin 0 J (fun _ => le_rfl) (fun f => (hJ f).le)
    g t p hp e he rfl
  rw [K.isingCorrelation_zero g t hgt, sub_zero] at hm
  exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) (Finset.prod_pos fun f _ => hJ f)) hm

open Classical in
/-- A strict masked reveal occurs exactly when the later active graph has
a simple pin path using a newly exposed edge. -/
theorem isingCorrelation_masks_strict_iff (J : E → ℝ) (hJ : ∀ e, 0 < J e)
    (S T : E → Prop) (hST : ∀ e, S e → T e) (g t : V) (hgt : g ≠ t) :
    K.isingCorrelation (fun e => if S e then J e else 0) g t <
        K.isingCorrelation (fun e => if T e then J e else 0) g t ↔
      ∃ e : {e // T e}, (K.restrictEdges T).OnPinPath g t e ∧ ¬S e.val := by
  classical
  have hmask : (fun e => if S e then J e else 0) =
      (fun e => if T e then (if S e then J e else 0) else 0) := by
    funext e
    by_cases hs : S e
    · simp [hs, hST e hs]
    · simp [hs]
  rw [hmask, K.isingCorrelation_mask_restrict _ T g t hgt,
    K.isingCorrelation_mask_restrict _ T g t hgt]
  exact (K.restrictEdges T).isingCorrelation_mask_strict_iff _ (fun e => hJ e.val)
    (fun e => S e.val) g t hgt

end FactorGraphDebate.Graph
