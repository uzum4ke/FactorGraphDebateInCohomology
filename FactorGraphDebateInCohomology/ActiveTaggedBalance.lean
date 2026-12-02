module

public import FactorGraphDebateInCohomology.ActivePathReduction
public import FactorGraphDebateInCohomology.BalancedOscillation

/-! # Balanced revelation on the full active path support of arbitrary weights -/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E C : Type*} [Fintype V] [Fintype E] (K : Graph V E)

abbrev ActivePathEdge (z : E → ℝ) (g t : V) :=
  {e : {e : E // z e ≠ 1} // (K.activeGraphFor z).OnPinPath g t e}

noncomputable def activePathWeight (z : E → ℝ) (g t : V) (e : K.ActivePathEdge z g t) : ℝ :=
  z e.val.val

def activePathTag (z : E → ℝ) (g t : V) (tag : E → Finset C)
    (e : K.ActivePathEdge z g t) : Finset C := tag e.val.val

noncomputable def activePreference (z : E → ℝ) (g t : V) :
    K.ActivePathEdge z g t → Bit := fun e => preferredBit (K.activePathWeight z g t e)

noncomputable def activeStrength (z : E → ℝ) (g t : V) :
    K.ActivePathEdge z g t → ℝ := fun e => strength (K.activePathWeight z g t e)

theorem activeStrength_pos (z : E → ℝ) (hz : ∀ e, 0 < z e) (g t : V) :
    ∀ e, 0 < K.activeStrength z g t e := by
  intro e
  exact (strength_pos_iff (hz e.val.val)).mpr e.val.property

noncomputable def activePreferenceClass (z : E → ℝ) (g t : V) :
    (K.activePathGraph z g t).H1 (A := Bit) ((K.activePathGraph z g t).twoBoundary g t) :=
  (K.activePathGraph z g t).classOf _ (K.activePreference z g t)

def HasActiveLift (z : E → ℝ) (g t : V) (i : Bit) : Prop :=
  K.activePreferenceClass z g t = (K.activePathGraph z g t).boundaryClass _
    ((K.activePathGraph z g t).boundaryBit g t i)

open Classical in
/-- This identifies the actual masked judge with the single normalized
signed model used for all subsequent transcripts. -/
theorem masked_logOdds_eq_active_tagged (z : E → ℝ) (hz : ∀ e, 0 < z e)
    (tag : E → Finset C) (S : Finset C) (g t : V) (hgt : g ≠ t) :
    Real.log (K.pinOdds (neutralize (fun e => tag e ⊆ S) z) g t) =
      (K.activePathGraph z g t).taggedLogOdds (K.activeStrength z g t)
        (K.activePreference z g t) (K.activePathTag z g t tag) g t S := by
  classical
  rw [K.masked_pinOdds_eq_activePath z hz tag S g t hgt]
  rw [(K.activePathGraph z g t).pinOdds_tagged_preferred
    (fun e => z e.val.val) (fun e => hz e.val.val) (fun e => tag e.val.val) S g t]
  rfl

open Classical in
theorem active_balanced_direction (z : E → ℝ) (hz : ∀ e, 0 < z e)
    (g t : V) (hgt : g ≠ t) (i : Bit) (hα : K.HasActiveLift z g t i)
    (tag : E → Finset C) (S T : Finset C) (hST : S ⊆ T) :
    0 ≤ spin i * Real.log (K.pinOdds (neutralize (fun e => tag e ⊆ S) z) g t) ∧
      spin i * Real.log (K.pinOdds (neutralize (fun e => tag e ⊆ S) z) g t) ≤
        spin i * Real.log (K.pinOdds (neutralize (fun e => tag e ⊆ T) z) g t) := by
  classical
  rw [K.masked_logOdds_eq_active_tagged z hz tag S g t hgt,
    K.masked_logOdds_eq_active_tagged z hz tag T g t hgt]
  exact (K.activePathGraph z g t).balanced_tagged_direction _ g t hgt i hα _
    (fun e => (K.activeStrength_pos z hz g t e).le) _ S T hST

end FactorGraphDebate.Graph
