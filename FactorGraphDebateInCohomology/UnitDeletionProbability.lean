module

public import FactorGraphDebateInCohomology.UnitEdgeLaw

/-! # Exact uniform-fibre normalization after unit-edge deletion -/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E : Type*} [Fintype V] [Fintype E] (K : Graph V E)

noncomputable def deletionDegree (p : E → Prop) (D : Finset V) : ℕ := by
  classical
  exact Fintype.card (K.deletionMap p D).ker

theorem deletionDegree_pos (p : E → Prop) (D : Finset V) : 0 < K.deletionDegree p D := by
  classical
  exact Fintype.card_pos

open Classical in
theorem deletion_fibre_card (p : E → Prop) (D : Finset V) (γ : K.H1 (A := Bit) D) :
    Fintype.card {ν : K.H1 (A := Bit) D // K.deletionMap p D ν = K.deletionMap p D γ} =
      K.deletionDegree p D := by
  classical
  exact Fintype.card_congr (addHomFiberEquivKer (K.deletionMap p D) γ).symm

open Classical in
/-- Deleting unit edges divides every full-class probability by the common
kernel cardinality, independently of the chosen boundary class. -/
theorem classProbability_unit_deletion (z : E → ℝ) (hz : ∀ e, 0 < z e)
    (p : E → Prop) (hunit : ∀ e, ¬p e → z e = 1) (D : Finset V)
    (γ : K.H1 (A := Bit) D) :
    K.classProbability z D γ =
      (K.restrictEdges p).classProbability (fun e => z e.val) D (K.deletionMap p D γ) /
        K.deletionDegree p D := by
  classical
  let : Fintype (K.H1 (A := Bit) D) := Fintype.ofFinite _
  have hpush := (K.deletionInclusion p).classProbability_pushforward Subtype.val_injective
    D D (fun _ h => h) (fun e => z e.val) z hz (fun _ => rfl) (K.deletionMap p D γ)
  have hconst : K.classSum D (fun ν => eventTerm (K.deletionMap p D ν = K.deletionMap p D γ)
        (K.classProbability z D ν)) =
      (K.deletionDegree p D : ℝ) * K.classProbability z D γ := by
    unfold classSum
    have ht (ν : K.H1 (A := Bit) D) :
        eventTerm (K.deletionMap p D ν = K.deletionMap p D γ) (K.classProbability z D ν) =
          eventTerm (K.deletionMap p D ν = K.deletionMap p D γ) (K.classProbability z D γ) := by
      unfold eventTerm
      by_cases h : K.deletionMap p D ν = K.deletionMap p D γ
      · rw [ite_eq_left h, ite_eq_left h]
        exact K.classProbability_eq_of_deletion_eq z p hunit D ν γ h
      · rw [ite_eq_right h, ite_eq_right h]
    simp_rw [ht]
    let : DecidablePred (fun ν : K.H1 (A := Bit) D => K.deletionMap p D ν = K.deletionMap p D γ) :=
      fun _ => Classical.propDecidable _
    unfold eventTerm
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hc := K.deletion_fibre_card p D γ
    rw [Fintype.card_subtype] at hc
    exact_mod_cast hc
  change K.classSum D (fun ν => eventTerm (K.deletionMap p D ν = K.deletionMap p D γ)
    (K.classProbability z D ν)) = _ at hpush
  rw [hconst] at hpush
  apply (eq_div_iff (by exact_mod_cast (K.deletionDegree_pos p D).ne')).mpr
  simpa only [mul_comm] using hpush

end FactorGraphDebate.Graph
