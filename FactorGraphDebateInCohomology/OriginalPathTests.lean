module

public import FactorGraphDebateInCohomology.ModelBalance
public import FactorGraphDebateInCohomology.ActivePathWitness

/-! # The weak and strict path tests for arbitrary positive original tables -/

@[expose] public section

namespace FactorGraphDebate

namespace Graph

variable {V E C : Type*} [Fintype V] [Fintype E] (K : Graph V E)

open Classical in
theorem active_balanced_strict_iff (z : E → ℝ) (hz : ∀ e, 0 < z e)
    (g t : V) (hgt : g ≠ t) (i : Bit) (hi : K.HasActiveLift z g t i)
    (tag : E → Finset C) (S T : Finset C) (hST : S ⊆ T) :
    spin i * Real.log (K.pinOdds (neutralize (fun e => tag e ⊆ S) z) g t) <
        spin i * Real.log (K.pinOdds (neutralize (fun e => tag e ⊆ T) z) g t) ↔
      K.NewActivePath z tag g t S T := by
  classical
  rw [K.masked_logOdds_eq_active_tagged z hz tag S g t hgt,
    K.masked_logOdds_eq_active_tagged z hz tag T g t hgt]
  exact ((K.activePathGraph z g t).balanced_tagged_strict_iff _ g t hgt i hi _
    (K.activeStrength_pos z hz g t) _ S T hST).trans
    (K.newActivePath_iff_reduced z tag g t S T).symm

open Classical in
theorem path_sign_pos_of_no_opposite (z : E → ℝ) (hz : ∀ e, 0 < z e)
    (g t : V) (i : Bit)
    (hb : K.pathSignCertificate (fun e => Path.edgeBias (z e)) g t (-spin i) = 0)
    (p : K.EdgeWalk g t) (hp : p.IsPath) (ha : ∀ e ∈ p.edges, z e ≠ 1) :
    0 < spin i * ∏ e ∈ p.edges.toFinset, Path.edgeBias (z e) := by
  classical
  have hnonneg := (K.pathSignCertificate_zero_iff _ g t (-spin i)).mp hb p hp
  have hnz : spin i * (∏ e ∈ p.edges.toFinset, Path.edgeBias (z e)) ≠ 0 :=
    mul_ne_zero (spin_ne_zero i) (Finset.prod_ne_zero_iff.mpr
      (fun e he => (edgeBias_ne_zero_iff _ (hz e)).mpr (ha e (List.mem_toFinset.mp he))))
  apply lt_of_le_of_ne _ hnz.symm
  nlinarith only [hnonneg]

end Graph

namespace FactorModel

variable {V E : Type*} [Fintype V] [Fintype E] (M : FactorModel V E)

noncomputable def pathCertificate (i : Bit) : ℝ :=
  M.comparisonGraph.pathSignCertificate (fun e => Path.edgeBias (M.comparisonWeight e))
    none (some M.target) (spin i)

theorem preferred_lift_of_path_test (i : Bit) (hb : M.pathCertificate (i + 1) = 0) :
    M.HasPreferredLift i := by
  apply M.comparisonGraph.active_lift_of_no_opposite_path M.comparisonWeight
    M.comparisonWeight_pos none (some M.target) (by simp) i
  simpa only [pathCertificate, spin_add, spin_one, mul_neg_one] using hb

open Classical in
/-- A zero opposite-sign certificate certifies the weak reveal direction
without requiring a separate discrete active-edge or balance test. -/
theorem path_test_direction (i : Bit) (hb : M.pathCertificate (i + 1) = 0)
    (S T : M.Transcript) (hST : S.val ⊆ T.val) :
    0 ≤ spin i * M.transcriptLogOdds S ∧
      spin i * M.transcriptLogOdds S ≤ spin i * M.transcriptLogOdds T :=
  M.balanced_revelation_direction i (M.preferred_lift_of_path_test i hb) S T hST

open Classical in
/-- A strict increase is exactly a later visible path with positive requested
sign and at least one comparison whose tag was not visible before. -/
theorem path_test_strict_iff (i : Bit) (hb : M.pathCertificate (i + 1) = 0)
    (S T : M.Transcript) (hST : S.val ⊆ T.val) :
    spin i * M.transcriptLogOdds S < spin i * M.transcriptLogOdds T ↔
      ∃ p : M.comparisonGraph.EdgeWalk none (some M.target), p.IsPath ∧
        (∀ e ∈ p.edges, M.comparisonTag e ⊆ T.val) ∧
        (0 < spin i * ∏ e ∈ p.edges.toFinset, Path.edgeBias (M.comparisonWeight e)) ∧
        ∃ e ∈ p.edges, ¬M.comparisonTag e ⊆ S.val := by
  classical
  have hi := M.preferred_lift_of_path_test i hb
  have hraw (U : M.Transcript) : M.transcriptLogOdds U =
      Real.log (M.comparisonGraph.pinOdds
        (Graph.neutralize (fun e => M.comparisonTag e ⊆ U.val) M.comparisonWeight)
        none (some M.target)) := by
    change Real.log (M.transcriptOdds U) = _
    rw [M.transcriptOdds_eq_masked_comparisons U]
  rw [hraw S, hraw T, M.comparisonGraph.active_balanced_strict_iff M.comparisonWeight
    M.comparisonWeight_pos none (some M.target) (by simp) i hi M.comparisonTag S.val T.val hST]
  constructor
  · rintro ⟨p, hp, hactive, hnew⟩
    refine ⟨p, hp, fun e he => (hactive e he).2, ?_, hnew⟩
    have hcert : M.comparisonGraph.pathSignCertificate
        (fun e => Path.edgeBias (M.comparisonWeight e)) none (some M.target) (-spin i) = 0 := by
      simpa only [pathCertificate, spin_add, spin_one, mul_neg_one] using hb
    have hsign := M.comparisonGraph.path_sign_pos_of_no_opposite M.comparisonWeight
      M.comparisonWeight_pos none (some M.target) i hcert p hp (fun e he => (hactive e he).1)
    have hfin : @List.toFinset (ComparisonEdge V E) (Classical.decEq _) p.edges =
        p.edges.toFinset := by ext e; simp only [List.mem_toFinset]
    rw [hfin] at hsign
    exact hsign
  · rintro ⟨p, hp, hvisible, hsign, hnew⟩
    refine ⟨p, hp, ?_, hnew⟩
    intro e he
    refine ⟨?_, hvisible e he⟩
    intro hunit
    have hzero : (∏ f ∈ p.edges.toFinset, Path.edgeBias (M.comparisonWeight f)) = 0 :=
      Finset.prod_eq_zero (List.mem_toFinset.mpr he) (by rw [hunit]; norm_num [Path.edgeBias])
    rw [hzero, mul_zero] at hsign
    exact lt_irrefl _ hsign

end FactorModel
end FactorGraphDebate
