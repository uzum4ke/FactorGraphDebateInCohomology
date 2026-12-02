module

public import FactorGraphDebateInCohomology.TablePolynomials
public import FactorGraphDebateInCohomology.Semialgebraic
public import FactorGraphDebateInCohomology.GameOrderPattern

/-! # Semialgebraic chambers of the revelation game -/

@[expose] public section

namespace FactorGraphDebate.FactorModel

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (M : FactorModel V E)

abbrev ChamberPattern := M.Transcript × M.Transcript → Bool

def chamber (b : M.ChamberPattern) : Set (TableIndex V E → ℝ) :=
  {θ | (∀ a, 0 < θ a) ∧ ∀ S T,
    (MvPolynomial.eval θ (M.comparisonPolynomial S T) ≤ 0 ↔ b (S, T) = true)}

/-- Each joint sign cell is a finite Boolean combination of polynomial inequalities. -/
theorem chamber_semialgebraic (b : M.ChamberPattern) : IsSemialgebraic (M.chamber b) := by
  classical
  have hi (p : M.Transcript × M.Transcript) : IsSemialgebraic
      {θ | MvPolynomial.eval θ (M.comparisonPolynomial p.1 p.2) ≤ 0 ↔ b p = true} := by
    cases hb : b p
    · simpa only [hb, Bool.false_eq_true, iff_false, Set.compl_setOf] using
        (IsSemialgebraic.le (M.comparisonPolynomial p.1 p.2)).compl
    · simpa [hb] using IsSemialgebraic.le (M.comparisonPolynomial p.1 p.2)
  have h := IsSemialgebraic.positive_orthant.inter
    (IsSemialgebraic.forall_finite _ hi)
  have he : M.chamber b = {θ : TableIndex V E → ℝ | ∀ a, 0 < θ a} ∩
      {θ | ∀ p : M.Transcript × M.Transcript,
        MvPolynomial.eval θ (M.comparisonPolynomial p.1 p.2) ≤ 0 ↔ b p = true} := by
    ext θ
    simp only [chamber, Set.mem_setOf_eq, Set.mem_inter_iff, Prod.forall]
  rw [he]
  exact h

/-- The finitely indexed cells cover the whole positive parameter space. -/
theorem exists_chamber (θ : TableIndex V E → ℝ) (hθ : ∀ a, 0 < θ a) :
    ∃ b : M.ChamberPattern, θ ∈ M.chamber b := by
  classical
  exact ⟨fun p => decide (MvPolynomial.eval θ (M.comparisonPolynomial p.1 p.2) ≤ 0),
    hθ, by simp⟩

theorem chamber_payoff_order (b : M.ChamberPattern) (θ ψ : TableIndex V E → ℝ)
    (hθ : θ ∈ M.chamber b) (hψ : ψ ∈ M.chamber b) (S T : M.Transcript) :
    (M.withTables θ hθ.1).transcriptOdds S ≤ (M.withTables θ hθ.1).transcriptOdds T ↔
      (M.withTables ψ hψ.1).transcriptOdds S ≤ (M.withTables ψ hψ.1).transcriptOdds T := by
  rw [M.transcriptOdds_le_iff_polynomial, M.transcriptOdds_le_iff_polynomial]
  exact (hθ.2 S T).trans (hψ.2 S T).symm

/-- Every optimal move and every tie is unchanged within a chamber, at every node. -/
theorem chamber_optimalMoves (b : M.ChamberPattern) (θ ψ : TableIndex V E → ℝ)
    (hθ : θ ∈ M.chamber b) (hψ : ψ ∈ M.chamber b)
    (n : ℕ) (turn : Bool) (S : M.Transcript) :
    RevelationGame.optimalMoves M.target (M.withTables θ hθ.1).transcriptOdds n turn S =
      RevelationGame.optimalMoves M.target (M.withTables ψ hψ.1).transcriptOdds n turn S := by
  classical
  exact RevelationGame.optimalMoves_eq_of_order M.target _ _
    (M.chamber_payoff_order b θ ψ hθ hψ) n turn S

/-- On each nonempty chamber one fixed terminal transcript gives the root
value, hence that value is a rational function in the original table entries. -/
theorem chamber_value_rational (b : M.ChamberPattern) (hb : (M.chamber b).Nonempty)
    (n : ℕ) (turn : Bool) (S : M.Transcript) :
    ∃ T : M.Transcript, S.val ⊆ T.val ∧
      ∀ θ (hθ : θ ∈ M.chamber b),
        RevelationGame.value M.target (M.withTables θ hθ.1).transcriptOdds n turn S =
          MvPolynomial.eval θ (M.partitionPolynomial T 0) /
            MvPolynomial.eval θ (M.partitionPolynomial T 1) := by
  classical
  obtain ⟨ψ, hψ⟩ := hb
  obtain ⟨T, hST, hval⟩ := RevelationGame.value_attained M.target
    (M.withTables ψ hψ.1).transcriptOdds n turn S
  refine ⟨T, hST, ?_⟩
  intro θ hθ
  have horder := M.chamber_payoff_order b ψ θ hψ hθ
  have hle := RevelationGame.value_comparison_iff M.target _ _ horder n 0 turn true S T
  have hge := RevelationGame.value_comparison_iff M.target _ _ horder 0 n true turn T S
  have he : RevelationGame.value M.target (M.withTables θ hθ.1).transcriptOdds n turn S =
      (M.withTables θ hθ.1).transcriptOdds T :=
    le_antisymm (hle.mp hval.le) (hge.mp hval.ge)
  rw [he, M.eval_partitionPolynomial θ hθ.1, M.eval_partitionPolynomial θ hθ.1]
  rfl

end FactorGraphDebate.FactorModel
