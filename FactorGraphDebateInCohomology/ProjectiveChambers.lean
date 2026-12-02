module

public import FactorGraphDebateInCohomology.AlgebraicChambers

/-! # Positive rescaling of original tables preserves game chambers -/

@[expose] public section

namespace FactorGraphDebate.FactorModel

variable {V E : Type*} [Fintype V] [Fintype E] (M : FactorModel V E)

theorem rescale_transcriptOdds (a : V → ℝ) (b : E → ℝ)
    (ha : ∀ v, 0 < a v) (hb : ∀ e, 0 < b e) (S : M.Transcript) :
    (M.rescale a b ha hb).transcriptOdds S = M.transcriptOdds S := by
  let : Fintype (M.VisibleEdge S) := M.instFintypeVisibleEdge S
  change ((M.restrict S).rescale (fun v => a v.val) (fun e => b e.val)
    (fun v => ha v.val) (fun e => hb e.val)).odds = (M.restrict S).odds
  exact (M.restrict S).rescale_odds _ _ _ _

def scaleTables (_M : FactorModel V E) (a : V → ℝ) (b : E → ℝ) (θ : TableIndex V E → ℝ) :
    TableIndex V E → ℝ
  | .inl (v, i) => a v * θ (.inl (v, i))
  | .inr (e, i, j) => b e * θ (.inr (e, i, j))

theorem scaleTables_pos (a : V → ℝ) (b : E → ℝ) (θ : TableIndex V E → ℝ)
    (ha : ∀ v, 0 < a v) (hb : ∀ e, 0 < b e) (hθ : ∀ k, 0 < θ k) :
    ∀ k, 0 < M.scaleTables a b θ k := by
  intro k
  rcases k with ⟨v, i⟩ | ⟨e, i, j⟩
  · exact mul_pos (ha v) (hθ _)
  · exact mul_pos (hb e) (hθ _)

variable [DecidableEq V]

/-- Every cell is invariant under independently scaling each positive unary
or pair table by a positive scalar. -/
theorem scaleTables_mem_chamber (pattern : M.ChamberPattern)
    (a : V → ℝ) (b : E → ℝ) (ha : ∀ v, 0 < a v) (hb : ∀ e, 0 < b e)
    (θ : TableIndex V E → ℝ) (hθ : θ ∈ M.chamber pattern) :
    M.scaleTables a b θ ∈ M.chamber pattern := by
  change (∀ k, 0 < θ k) ∧ ∀ S T,
    (MvPolynomial.eval θ (M.comparisonPolynomial S T) ≤ 0 ↔ pattern (S, T) = true) at hθ
  refine ⟨M.scaleTables_pos a b θ ha hb hθ.1, ?_⟩
  intro S T
  have hp := M.scaleTables_pos a b θ ha hb hθ.1
  rw [← M.transcriptOdds_le_iff_polynomial _ hp]
  change ((M.withTables θ hθ.1).rescale a b ha hb).transcriptOdds S ≤
    ((M.withTables θ hθ.1).rescale a b ha hb).transcriptOdds T ↔ pattern (S, T) = true
  rw [(M.withTables θ hθ.1).rescale_transcriptOdds a b ha hb S,
    (M.withTables θ hθ.1).rescale_transcriptOdds a b ha hb T,
    M.transcriptOdds_le_iff_polynomial]
  exact hθ.2 S T

end FactorGraphDebate.FactorModel
