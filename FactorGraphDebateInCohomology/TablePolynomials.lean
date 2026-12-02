module

public import FactorGraphDebateInCohomology.FactorModel
public import Mathlib.Algebra.MvPolynomial.Eval

/-! # Transcript partition functions in the original table entries -/

@[expose] public section

namespace FactorGraphDebate

abbrev TableIndex (V E : Type*) := (V × Bit) ⊕ (E × Bit × Bit)

namespace FactorModel

variable {V E : Type*} [Fintype V] [Fintype E] (M : FactorModel V E)

def withTables (θ : TableIndex V E → ℝ) (hθ : ∀ a, 0 < θ a) : FactorModel V E where
  graph := M.graph
  target := M.target
  unary v i := θ (.inl (v, i))
  pair e i j := θ (.inr (e, i, j))
  unary_pos v i := hθ _
  pair_pos e i j := hθ _

noncomputable def assignmentPolynomial (S : M.Transcript) (s : S.val → Bit) :
    MvPolynomial (TableIndex V E) ℝ := by
  let : Fintype (M.VisibleEdge S) := M.instFintypeVisibleEdge S
  exact (∏ v : S.val, MvPolynomial.X (.inl (v.val, s v))) *
    ∏ e : M.VisibleEdge S, MvPolynomial.X
      (.inr (e.val, s ⟨M.graph.src e.val, e.property.1⟩,
        s ⟨M.graph.dst e.val, e.property.2⟩))

noncomputable def partitionPolynomial (S : M.Transcript) (i : Bit) :
    MvPolynomial (TableIndex V E) ℝ := by
  classical
  let : DecidableEq S.val := Classical.decEq _
  exact ∑ s : S.val → Bit,
    if s ⟨M.target, S.property⟩ = i then M.assignmentPolynomial S s else 0

/-- Evaluation gives exactly the transcript partition sum, without radicals
or any choice of comparison coordinates. -/
theorem eval_partitionPolynomial (θ : TableIndex V E → ℝ) (hθ : ∀ a, 0 < θ a)
    (S : M.Transcript) (i : Bit) :
    MvPolynomial.eval θ (M.partitionPolynomial S i) =
      (M.withTables θ hθ).transcriptPartition S i := by
  classical
  let : DecidableEq S.val := Classical.decEq _
  unfold partitionPolynomial transcriptPartition partition
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : s ⟨M.target, S.property⟩ = i
  · simp only [withTables, restrict, hs, ite_true]
    simp only [assignmentPolynomial, map_mul, map_prod, MvPolynomial.eval_X,
      assignmentWeight, withTables, restrict]
    congr 1
  · simp only [withTables, restrict, hs, ite_false, map_zero]

theorem eval_partitionPolynomial_pos (θ : TableIndex V E → ℝ) (hθ : ∀ a, 0 < θ a)
    (S : M.Transcript) (i : Bit) :
    0 < MvPolynomial.eval θ (M.partitionPolynomial S i) := by
  classical
  let : Fintype ((M.withTables θ hθ).VisibleEdge S) :=
    (M.withTables θ hθ).instFintypeVisibleEdge S
  rw [M.eval_partitionPolynomial θ hθ]
  exact ((M.withTables θ hθ).restrict S).partition_pos i

noncomputable def comparisonPolynomial (S T : M.Transcript) :
    MvPolynomial (TableIndex V E) ℝ :=
  M.partitionPolynomial S 0 * M.partitionPolynomial T 1 -
    M.partitionPolynomial T 0 * M.partitionPolynomial S 1

/-- A single polynomial determines the weak order of two terminal odds. -/
theorem transcriptOdds_le_iff_polynomial (θ : TableIndex V E → ℝ) (hθ : ∀ a, 0 < θ a)
    (S T : M.Transcript) :
    (M.withTables θ hθ).transcriptOdds S ≤ (M.withTables θ hθ).transcriptOdds T ↔
      MvPolynomial.eval θ (M.comparisonPolynomial S T) ≤ 0 := by
  classical
  let : Fintype ((M.withTables θ hθ).VisibleEdge S) :=
    (M.withTables θ hθ).instFintypeVisibleEdge S
  let : Fintype ((M.withTables θ hθ).VisibleEdge T) :=
    (M.withTables θ hθ).instFintypeVisibleEdge T
  rw [comparisonPolynomial, map_sub, map_mul, map_mul]
  simp only [M.eval_partitionPolynomial θ hθ]
  exact (div_le_div_iff₀ (((M.withTables θ hθ).restrict S).partition_pos 1)
    (((M.withTables θ hθ).restrict T).partition_pos 1)).trans sub_nonpos.symm

end FactorModel
end FactorGraphDebate
