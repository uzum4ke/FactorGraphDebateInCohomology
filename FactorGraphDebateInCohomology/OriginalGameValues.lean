module

public import FactorGraphDebateInCohomology.ValuePrograms
public import FactorGraphDebateInCohomology.ExpandedRevelationGame
public import FactorGraphDebateInCohomology.RationalPolicies

/-! # A single effective value realizer, original-table names, and approximate policies -/

@[expose] public section

namespace FactorGraphDebate.Effective

open Filter Topology

/-- One partial oracle program works for every finite game, circuit and precision. -/
theorem finite_game_value_realizer :
    ∃ F : Baire → ApproximationRequest → Part RawQ, OraclePartrec F ∧
    ∀ (p : Baire) (θ : ℕ → ℝ), TableNames p θ → (∀ i, 0 < θ i) →
      ∀ (G : PolynomialGameCode), ValidPolynomialGame G → ∀ (P : RankProgram) (m : ℕ),
        (F p ((G, P), m)).Dom ∧ ∀ q ∈ F p ((G, P), m),
          |q.real - programValue (leafValue G θ) P| ≤ epsilon m := by
  refine ⟨valueApproximation, valueApproximation_partrec, ?_⟩
  intro p θ hp hθ G hG P m
  exact ⟨valueApproximation_total hp hθ G hG P m,
    fun q hq => valueApproximation_error hp hθ G hG P m q hq⟩

noncomputable def valueName {p : Baire} {θ : ℕ → ℝ} (hp : TableNames p θ)
    (hθ : ∀ i, 0 < θ i) (G : PolynomialGameCode) (hG : ValidPolynomialGame G)
    (P : RankProgram) (m : ℕ) : RawQ :=
  (valueApproximation p ((G, P), m)).get (valueApproximation_total hp hθ G hG P m)

theorem valueName_names {p : Baire} {θ : ℕ → ℝ} (hp : TableNames p θ)
    (hθ : ∀ i, 0 < θ i) (G : PolynomialGameCode) (hG : ValidPolynomialGame G)
    (P : RankProgram) : Names (valueName hp hθ G hG P) (programValue (leafValue G θ) P) := by
  intro m
  exact valueApproximation_error hp hθ G hG P m _ (Part.get_mem _)

open RevelationGame

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (M : FactorModel V E) {N : ℕ}

noncomputable def tableGameCode (ι : TableIndex V E → ℕ) (e : M.Transcript ≃ Fin N) : PolynomialGameCode :=
  (List.ofFn (fun i => originalPayoffCode M ι (e.symm i)), true, [[(0, 0)]])

theorem tableGameCode_valid (ι : TableIndex V E → ℕ) (e : M.Transcript ≃ Fin N) :
    ValidPolynomialGame (tableGameCode M ι e) := by
  have hN : 0 < N := Nat.zero_lt_of_lt (e (initial M.target)).isLt
  refine ⟨by simpa [tableGameCode] using hN.ne', by simp [tableGameCode], ?_⟩
  intro c hc
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
  exact ⟨originalPartitionCode_nonempty M ι _ 0, originalPartitionCode_nonempty M ι _ 1⟩

theorem tableGameCode_leaf (ι : TableIndex V E → ℕ) (e : M.Transcript ≃ Fin N)
    (T : M.Transcript) : leafCode (tableGameCode M ι e) (e T).val = originalPayoffCode M ι T := by
  unfold leafCode tableGameCode
  simp only [List.length_ofFn, Nat.mod_eq_of_lt (e T).isLt]
  rw [List.getElem?_eq_getElem (by simpa using (e T).isLt)]
  simp

theorem originalGameProgram_value (ι : TableIndex V E → ℕ) (e : M.Transcript ≃ Fin N)
    (θ : ℕ → ℝ) (hθ : ∀ i, 0 < θ i) (n : ℕ) (turn : Bool) (S : M.Transcript) :
    programValue (leafValue (tableGameCode M ι e) θ)
      (gameTerm M.target (fun T => (e T).val) n turn S).program =
    value M.target (M.withTables (θ ∘ ι) (fun a => hθ (ι a))).transcriptOdds n turn S := by
  rw [gameProgram_correct]
  congr 1
  funext T
  rw [leafValue, tableGameCode_leaf, originalPayoffCode_eval]

theorem original_game_value_names (ι : TableIndex V E → ℕ) (e : M.Transcript ≃ Fin N)
    {p : Baire} {θ : ℕ → ℝ} (hp : TableNames p θ) (hθ : ∀ i, 0 < θ i)
    (n : ℕ) (turn : Bool) (S : M.Transcript) :
    Names (valueName hp hθ (tableGameCode M ι e) (tableGameCode_valid M ι e)
      (gameTerm M.target (fun T => (e T).val) n turn S).program)
      (value M.target (M.withTables (θ ∘ ι) (fun a => hθ (ι a))).transcriptOdds n turn S) := by
  rw [← originalGameProgram_value M ι e θ hθ n turn S]
  exact valueName_names hp hθ _ _ _

theorem original_game_approximate_policies (ι : TableIndex V E → ℕ) (e : M.Transcript ≃ Fin N)
    {p : Baire} {θ : ℕ → ℝ} (hp : TableNames p θ) (hθ : ∀ i, 0 < θ i)
    (vertices : List V) (hvertices : ∀ v, v ∈ vertices) (h : ℕ) (ε : ℝ) (hε : 0 < ε)
    (turn : Bool) (S : M.Transcript) :
    let f := (M.withTables (θ ∘ ι) (fun a => hθ (ι a))).transcriptOdds
    ∃ q : ℕ → Bool → M.Transcript → ℕ → RawQ,
      PolicyLegal M.target (rationalPolicy M.target vertices q) ∧
      value M.target f (2 * h) turn S - ε <
        responseValue M.target f (rationalPolicy M.target vertices q) true (2 * h) turn S ∧
      responseValue M.target f (rationalPolicy M.target vertices q) false (2 * h) turn S <
        value M.target f (2 * h) turn S + ε := by
  dsimp only
  have hδ : 0 < ε / (4 * h + 2 : ℝ) := by positivity
  have he : ∀ᶠ m in atTop, epsilon m < ε / (4 * h + 2) :=
    epsilon_tendsto (Iio_mem_nhds hδ)
  obtain ⟨m, hm⟩ := he.exists
  let q : ℕ → Bool → M.Transcript → ℕ → RawQ := fun n turn S j =>
    valueName hp hθ (tableGameCode M ι e) (tableGameCode_valid M ι e)
      (gameTerm M.target (fun T => (e T).val) n (!turn)
        (reveal M.target S ((orderedMoves M.target vertices S)[j]?.getD M.target))).program m
  refine ⟨q, rational_epsilon_optimal M.target vertices hvertices _ q h ε hε ?_ turn S⟩
  intro n b T j hj
  exact ((original_game_value_names M ι e hp hθ n (!b)
    (reveal M.target T ((orderedMoves M.target vertices T)[j]?.getD M.target))) m).trans hm.le

end FactorGraphDebate.Effective
