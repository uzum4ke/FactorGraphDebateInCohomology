module

public import FactorGraphDebateInCohomology.PolynomialMoveProblem
public import FactorGraphDebateInCohomology.BinarySeriesPrograms

/-! # Arbitrarily many independent ties in one last-move game -/

@[expose] public section

namespace FactorGraphDebate.Effective

def lowerGame (k : ℕ) : PolynomialGameCode :=
  (defaultPayoff :: (List.range k).map (fun j => ([[j]], [[]])), false,
    (List.range (k + 1)).map (fun j => [(0, j)]))

theorem lowerGame_valid (k : ℕ) : ValidPolynomialGame (lowerGame k) := by
  refine ⟨by simp [lowerGame], by simp [lowerGame], ?_⟩
  intro c hc
  change c ∈ defaultPayoff :: _ at hc
  rcases List.mem_cons.mp hc with hc | hc
  · subst c; simp [defaultPayoff]
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
    simp

theorem programValue_singleton (v : ℕ → ℝ) (j : ℕ) :
    programValue v [(0, j)] = v j := by
  simp [programValue, rankEval, rankStep]

theorem lowerGame_leaf_zero (k : ℕ) (θ : ℕ → ℝ) : leafValue (lowerGame k) θ 0 = 1 := by
  simp [leafValue, payoffValue, leafCode, lowerGame, defaultPayoff, PositivePolynomial.eval]

theorem lowerGame_leaf_succ (k : ℕ) (θ : ℕ → ℝ) (j : ℕ) (hj : j < k) :
    leafValue (lowerGame k) θ (j + 1) = θ j := by
  have hj' : j + 1 < k + 1 := by omega
  simp only [leafValue, payoffValue, leafCode, lowerGame, List.length_cons, List.length_map,
    List.length_range]
  rw [Nat.mod_eq_of_lt (by omega), List.getElem?_cons_succ, List.getElem?_map,
    List.getElem?_range hj]
  simp [PositivePolynomial.eval]

theorem optimalIndex_min_eq (values : List ℝ) (c : ℝ) (hc : c ∈ values)
    (hmin : ∀ x ∈ values, c ≤ x) (j : ℕ) :
    OptimalIndex false values j ↔ j < values.length ∧ values[j]?.getD 0 = c := by
  simp only [OptimalIndex, Bool.false_eq_true, ite_false]
  constructor
  · rintro ⟨hj, hall⟩
    have hm : values[j]?.getD 0 ∈ values := by
      rw [List.getElem?_eq_getElem hj, Option.getD_some]
      exact List.getElem_mem _
    exact ⟨hj, le_antisymm (hall c hc) (hmin _ hm)⟩
  · rintro ⟨hj, he⟩
    exact ⟨hj, fun x hx => by rw [he]; exact hmin x hx⟩

theorem lowerGame_move_iff (p : Baire) (j : ℕ) (hj : j < p 0) :
    j + 1 ∈ exactMoveList (lowerGame (p 0)) (encodedParameter p) ↔
      ∀ n, p (Nat.pair j n + 1) = 0 := by
  let k := p 0
  let G := lowerGame k
  let values := G.2.2.map (programValue (leafValue G (encodedParameter p)))
  have hlength : values.length = k + 1 := by simp [values, G, lowerGame]
  have hj' : j + 1 < values.length := by rw [hlength]; dsimp [k]; omega
  have hvalue : values[j + 1]?.getD 0 = encodedParameter p j := by
    dsimp only [values, G]
    simp only [lowerGame, List.map_map]
    rw [List.getElem?_map, List.getElem?_range (by dsimp [k]; omega)]
    simp only [Option.map_some, Option.getD_some, programValue_singleton]
    exact lowerGame_leaf_succ k _ j hj
  have hdummy : (1 : ℝ) ∈ values := by
    change 1 ∈ List.map _ ((List.range (k + 1)).map _)
    rw [List.map_map]
    apply List.mem_map.mpr
    refine ⟨0, by simp, ?_⟩
    dsimp only [Function.comp_apply]
    rw [programValue_singleton]
    exact lowerGame_leaf_zero k _
  have hmin : ∀ x ∈ values, (1 : ℝ) ≤ x := by
    intro x hx
    change x ∈ List.map _ ((List.range (k + 1)).map _) at hx
    rw [List.map_map] at hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    dsimp only [Function.comp_apply]
    rw [programValue_singleton]
    cases i with
    | zero => rw [lowerGame_leaf_zero]
    | succ i =>
        rw [lowerGame_leaf_succ k _ i (by have := List.mem_range.mp hi; omega)]
        exact encodedParameter_ge_one p i
  change j + 1 ∈ exactMoveList G (encodedParameter p) ↔ _
  simp only [exactMoveList, List.mem_filter, List.mem_range, decide_eq_true_eq]
  have hprograms : j + 1 < G.2.2.length := by simpa only [values, List.length_map] using hj'
  simp only [hprograms, true_and]
  change OptimalIndex false values (j + 1) ↔ _
  rw [optimalIndex_min_eq values 1 hdummy hmin, hvalue]
  simp only [hj', true_and, encodedParameter_eq_one_iff]

def lowerInstance (p : Baire) : Baire :=
  packedInput (Encodable.encode (lowerGame (p 0)))
    (fun a => Encodable.encode (encodedApproximation p a.1 a.2))

@[simp] theorem gameCode_lowerInstance (p : Baire) :
    gameCode (lowerInstance p) = lowerGame (p 0) := by
  simp [gameCode, lowerInstance]

theorem lowerInstance_names (p : Baire) : TableNames (lowerInstance p) (encodedParameter p) := by
  intro i n
  simpa only [readRational, lowerInstance, packedInput_data, Encodable.encodek,
    Option.getD_some] using encodedApproximation_names p i n

theorem lowerInstance_domain (p : Baire) : PolynomialMoveLists.domain (lowerInstance p) := by
  refine ⟨Encodable.encode (exactMoveList (lowerGame (p 0)) (encodedParameter p)),
    encodedParameter p, lowerInstance_names p, encodedParameter_pos p, ?_, ?_⟩
  · rw [gameCode_lowerInstance]; exact lowerGame_valid _
  · rw [gameCode_lowerInstance]

def lowerPost (p : Baire) (answer : ℕ) : ℕ :=
  let moves := (Encodable.decode (α := List ℕ) answer).getD []
  Encodable.encode ((List.range (p 0)).map (fun j => decide (j + 1 ∈ moves)))

theorem lowerPost_correct {p : Baire} (hp : BinaryBatch p) (answer : ℕ)
    (ha : PolynomialMoveLists (lowerInstance p) answer) : LPOStar p (lowerPost p answer) := by
  obtain ⟨θ, hnames, hθ, hG, hr⟩ := ha
  have heq (i : ℕ) : θ i = encodedParameter p i :=
    tendsto_nhds_unique (hnames i).tendsto ((lowerInstance_names p i).tendsto)
  have hθeq : θ = encodedParameter p := funext heq
  rw [hr, gameCode_lowerInstance, hθeq] at *
  let moves := exactMoveList (lowerGame (p 0)) (encodedParameter p)
  let flags := (List.range (p 0)).map (fun j => decide (j + 1 ∈ moves))
  refine ⟨hp, flags, ?_, ?_, ?_⟩
  · simp [lowerPost, flags, moves]
  · simp [flags]
  · intro j hj
    simp only [flags, List.getElem?_map, List.getElem?_range hj, Option.map_some,
      Option.getD_some, decide_eq_true_eq]
    exact lowerGame_move_iff p j hj

end FactorGraphDebate.Effective
