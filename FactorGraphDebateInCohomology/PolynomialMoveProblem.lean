module

public import FactorGraphDebateInCohomology.PolynomialComparisons
public import FactorGraphDebateInCohomology.FiniteRankPrograms
public import FactorGraphDebateInCohomology.LPOStar

/-! # Cauchy-named positive polynomial games and the exact move-list problem -/

@[expose] public section

namespace FactorGraphDebate.Effective

abbrev PolynomialGameCode := List PayoffCode × Bool × List RankProgram

def defaultPayoff : PayoffCode := ([[]], [[]])

def gameCode (p : Baire) : PolynomialGameCode :=
  (Encodable.decode (p 0)).getD ([], false, [])

def leafCode (G : PolynomialGameCode) (i : ℕ) : PayoffCode :=
  G.1[i % G.1.length]?.getD defaultPayoff

noncomputable def leafValue (G : PolynomialGameCode) (θ : ℕ → ℝ) (i : ℕ) : ℝ :=
  payoffValue θ (leafCode G i)

def ValidPolynomialGame (G : PolynomialGameCode) : Prop :=
  G.1 ≠ [] ∧ G.2.2 ≠ [] ∧ ∀ c ∈ G.1, c.1 ≠ [] ∧ c.2 ≠ []

noncomputable def exactMoveList (G : PolynomialGameCode) (θ : ℕ → ℝ) : List ℕ := by
  classical
  exact (List.range G.2.2.length).filter
    (fun j => decide (OptimalIndex G.2.1 (G.2.2.map (programValue (leafValue G θ))) j))

def PolynomialMoveLists : DiscreteProblem := fun p r =>
  ∃ θ : ℕ → ℝ, TableNames p θ ∧ (∀ i, 0 < θ i) ∧ ValidPolynomialGame (gameCode p) ∧
    r = Encodable.encode (exactMoveList (gameCode p) θ)

theorem PositivePolynomial.eval_pos (P : PositivePolynomial) (θ : ℕ → ℝ)
    (hP : P ≠ []) (hθ : ∀ i, 0 < θ i) : 0 < P.eval θ := by
  have hm (m : List ℕ) : 0 < (m.map θ).prod := by
    apply List.prod_pos
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact hθ i
  cases P with
  | nil => exact (hP rfl).elim
  | cons m P =>
      have hn := PositivePolynomial.eval_nonneg P θ (fun i => (hθ i).le)
      change 0 < (m.map θ).prod + PositivePolynomial.eval P θ
      exact add_pos_of_pos_of_nonneg (hm m) hn

theorem leafCode_mem (G : PolynomialGameCode) (hG : ValidPolynomialGame G) (i : ℕ) :
    leafCode G i ∈ G.1 := by
  have hn : 0 < G.1.length := List.length_pos_iff.mpr hG.1
  have hi := Nat.mod_lt i hn
  unfold leafCode
  rw [List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem _

theorem leafCode_denominator_pos (G : PolynomialGameCode) (hG : ValidPolynomialGame G)
    (θ : ℕ → ℝ) (hθ : ∀ i, 0 < θ i) (i : ℕ) : 0 < (leafCode G i).2.eval θ :=
  PositivePolynomial.eval_pos _ θ (hG.2.2 _ (leafCode_mem G hG i)).2 hθ

theorem completeMoveList_eq_exact (G : PolynomialGameCode) (θ : ℕ → ℝ)
    (le : ℕ → ℕ → Bool) (hle : ∀ i j, le i j = true ↔ leafValue G θ i ≤ leafValue G θ j) :
    completeMoveList le G.2.1 G.2.2 = exactMoveList G θ := by
  classical
  unfold completeMoveList exactMoveList
  simp only [List.length_map]
  apply List.filter_congr
  intro j hj
  have h := completeMoveList_correct (leafValue G θ) le hle G.2.1 G.2.2 j
  simp only [completeMoveList, List.mem_filter, List.mem_range, List.length_map,
    List.mem_range.mp hj, true_and] at h
  have hh : ((List.map (rankEval le) G.2.2).all (fun r =>
      bif G.2.1 then le r ((G.2.2.map (rankEval le))[j]?.getD 0)
        else le ((G.2.2.map (rankEval le))[j]?.getD 0) r)) = true ↔
      decide (OptimalIndex G.2.1 (G.2.2.map (programValue (leafValue G θ))) j) = true := by
    simpa only [decide_eq_true_eq] using h
  generalize ((List.map (rankEval le) G.2.2).all (fun r =>
      bif G.2.1 then le r ((G.2.2.map (rankEval le))[j]?.getD 0)
        else le ((G.2.2.map (rankEval le))[j]?.getD 0) r)) = b at *
  generalize decide (OptimalIndex G.2.1 (G.2.2.map (programValue (leafValue G θ))) j) = c at *
  cases b <;> cases c <;> simp_all

def comparisonBatch (p : Baire) : Baire :=
  let G := gameCode p
  let n := G.1.length
  packedInput (n * n) (fun a => bitNat
    (comparisonObservation p (leafCode G (a.1 / n)) (leafCode G (a.1 % n)) a.2))

def moveListPost (p : Baire) (answer : ℕ) : ℕ :=
  let G := gameCode p
  let table := (Encodable.decode (α := List Bool) answer).getD []
  Encodable.encode (completeMoveList (finiteOrder G.1.length table) G.2.1 G.2.2)

theorem comparisonBatch_binary (p : Baire) : BinaryBatch (comparisonBatch p) := by
  dsimp only [comparisonBatch]
  exact packedBatch_binary ((gameCode p).1.length * (gameCode p).1.length)
    (fun a : ℕ × ℕ => comparisonObservation p
      (leafCode (gameCode p) (a.1 / (gameCode p).1.length))
      (leafCode (gameCode p) (a.1 % (gameCode p).1.length)) a.2)

theorem comparisonBatch_order {p : Baire} {θ : ℕ → ℝ} (hp : TableNames p θ)
    (hθ : ∀ i, 0 < θ i) (hG : ValidPolynomialGame (gameCode p))
    (answers : List Bool) (ha : ZeroBatchAnswer (comparisonBatch p) answers) (i j : ℕ) :
    finiteOrder (gameCode p).1.length answers i j = true ↔
      leafValue (gameCode p) θ i ≤ leafValue (gameCode p) θ j := by
  let n := (gameCode p).1.length
  have hn : 0 < n := List.length_pos_iff.mpr hG.1
  have hi : i % n < n := Nat.mod_lt i hn
  have hj : j % n < n := Nat.mod_lt j hn
  have hij : (i % n) * n + j % n < n * n := by
    have hh := Nat.mul_le_mul_right n (show i % n + 1 ≤ n by omega)
    nlinarith
  have hdiv : ((i % n) * n + j % n) / n = i % n := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hj, Nat.zero_add]
  have hmod : ((i % n) * n + j % n) % n = j % n := by simp [Nat.mod_eq_of_lt hj]
  have hlen : answers.length = n * n := by simpa only [comparisonBatch, packedInput_zero] using ha.1
  have hspec := ha.2 ((i % n) * n + j % n)
    (by simpa only [comparisonBatch, packedInput_zero] using hij)
  have hdefaults : answers[(i % n) * n + j % n]?.getD true =
      answers[(i % n) * n + j % n]?.getD false := by
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some, Option.getD_some]
  rw [finiteOrder, hdefaults, hspec]
  simp only [comparisonBatch, packedInput_data]
  dsimp only [n] at hdiv hmod ⊢
  simp only [hdiv, hmod]
  have hbit (b : Bool) : bitNat b = 0 ↔ b = false := by cases b <;> decide
  simp only [hbit]
  have hh := comparisonObservation_zero_iff hp (fun i => (hθ i).le)
    (leafCode (gameCode p) i) (leafCode (gameCode p) j)
    (leafCode_denominator_pos (gameCode p) hG θ hθ i)
    (leafCode_denominator_pos (gameCode p) hG θ hθ j)
  simpa only [leafCode, Nat.mod_mod, leafValue] using hh

theorem moveListPost_correct {p : Baire} (hp : PolynomialMoveLists.domain p)
    (answer : ℕ) (ha : LPOStar (comparisonBatch p) answer) :
    PolynomialMoveLists p (moveListPost p answer) := by
  obtain ⟨r, θ, hnames, hθ, hG, hr⟩ := hp
  refine ⟨θ, hnames, hθ, hG, ?_⟩
  dsimp only [moveListPost]
  rw [completeMoveList_eq_exact _ θ _
    (comparisonBatch_order hnames hθ hG _ (LPOStar.answer ha))]

end FactorGraphDebate.Effective
