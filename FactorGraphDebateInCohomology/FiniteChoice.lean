module

public import FactorGraphDebateInCohomology.DecisionOracles
public import FactorGraphDebateInCohomology.FiniteRankAlgorithms

/-! # Finite tournaments, one attaining move, and rational approximate choices -/

@[expose] public section

namespace FactorGraphDebate.Effective

def chooseBy (cmp : ℕ → ℕ → Bool) (turn : Bool) (a b : ℕ) : ℕ :=
  bif cmp a b then (bif turn then b else a) else (bif turn then a else b)

def pickIndex (cmp : ℕ → ℕ → Bool) (turn : Bool) : List ℕ → ℕ
  | [] => 0
  | a :: l => l.foldl (chooseBy cmp turn) a

def Dominates (turn : Bool) (x y : ℝ) : Prop := if turn then y ≤ x else x ≤ y

theorem dominates_refl (turn : Bool) (x : ℝ) : Dominates turn x x := by cases turn <;> exact le_rfl

theorem dominates_trans (turn : Bool) {x y z : ℝ}
    (hxy : Dominates turn x y) (hyz : Dominates turn y z) : Dominates turn x z := by
  cases turn
  · exact le_trans hxy hyz
  · exact le_trans hyz hxy

theorem chooseBy_mem (cmp : ℕ → ℕ → Bool) (turn : Bool) (a b : ℕ) :
    chooseBy cmp turn a b = a ∨ chooseBy cmp turn a b = b := by
  unfold chooseBy
  cases cmp a b <;> cases turn <;> simp

theorem chooseBy_dominates (cmp : ℕ → ℕ → Bool) (v : ℕ → ℝ)
    (hcmp : ∀ i j, if cmp i j then v i ≤ v j else v j ≤ v i)
    (turn : Bool) (a b : ℕ) :
    Dominates turn (v (chooseBy cmp turn a b)) (v a) ∧
      Dominates turn (v (chooseBy cmp turn a b)) (v b) := by
  have hh := hcmp a b
  unfold chooseBy Dominates
  cases he : cmp a b <;> cases turn <;> simp_all

theorem foldWinner_correct (cmp : ℕ → ℕ → Bool) (v : ℕ → ℝ)
    (hcmp : ∀ i j, if cmp i j then v i ≤ v j else v j ≤ v i)
    (turn : Bool) (l : List ℕ) (a : ℕ) :
    l.foldl (chooseBy cmp turn) a ∈ a :: l ∧
    ∀ j ∈ a :: l, Dominates turn (v (l.foldl (chooseBy cmp turn) a)) (v j) := by
  induction l generalizing a with
  | nil =>
    refine ⟨by simp, ?_⟩
    intro j hj
    have he : j = a := by simpa using hj
    subst j
    exact dominates_refl turn (v a)
  | cons b l ih =>
    obtain ⟨hm, hd⟩ := ih (chooseBy cmp turn a b)
    have hc := chooseBy_mem cmp turn a b
    have hb := chooseBy_dominates cmp v hcmp turn a b
    constructor
    · simp only [List.foldl_cons]
      rcases List.mem_cons.mp hm with hm | hm
      · simp only [List.mem_cons]
        rcases hc with hc | hc
        · exact Or.inl (hm.trans hc)
        · exact Or.inr (Or.inl (hm.trans hc))
      · simp [hm]
    · intro j hj
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hj with rfl | hj
      · exact dominates_trans turn (hd _ (by simp)) hb.1
      · rcases List.mem_cons.mp hj with rfl | hj
        · exact dominates_trans turn (hd _ (by simp)) hb.2
        · exact hd _ (by simp [hj])

theorem pickIndex_correct (cmp : ℕ → ℕ → Bool) (v : ℕ → ℝ)
    (hcmp : ∀ i j, if cmp i j then v i ≤ v j else v j ≤ v i)
    (turn : Bool) (l : List ℕ) (hl : l ≠ []) :
    pickIndex cmp turn l ∈ l ∧
      ∀ j ∈ l, Dominates turn (v (pickIndex cmp turn l)) (v j) := by
  cases l with
  | nil => contradiction
  | cons a l => exact foldWinner_correct cmp v hcmp turn l a

def namedComparison (w : WeakCompareOracle) (q : ℕ → ℕ → RawQ) (i j : ℕ) : Bool :=
  w.query (nameSub (q i) (q j))

theorem namedComparison_correct (w : WeakCompareOracle) (q : ℕ → ℕ → RawQ)
    (v : ℕ → ℝ) (hq : ∀ i, Names (q i) (v i)) (i j : ℕ) :
    if namedComparison w q i j then v i ≤ v j else v j ≤ v i := by
  have hh := w.correct _ _ ((hq i).sub (hq j))
  unfold namedComparison
  split_ifs with h
  · simp only [h, ite_true] at hh
    linarith
  · simp only [h, Bool.false_eq_true, ite_false] at hh
    linarith

theorem weakCompare_selects_attaining (w : WeakCompareOracle) (q : ℕ → ℕ → RawQ)
    (v : ℕ → ℝ) (hq : ∀ i, Names (q i) (v i)) (turn : Bool) (l : List ℕ) (hl : l ≠ []) :
    pickIndex (namedComparison w q) turn l ∈ l ∧
    ∀ j ∈ l, Dominates turn (v (pickIndex (namedComparison w q) turn l)) (v j) :=
  pickIndex_correct _ v (namedComparison_correct w q v hq) turn l hl

def zeroMoveList (z : ZeroOracle) (q node : ℕ → ℕ → RawQ)
    (l : List ℕ) : List ℕ :=
  l.filter (fun j => z.query (nameSub (q j) (node j)))

theorem zeroMoveList_correct (z : ZeroOracle) (q node : ℕ → ℕ → RawQ)
    (v root : ℕ → ℝ) (hq : ∀ j, Names (q j) (v j))
    (hn : ∀ j, Names (node j) (root j)) (l : List ℕ) (j : ℕ) :
    j ∈ zeroMoveList z q node l ↔ j ∈ l ∧ v j = root j := by
  simp only [zeroMoveList, List.mem_filter]
  rw [z.correct _ _ ((hq j).sub (hn j)), sub_eq_zero]

def rationalComparison (q : ℕ → RawQ) (i j : ℕ) : Bool := decide ((q i).le (q j))

theorem rationalComparison_correct (q : ℕ → RawQ) (i j : ℕ) :
    if rationalComparison q i j then (q i).real ≤ (q j).real
      else (q j).real ≤ (q i).real := by
  unfold rationalComparison
  split_ifs with h
  · exact (RawQ.le_iff _ _).mp (of_decide_eq_true h)
  · exact le_of_not_ge (fun hh => h (decide_eq_true ((RawQ.le_iff _ _).mpr hh)))

theorem approximate_choice (q : ℕ → RawQ) (v : ℕ → ℝ) (δ : ℝ) (turn : Bool)
    (l : List ℕ) (hl : l ≠ []) (herr : ∀ j ∈ l, |(q j).real - v j| ≤ δ) :
    let k := pickIndex (rationalComparison q) turn l
    k ∈ l ∧ ∀ j ∈ l, if turn then v j ≤ v k + 2 * δ else v k ≤ v j + 2 * δ := by
  obtain ⟨hk, hq⟩ := pickIndex_correct _ (fun i => (q i).real)
    (rationalComparison_correct q) turn l hl
  refine ⟨hk, ?_⟩
  intro j hj
  have he := abs_le.mp (herr j hj)
  have hek := abs_le.mp (herr _ hk)
  have hh := hq j hj
  cases turn <;> simp only [Dominates, Bool.false_eq_true, Bool.true_eq, ite_true, ite_false] at * <;>
    linarith

theorem rationalPick_primrec : Primrec
    (fun a : (List RawQ × Bool) × List ℕ =>
      pickIndex (rationalComparison (fun i => a.1.1[i]?.getD (RawQ.nat 0))) a.1.2 a.2) := by
  have hh : Primrec (fun a : (List RawQ × Bool) × List ℕ =>
      a.2.tail.foldl
        (chooseBy (rationalComparison (fun i => a.1.1[i]?.getD (RawQ.nat 0))) a.1.2)
        (a.2.headD 0)) := by
    apply Primrec.list_foldl (h := fun (a : (List RawQ × Bool) × List ℕ) b =>
      chooseBy (rationalComparison (fun i => a.1.1[i]?.getD (RawQ.nat 0))) a.1.2 b.1 b.2)
    · fun_prop
    · fun_prop
    · apply Primrec₂.mk
      unfold chooseBy rationalComparison
      apply Primrec.cond
      · apply RawQ.primrec_le.decide.comp <;> fun_prop
      · fun_prop
      · fun_prop
  exact hh.of_eq (fun a => by cases a.2 <;> rfl)

end FactorGraphDebate.Effective
