module

public import FactorGraphDebateInCohomology.DecisionEquivalences
public import FactorGraphDebateInCohomology.FiniteChoice

/-! # Complete attaining lists and one attaining move have different oracle interfaces -/

@[expose] public section

namespace FactorGraphDebate.Effective

def Attains (turn : Bool) (n : ℕ) (v : ℕ → ℝ) (j : ℕ) : Prop :=
  j < n ∧ ∀ i < n, Dominates turn (v j) (v i)

structure AttainingListOracle where
  query : Bool → ℕ → (ℕ → ℕ → RawQ) → List ℕ
  correct : ∀ turn n q v, (∀ i, Names (q i) (v i)) →
    ∀ j, j ∈ query turn n q ↔ Attains turn n v j

structure AttainingMoveOracle where
  query : Bool → ℕ → (ℕ → ℕ → RawQ) → ℕ
  correct : ∀ turn n q v, (∀ i, Names (q i) (v i)) → 0 < n →
    Attains turn n v (query turn n q)

theorem attains_iff_eq_of_attains (turn : Bool) (n : ℕ) (v : ℕ → ℝ)
    (k : ℕ) (hk : Attains turn n v k) (j : ℕ) :
    Attains turn n v j ↔ j < n ∧ v j = v k := by
  constructor
  · rintro ⟨hj, h⟩
    refine ⟨hj, ?_⟩
    have ha := h k hk.1
    have hb := hk.2 j hj
    cases turn
    · exact le_antisymm ha hb
    · exact le_antisymm hb ha
  · rintro ⟨hj, he⟩
    exact ⟨hj, fun i hi => by rw [he]; exact hk.2 i hi⟩

def WeakCompareOracle.toAttainingMove (w : WeakCompareOracle) : AttainingMoveOracle where
  query turn n q := pickIndex (namedComparison w q) turn (List.range n)
  correct turn n q v hq hn := by
    obtain ⟨hk, hall⟩ := weakCompare_selects_attaining w q v hq turn (List.range n)
      (by simpa using hn.ne')
    exact ⟨List.mem_range.mp hk, fun i hi => hall i (List.mem_range.mpr hi)⟩

def AttainingMoveOracle.toWeakCompare (a : AttainingMoveOracle) : WeakCompareOracle where
  query q := decide (a.query true 2 (fun i => if i = 0 then fun _ => RawQ.nat 0 else q) = 0)
  correct q x hq := by
    let names : ℕ → ℕ → RawQ := fun i => if i = 0 then fun _ => RawQ.nat 0 else q
    let values : ℕ → ℝ := fun i => if i = 0 then 0 else x
    have hn : ∀ i, Names (names i) (values i) := by
      intro i
      by_cases hi : i = 0
      · simpa [names, values, hi] using Names.constant (RawQ.nat 0)
      · simpa [names, values, hi] using hq
    have hc := a.correct true 2 names values hn (by decide)
    change if decide (a.query true 2 names = 0) then x ≤ 0 else 0 ≤ x
    by_cases hk : a.query true 2 names = 0
    · simp only [hk, decide_true, ite_true]
      have hh := hc.2 1 (by decide)
      simpa [Dominates, values, hk] using hh
    · have hk' : a.query true 2 names = 1 := by have := hc.1; omega
      simp only [hk, decide_false, Bool.false_eq_true, ite_false]
      have hh := hc.2 0 (by decide)
      simpa [Dominates, values, hk'] using hh

def ZeroOracle.toAttainingList (z : ZeroOracle) : AttainingListOracle where
  query turn n q :=
    let k := z.toWeakCompare.toAttainingMove.query turn n q
    (List.range n).filter (fun j => z.query (nameSub (q j) (q k)))
  correct turn n q v hq j := by
    by_cases hn : 0 < n
    · let k := z.toWeakCompare.toAttainingMove.query turn n q
      have hk : Attains turn n v k := z.toWeakCompare.toAttainingMove.correct turn n q v hq hn
      simp only [List.mem_filter, List.mem_range]
      rw [z.correct _ _ ((hq j).sub (hq k)), sub_eq_zero]
      exact (attains_iff_eq_of_attains turn n v k hk j).symm
    · have he : n = 0 := by omega
      subst n
      simp [Attains]

def binaryTwoNames (a : ℕ → Bool) (i : ℕ) : ℕ → RawQ :=
  if i = 0 then fun _ => RawQ.nat 1
  else nameAdd (fun _ => RawQ.nat 1) (binaryApproximation a)

noncomputable def binaryTwoValues (a : ℕ → Bool) (i : ℕ) : ℝ :=
  if i = 0 then 1 else 1 + binaryReal a

theorem binaryTwoNames_correct (a : ℕ → Bool) (i : ℕ) :
    Names (binaryTwoNames a i) (binaryTwoValues a i) := by
  by_cases hi : i = 0
  · simpa [binaryTwoNames, binaryTwoValues, hi] using Names.constant (RawQ.nat 1)
  · simpa [binaryTwoNames, binaryTwoValues, hi] using
      (Names.constant (RawQ.nat 1)).add (binaryApproximation_names a)

theorem binaryTwo_attains_iff (a : ℕ → Bool) :
    Attains false 2 (binaryTwoValues a) 1 ↔ ∀ n, a n = false := by
  rw [← binaryReal_zero_iff]
  simp only [Attains, Dominates, Bool.false_eq_true, ite_false, binaryTwoValues,
    show (1 : ℕ) ≠ 0 by decide, ite_true]
  constructor
  · rintro ⟨_, h⟩
    have hh := h 0 (by decide)
    simp only [ite_true] at hh
    exact le_antisymm (by linarith) (binaryReal_nonneg a)
  · intro h
    refine ⟨by decide, ?_⟩
    intro i hi
    rw [h]
    split_ifs <;> norm_num

def AttainingListOracle.toWLPO (a : AttainingListOracle) : WLPOOracle where
  query stream := decide (1 ∈ a.query false 2 (binaryTwoNames stream))
  correct stream := by
    rw [decide_eq_true_eq, a.correct _ _ _ _ (binaryTwoNames_correct stream)]
    exact binaryTwo_attains_iff stream

theorem attaining_list_oracle_iff_WLPO : Nonempty AttainingListOracle ↔ Nonempty WLPOOracle :=
  ⟨fun ⟨a⟩ => ⟨a.toWLPO⟩, fun ⟨w⟩ => ⟨w.toZero.toAttainingList⟩⟩

theorem attaining_move_oracle_iff_LLPO : Nonempty AttainingMoveOracle ↔ Nonempty LLPOOracle :=
  ⟨fun ⟨a⟩ => ⟨a.toWeakCompare.toLLPO⟩, fun ⟨l⟩ => ⟨l.toWeakCompare.toAttainingMove⟩⟩

end FactorGraphDebate.Effective
