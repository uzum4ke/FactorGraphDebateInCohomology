module

public import FactorGraphDebateInCohomology.BinarySeries
public import FactorGraphDebateInCohomology.NamedRealArithmetic

/-! # Exact decisions as oracle translations

These structures describe supplied decision oracles, rather than asserting
omniscience from classical logic. The translations inspect rational names.
`LPOOracle` includes a successful finite test in its nonzero answer; `WLPOOracle`
only decides whether all tests fail. This preserves the distinction between
the two interfaces even in the classical ambient metatheory of Lean.
-/

@[expose] public section

namespace FactorGraphDebate.Effective

structure WLPOOracle where
  query : (ℕ → Bool) → Bool
  correct : ∀ a, query a = true ↔ ∀ n, a n = false

structure ZeroOracle where
  query : (ℕ → RawQ) → Bool
  correct : ∀ q x, Names q x → (query q = true ↔ x = 0)

structure LPOOracle where
  query : (ℕ → Bool) → Option ℕ
  zero : ∀ a, query a = none → ∀ n, a n = false
  hit : ∀ a n, query a = some n → a n = true

structure SignOracle where
  /-- `none` means zero, `some true` positive, `some false` negative. -/
  query : (ℕ → RawQ) → Option Bool
  correct : ∀ q x, Names q x →
    match query q with
    | none => x = 0
    | some true => 0 < x
    | some false => x < 0

def signedObservation (q : ℕ → RawQ) (n : ℕ) : Bool :=
  if n % 2 = 0 then positiveObservation (q (n / 2)) (n / 2)
  else negativeObservation (q (n / 2)) (n / 2)

@[simp] theorem signedObservation_even (q : ℕ → RawQ) (n : ℕ) :
    signedObservation q (2 * n) = positiveObservation (q n) n := by
  simp [signedObservation, Nat.mul_comm]

@[simp] theorem signedObservation_odd (q : ℕ → RawQ) (n : ℕ) :
    signedObservation q (2 * n + 1) = negativeObservation (q n) n := by
  have hd : (2 * n + 1) / 2 = n := by omega
  have hm : (2 * n + 1) % 2 ≠ 0 := by omega
  simp only [signedObservation, hm, if_false, hd]

theorem signedObservation_zero_iff {q : ℕ → RawQ} {x : ℝ} (hq : Names q x) :
    (∀ n, signedObservation q n = false) ↔ x = 0 := by
  rw [hq.zero_iff]
  constructor
  · intro h n
    exact ⟨by simpa using h (2 * n), by simpa using h (2 * n + 1)⟩
  · intro h n
    unfold signedObservation
    split_ifs
    · exact (h _).1
    · exact (h _).2

def WLPOOracle.toZero (w : WLPOOracle) : ZeroOracle where
  query q := w.query (signedObservation q)
  correct q x hq := (w.correct _).trans (signedObservation_zero_iff hq)

def ZeroOracle.toWLPO (z : ZeroOracle) : WLPOOracle where
  query a := z.query (binaryApproximation a)
  correct a := (z.correct _ _ (binaryApproximation_names a)).trans (binaryReal_zero_iff a)

def LPOOracle.toSign (l : LPOOracle) : SignOracle where
  query q := (l.query (signedObservation q)).map (fun n => decide (n % 2 = 0))
  correct q x hq := by
    cases he : l.query (signedObservation q) with
    | none =>
      simp only [Option.map_none]
      exact (signedObservation_zero_iff hq).mp (l.zero _ he)
    | some n =>
      have hn := l.hit _ n he
      simp only [Option.map_some]
      by_cases hp : n % 2 = 0
      · simp only [hp, decide_true]
        exact hq.positive_observation_sound _ (by simpa [signedObservation, hp] using hn)
      · simp only [hp, decide_false]
        exact hq.negative_observation_sound _ (by simpa [signedObservation, hp] using hn)

def AtMostOne (a : ℕ → Bool) : Prop :=
  ∀ i j, a i = true → a j = true → i = j

structure LLPOOracle where
  query : (ℕ → Bool) → Bool
  correct : ∀ a, AtMostOne a →
    if query a then (∀ n, a (2 * n) = false) else (∀ n, a (2 * n + 1) = false)

structure WeakCompareOracle where
  /-- The returned Boolean supplies one of the two weak inequalities. -/
  query : (ℕ → RawQ) → Bool
  correct : ∀ q x, Names q x → if query q then x ≤ 0 else 0 ≤ x

def firstHit (a : ℕ → Bool) (n : ℕ) : Bool :=
  a n && !((List.range n).any a)

theorem firstHit_true_iff (a : ℕ → Bool) (n : ℕ) :
    firstHit a n = true ↔ a n = true ∧ ∀ m < n, a m = false := by
  simp [firstHit, List.any_eq_false, List.mem_range]

theorem firstHit_atMostOne (a : ℕ → Bool) : AtMostOne (firstHit a) := by
  intro i j hi hj
  obtain ⟨hi, hi'⟩ := (firstHit_true_iff a i).mp hi
  obtain ⟨hj, hj'⟩ := (firstHit_true_iff a j).mp hj
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · rw [hj' i hij] at hi
    contradiction
  · rw [hi' j hji] at hj
    contradiction

theorem firstHit_exists {a : ℕ → Bool} (h : ∃ n, a n = true) :
    ∃ n, firstHit a n = true := by
  refine ⟨Nat.find h, (firstHit_true_iff a _).mpr ⟨Nat.find_spec h, ?_⟩⟩
  intro m hm
  cases he : a m
  · rfl
  · exact ((Nat.find_min h hm) he).elim

def LLPOOracle.toWeakCompare (l : LLPOOracle) : WeakCompareOracle where
  query q := l.query (firstHit (signedObservation q))
  correct q x hq := by
    have hc := l.correct (firstHit (signedObservation q)) (firstHit_atMostOne _)
    split_ifs with h
    · simp only [h, if_true] at hc
      by_contra hx
      have hx : 0 < x := lt_of_not_ge hx
      obtain ⟨n, hn⟩ := hq.exists_positive_observation hx
      obtain ⟨m, hm⟩ := firstHit_exists (a := signedObservation q) ⟨2 * n, by simpa using hn⟩
      have hs := ((firstHit_true_iff _ m).mp hm).1
      have hp : m % 2 = 0 := by
        by_contra hp
        have hn : x < 0 := hq.negative_observation_sound _
          (by simpa [signedObservation, hp] using hs)
        exact (not_lt_of_ge hx.le hn)
      have he : m = 2 * (m / 2) := by omega
      rw [he, hc] at hm
      contradiction
    · simp only [h, if_false] at hc
      by_contra hx
      have hx : x < 0 := lt_of_not_ge hx
      obtain ⟨n, hn⟩ := hq.exists_negative_observation hx
      obtain ⟨m, hm⟩ := firstHit_exists (a := signedObservation q) ⟨2 * n + 1, by simpa using hn⟩
      have hs := ((firstHit_true_iff _ m).mp hm).1
      have hp : m % 2 ≠ 0 := by
        intro hp
        have hn : 0 < x := hq.positive_observation_sound _
          (by simpa [signedObservation, hp] using hs)
        exact (not_lt_of_ge hx.le hn)
      have he : m = 2 * (m / 2) + 1 := by omega
      rw [he, hc] at hm
      contradiction

end FactorGraphDebate.Effective
