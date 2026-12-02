module

public import FactorGraphDebateInCohomology.DecisionOracles

/-! # Reverse translations and the LPO/WLPO/LLPO interfaces -/

@[expose] public section

namespace FactorGraphDebate.Effective

theorem SignOracle.exists_hit (s : SignOracle) (a : ℕ → Bool)
    (h : s.query (binaryApproximation a) ≠ none) : ∃ n, a n = true := by
  have hc := s.correct _ _ (binaryApproximation_names a)
  cases he : s.query (binaryApproximation a) with
  | none => exact (h he).elim
  | some b =>
    rw [he] at hc
    by_contra hn
    have hz : binaryReal a = 0 := (binaryReal_zero_iff a).mpr (fun n => by
      cases ha : a n
      · rfl
      · exact (hn ⟨n, ha⟩).elim)
    cases b <;> simp only at hc <;> rw [hz] at hc <;> exact (lt_irrefl _ hc).elim

def SignOracle.toLPO (s : SignOracle) : LPOOracle where
  query a := if h : s.query (binaryApproximation a) = none then none
    else some (Nat.find (s.exists_hit a h))
  zero a ha := by
    by_cases h : s.query (binaryApproximation a) = none
    · have hc := s.correct _ _ (binaryApproximation_names a)
      rw [h] at hc
      exact (binaryReal_zero_iff a).mp hc
    · simp only [h, dite_false] at ha
      contradiction
  hit a n hn := by
    by_cases h : s.query (binaryApproximation a) = none
    · simp only [h, dite_true] at hn
      contradiction
    · simp only [h, dite_false] at hn
      have he := Option.some.inj hn
      rw [← he]
      exact Nat.find_spec (s.exists_hit a h)

def ZeroOracle.toWeakCompare (z : ZeroOracle) : WeakCompareOracle where
  query q := z.query (nameMax q (fun _ => RawQ.nat 0))
  correct q x hq := by
    have hn : Names (fun _ => RawQ.nat 0) 0 := by simpa using Names.constant (RawQ.nat 0)
    have hc := z.correct _ _ (hq.max hn)
    split_ifs with h
    · have hh := hc.mp h
      exact le_trans (le_max_left x 0) hh.le
    · have hh : Max.max x 0 ≠ 0 := fun he => h (hc.mpr he)
      by_contra hx
      exact hh (max_eq_right (le_of_not_ge hx))

def parityName (a : ℕ → Bool) : ℕ → RawQ :=
  nameSub (binaryApproximation (fun n => a (2 * n)))
    (binaryApproximation (fun n => a (2 * n + 1)))

def WeakCompareOracle.toLLPO (w : WeakCompareOracle) : LLPOOracle where
  query a := w.query (parityName a)
  correct a ha := by
    have hn := (binaryApproximation_names (fun n => a (2 * n))).sub
      (binaryApproximation_names (fun n => a (2 * n + 1)))
    have hc := w.correct (parityName a) _ hn
    split_ifs with h
    · simp only [h, ite_true] at hc
      intro n
      cases he : a (2 * n)
      · rfl
      · have ho : ∀ m, a (2 * m + 1) = false := by
          intro m
          cases hm : a (2 * m + 1)
          · rfl
          · have hh := ha _ _ he hm
            omega
        have hz := (binaryReal_zero_iff (fun n => a (2 * n + 1))).mpr ho
        have hp : 0 < binaryReal (fun n => a (2 * n)) := by
          apply lt_of_le_of_ne (binaryReal_nonneg _)
          intro hh
          have hh' := (binaryReal_zero_iff _).mp hh.symm n
          rw [he] at hh'
          contradiction
        rw [hz, sub_zero] at hc
        exact (not_lt_of_ge hc hp).elim
    · simp only [h, Bool.false_eq_true, ite_false] at hc
      intro n
      cases he : a (2 * n + 1)
      · rfl
      · have ho : ∀ m, a (2 * m) = false := by
          intro m
          cases hm : a (2 * m)
          · rfl
          · have hh := ha _ _ hm he
            omega
        have hz := (binaryReal_zero_iff (fun n => a (2 * n))).mpr ho
        have hp : 0 < binaryReal (fun n => a (2 * n + 1)) := by
          apply lt_of_le_of_ne (binaryReal_nonneg _)
          intro hh
          have hh' := (binaryReal_zero_iff _).mp hh.symm n
          rw [he] at hh'
          contradiction
        rw [hz, zero_sub] at hc
        linarith

theorem zero_oracle_iff_WLPO : Nonempty ZeroOracle ↔ Nonempty WLPOOracle :=
  ⟨fun ⟨z⟩ => ⟨z.toWLPO⟩, fun ⟨w⟩ => ⟨w.toZero⟩⟩

theorem sign_oracle_iff_LPO : Nonempty SignOracle ↔ Nonempty LPOOracle :=
  ⟨fun ⟨s⟩ => ⟨s.toLPO⟩, fun ⟨l⟩ => ⟨l.toSign⟩⟩

theorem weak_compare_oracle_iff_LLPO : Nonempty WeakCompareOracle ↔ Nonempty LLPOOracle :=
  ⟨fun ⟨w⟩ => ⟨w.toLLPO⟩, fun ⟨l⟩ => ⟨l.toWeakCompare⟩⟩

end FactorGraphDebate.Effective
