module

public import FactorGraphDebateInCohomology.CauchyNames

/-! # Binary streams encoded as nonnegative Cauchy-named reals -/

@[expose] public section

namespace FactorGraphDebate.Effective

open Filter Topology

theorem epsilon_as_pow (n : ℕ) : epsilon n = (1 / 2 : ℝ) ^ n := by
  simp only [epsilon, one_div, inv_pow]

noncomputable def binaryTerm (a : ℕ → Bool) (n : ℕ) : ℝ :=
  if a n then epsilon (n + 1) else 0

noncomputable def binaryReal (a : ℕ → Bool) : ℝ := ∑' n, binaryTerm a n

def binaryApproximation (a : ℕ → Bool) (n : ℕ) : RawQ :=
  (List.range n).foldl
    (fun q k => bif a k then q.add (RawQ.dyadic (k + 1)) else q) (RawQ.nat 0)

theorem binaryTerm_nonneg (a : ℕ → Bool) (n : ℕ) : 0 ≤ binaryTerm a n := by
  unfold binaryTerm
  split_ifs
  · exact (epsilon_pos _).le
  · exact le_rfl

theorem binaryTerm_le (a : ℕ → Bool) (n : ℕ) : binaryTerm a n ≤ epsilon (n + 1) := by
  unfold binaryTerm
  split_ifs
  · exact le_rfl
  · exact (epsilon_pos _).le

theorem summable_epsilon_succ : Summable (fun n => epsilon (n + 1)) := by
  have hs := summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
  simpa only [epsilon_as_pow, pow_succ, mul_comm] using hs.mul_left (1 / 2 : ℝ)

theorem binaryTerm_summable (a : ℕ → Bool) : Summable (binaryTerm a) :=
  Summable.of_nonneg_of_le (binaryTerm_nonneg a) (binaryTerm_le a) summable_epsilon_succ

theorem binaryReal_nonneg (a : ℕ → Bool) : 0 ≤ binaryReal a :=
  tsum_nonneg (binaryTerm_nonneg a)

theorem binaryReal_zero_iff (a : ℕ → Bool) : binaryReal a = 0 ↔ ∀ n, a n = false := by
  constructor
  · intro hz n
    cases hn : a n
    · rfl
    · have hh := (binaryTerm_summable a).le_tsum n (fun k _ => binaryTerm_nonneg a k)
      change binaryTerm a n ≤ binaryReal a at hh
      simp only [binaryTerm, hn, Bool.true_eq, ite_true, hz] at hh
      exact (not_le_of_gt (epsilon_pos _) hh).elim
  · intro h
    simp [binaryReal, binaryTerm, h]

theorem binaryApproximation_real (a : ℕ → Bool) (n : ℕ) :
    (binaryApproximation a n).real = ∑ k ∈ Finset.range n, binaryTerm a k := by
  have hh (l : List ℕ) (q : RawQ) :
      (l.foldl (fun r k => bif a k then r.add (RawQ.dyadic (k + 1)) else r) q).real =
        q.real + (l.map (binaryTerm a)).sum := by
    induction l generalizing q with
    | nil => simp
    | cons k l ih =>
        cases hk : a k <;>
          simp only [List.foldl_cons, hk, Bool.cond_false, Bool.cond_true, ih,
            RawQ.real_add, RawQ.real_dyadic, List.map_cons, List.sum_cons,
            binaryTerm, Bool.false_eq_true, Bool.true_eq, ite_false, ite_true,
            epsilon, zero_add, add_assoc]
  have hr : ((List.range n).map (binaryTerm a)).sum =
      ∑ k ∈ Finset.range n, binaryTerm a k := by
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
        simp
  have h := hh (List.range n) (RawQ.nat 0)
  simpa only [binaryApproximation, RawQ.real_nat, Nat.cast_zero, zero_add,
    hr] using h

theorem epsilon_tail (n : ℕ) : (∑' k, epsilon (k + n + 1)) = epsilon n := by
  have hh (k : ℕ) : epsilon (k + n + 1) =
      epsilon (n + 1) * (1 / 2 : ℝ) ^ k := by
    simp only [epsilon_as_pow, pow_add, pow_one]
    ring
  simp_rw [hh]
  rw [tsum_mul_left, tsum_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)]
  rw [epsilon_as_pow, epsilon_as_pow, pow_succ]
  norm_num
  ring

theorem binaryApproximation_names (a : ℕ → Bool) : Names (binaryApproximation a) (binaryReal a) := by
  intro n
  rw [binaryApproximation_real]
  have hsplit := (binaryTerm_summable a).sum_add_tsum_nat_add n
  have htail : 0 ≤ ∑' k, binaryTerm a (k + n) := tsum_nonneg (fun k => binaryTerm_nonneg a _)
  have hbound : (∑' k, binaryTerm a (k + n)) ≤ epsilon n := by
    rw [← epsilon_tail n]
    apply Summable.tsum_le_tsum (fun k => binaryTerm_le a (k + n))
    · exact (summable_nat_add_iff n).mpr (binaryTerm_summable a)
    · exact (summable_nat_add_iff n).mpr summable_epsilon_succ
  change _ + _ = binaryReal a at hsplit
  have he : (∑ k ∈ Finset.range n, binaryTerm a k) - binaryReal a =
      -(∑' k, binaryTerm a (k + n)) := by linarith
  rw [he, abs_neg, abs_of_nonneg htail]
  exact hbound

end FactorGraphDebate.Effective
