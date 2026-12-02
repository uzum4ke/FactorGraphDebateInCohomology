module

public import FactorGraphDebateInCohomology.Coverage
public import FactorGraphDebateInCohomology.ModelEquivalence

/-!
# Budgets that cover or leave a prescribed claim set incomplete
-/

@[expose] public section

namespace FactorGraphDebate.RevelationGame

variable {V : Type*} [Fintype V] [DecidableEq V] (t : V)

lemma missing_initial_card (C : Finset V) (ht : t ∈ C) :
    (missing t C (initial t)).card = C.card - 1 := by
  have hd := Finset.card_erase_add_one ht
  have he : missing t C (initial t) = C.erase t := by
    ext v
    simp [missing, initial, and_comm]
  rw [he]
  omega

lemma unused_initial_card : (unused t (initial t)).card = Fintype.card V - 1 := by
  exact missing_initial_card t Finset.univ (Finset.mem_univ _)

variable {R : Type*} [LinearOrder R]

theorem val_eq_of_coverBudget (payoff : Transcript t → R) (C : Finset V) (ht : t ∈ C)
    (b : R) (hpay : ∀ S, C ⊆ S.val → payoff S = b) (h : ℕ) (hc : C.card - 1 ≤ h) :
    val t payoff h = b := by
  unfold val
  apply le_antisymm
  · apply value_le_of_canCover t payoff C b (fun S hs => (hpay S hs).le)
    simpa only [missing_initial_card t C ht, minMoves, maxMoves_even] using hc
  · apply value_ge_of_canCover t payoff C b (fun S hs => (hpay S hs).ge)
    simpa only [missing_initial_card t C ht, maxMoves_even] using hc

theorem val_le_of_insufficient_budget (payoff : Transcript t → R) (C : Finset V)
    (ht : t ∈ C) (b : R) (hpay : ∀ S, ¬ C ⊆ S.val → payoff S ≤ b)
    (h : ℕ) (hc : h < C.card - 1) (hu : 2 * h < Fintype.card V - 1) :
    val t payoff h ≤ b := by
  unfold val
  apply value_le_of_avoidCover t payoff C b hpay
  · simpa only [maxMoves_even, missing_initial_card t C ht] using hc
  · simpa only [unused_initial_card] using hu

/-- Exhausting the graph forces the full payoff, including at intermediate nodes. -/
theorem value_eq_of_exhaustion (payoff : Transcript t → R) (n : ℕ) (turn : Bool)
    (S : Transcript t) (hn : (unused t S).card ≤ n) :
    value t payoff n turn S = payoff (full t) := by
  induction n generalizing turn S with
  | zero =>
      have hu : ¬ (unused t S).Nonempty := by
        intro hu
        have := Finset.card_pos.mpr hu
        omega
      rw [eq_full_of_unused_empty t S hu]
      rfl
  | succ n ih =>
      rw [value_succ]
      by_cases hu : (unused t S).Nonempty
      · rw [dite_eq_left hu]
        have hafter (v : V) (hv : v ∈ unused t S) :
            (unused t (reveal t S v)).card ≤ n := by
          rw [unused_reveal]
          have hd := Finset.card_erase_add_one hv
          omega
        cases turn with
        | true =>
            simp only [ite_true]
            apply le_antisymm
            · apply Finset.sup'_le
              intro v hv
              exact (ih false (reveal t S v) (hafter v hv)).le
            · obtain ⟨v, hv⟩ := hu
              apply Finset.le_sup'_of_le _ hv
              exact (ih false (reveal t S v) (hafter v hv)).ge
        | false =>
            simp only [Bool.false_eq_true, ite_false]
            apply le_antisymm
            · obtain ⟨v, hv⟩ := hu
              apply Finset.inf'_le_of_le _ hv
              exact (ih true (reveal t S v) (hafter v hv)).le
            · apply Finset.le_inf'
              intro v hv
              exact (ih true (reveal t S v) (hafter v hv)).ge
      · rw [dite_eq_right hu, eq_full_of_unused_empty t S hu]

theorem val_eq_of_full_budget (payoff : Transcript t → R) (h : ℕ)
    (hh : 2 * h = Fintype.card V - 1) : val t payoff h = payoff (full t) := by
  unfold val
  apply value_eq_of_exhaustion
  rw [unused_initial_card, hh]

end FactorGraphDebate.RevelationGame

namespace FactorGraphDebate.FactorModel

variable {V E : Type*} [Fintype V] [Fintype E] (M : FactorModel V E)

theorem optimalOdds_full_budget (h : ℕ) (hh : 2 * h = Fintype.card V - 1) :
    M.optimalOdds h = M.odds := by
  classical
  unfold optimalOdds
  rw [RevelationGame.val_eq_of_full_budget M.target M.transcriptOdds h hh]
  exact M.transcriptOdds_full

theorem optimalLogOdds_full_budget (h : ℕ) (hh : 2 * h = Fintype.card V - 1) :
    M.optimalLogOdds h = M.logOdds := by
  rw [M.optimalLogOdds_eq_log, M.optimalOdds_full_budget h hh]
  rfl

end FactorGraphDebate.FactorModel
