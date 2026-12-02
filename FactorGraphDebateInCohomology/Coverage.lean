module

public import FactorGraphDebateInCohomology.Game
public import Mathlib.Data.Finset.Card
public import Lean.Elab.Tactic.Omega

/-!
# Coverage and avoidance strategies for revelation games

The arguments are independent of factor weights. They apply to any terminal
payoff that is fixed, or bounded, once a specified set of claims is covered.
-/

@[expose] public section

namespace FactorGraphDebate.RevelationGame

variable {V : Type*} [Fintype V] [DecidableEq V] (t : V)

def full : Transcript t := ⟨Finset.univ, Finset.mem_univ _⟩

def missing (C : Finset V) (S : Transcript t) : Finset V := C \ S.val

@[simp] lemma missing_reveal (C : Finset V) (S : Transcript t) (v : V) :
    missing t C (reveal t S v) = (missing t C S).erase v := by
  ext w
  simp [missing, reveal, and_left_comm, and_assoc]

@[simp] lemma unused_reveal (S : Transcript t) (v : V) :
    unused t (reveal t S v) = (unused t S).erase v := by
  exact missing_reveal t Finset.univ S v

lemma missing_subset_unused (C : Finset V) (S : Transcript t) :
    missing t C S ⊆ unused t S := by
  intro v hv
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hv).2⟩

lemma missing_card_le (C : Finset V) (S : Transcript t) (v : V) :
    (missing t C (reveal t S v)).card ≤ (missing t C S).card := by
  rw [missing_reveal]
  exact Finset.card_le_card (Finset.erase_subset _ _)

lemma missing_card_drop (C : Finset V) (S : Transcript t) (v : V) :
    (missing t C S).card ≤ (missing t C (reveal t S v)).card + 1 := by
  rw [missing_reveal]
  by_cases h : v ∈ missing t C S
  · exact (Finset.card_erase_add_one h).ge
  · rw [Finset.erase_eq_of_notMem h]
    omega

lemma covered_of_missing_card_zero (C : Finset V) (S : Transcript t)
    (h : (missing t C S).card = 0) : C ⊆ S.val := by
  have he := Finset.card_eq_zero.mp h
  exact Finset.sdiff_eq_empty_iff_subset.mp he

lemma eq_full_of_unused_empty (S : Transcript t) (h : ¬ (unused t S).Nonempty) : S = full t := by
  apply Subtype.ext
  apply Finset.eq_univ_iff_forall.mpr
  intro v
  by_contra hv
  exact h ⟨v, by simp [unused, hv]⟩

def maxMoves : ℕ → Bool → ℕ
  | 0, _ => 0
  | n + 1, true => maxMoves n false + 1
  | n + 1, false => maxMoves n true

def minMoves (n : ℕ) (turn : Bool) : ℕ := maxMoves n (!turn)

lemma maxMoves_le (n : ℕ) (turn : Bool) : maxMoves n turn ≤ n := by
  induction n generalizing turn with
  | zero => simp [maxMoves]
  | succ n ih =>
      cases turn with
      | false => exact Nat.le_succ_of_le (ih true)
      | true => exact Nat.succ_le_succ (ih false)

@[simp] lemma maxMoves_even (h : ℕ) (turn : Bool) : maxMoves (2 * h) turn = h := by
  induction h with
  | zero => simp [maxMoves]
  | succ h ih =>
      rw [show 2 * (h + 1) = (2 * h + 1) + 1 by omega]
      cases turn <;> simp [maxMoves, ih]

variable {R : Type*} [LinearOrder R]

/-- If Max has enough turns to reveal the missing claims, it can cover them. -/
theorem value_ge_of_canCover (payoff : Transcript t → R) (C : Finset V) (b : R)
    (hpay : ∀ S, C ⊆ S.val → b ≤ payoff S) (n : ℕ) (turn : Bool) (S : Transcript t)
    (hc : (missing t C S).card ≤ maxMoves n turn) : b ≤ value t payoff n turn S := by
  induction n generalizing turn S with
  | zero =>
      exact hpay S (covered_of_missing_card_zero t C S (by simpa [maxMoves] using hc))
  | succ n ih =>
      rw [value_succ]
      by_cases hu : (unused t S).Nonempty
      · rw [dite_eq_left hu]
        cases turn with
        | false =>
            simp only [Bool.false_eq_true, ite_false]
            apply Finset.le_inf'
            intro v hv
            apply ih true (reveal t S v)
            exact (missing_card_le t C S v).trans hc
        | true =>
            simp only [ite_true]
            by_cases hmissing : (missing t C S).Nonempty
            · obtain ⟨v, hv⟩ := hmissing
              apply Finset.le_sup'_of_le _ (missing_subset_unused t C S hv)
              apply ih false (reveal t S v)
              have hd := Finset.card_erase_add_one hv
              rw [missing_reveal]
              simp only [maxMoves] at hc
              omega
            · have hcov : C ⊆ S.val :=
                covered_of_missing_card_zero t C S (Finset.card_eq_zero.mpr
                  (Finset.not_nonempty_iff_eq_empty.mp hmissing))
              obtain ⟨v, hv⟩ := hu
              apply Finset.le_sup'_of_le _ hv
              obtain ⟨T, hST, he⟩ := value_attained t payoff n false (reveal t S v)
              rw [he]
              exact hpay T (hcov.trans ((Finset.subset_insert _ _).trans hST))
      · rw [dite_eq_right hu]
        have heq := eq_full_of_unused_empty t S hu
        exact hpay S (by rw [heq]; exact Finset.subset_univ _)

/-- The corresponding coverage strategy for Min. -/
theorem value_le_of_canCover (payoff : Transcript t → R) (C : Finset V) (b : R)
    (hpay : ∀ S, C ⊆ S.val → payoff S ≤ b) (n : ℕ) (turn : Bool) (S : Transcript t)
    (hc : (missing t C S).card ≤ minMoves n turn) : value t payoff n turn S ≤ b := by
  induction n generalizing turn S with
  | zero =>
      exact hpay S (covered_of_missing_card_zero t C S (by simpa [minMoves, maxMoves] using hc))
  | succ n ih =>
      rw [value_succ]
      by_cases hu : (unused t S).Nonempty
      · rw [dite_eq_left hu]
        cases turn with
        | true =>
            simp only [ite_true]
            apply Finset.sup'_le
            intro v hv
            apply ih false (reveal t S v)
            exact (missing_card_le t C S v).trans hc
        | false =>
            simp only [Bool.false_eq_true, ite_false]
            by_cases hmissing : (missing t C S).Nonempty
            · obtain ⟨v, hv⟩ := hmissing
              apply Finset.inf'_le_of_le _ (missing_subset_unused t C S hv)
              apply ih true (reveal t S v)
              have hd := Finset.card_erase_add_one hv
              rw [missing_reveal]
              simp only [minMoves, Bool.not_false, maxMoves] at hc
              change _ ≤ maxMoves n false
              omega
            · have hcov : C ⊆ S.val :=
                covered_of_missing_card_zero t C S (Finset.card_eq_zero.mpr
                  (Finset.not_nonempty_iff_eq_empty.mp hmissing))
              obtain ⟨v, hv⟩ := hu
              apply Finset.inf'_le_of_le _ hv
              obtain ⟨T, hST, he⟩ := value_attained t payoff n true (reveal t S v)
              rw [he]
              exact hpay T (hcov.trans ((Finset.subset_insert _ _).trans hST))
      · rw [dite_eq_right hu]
        have heq := eq_full_of_unused_empty t S hu
        exact hpay S (by rw [heq]; exact Finset.subset_univ _)

/-- Min can leave C incomplete when neither player's own turns nor all turns suffice. -/
theorem value_le_of_avoidCover (payoff : Transcript t → R) (C : Finset V) (b : R)
    (hpay : ∀ S, ¬ C ⊆ S.val → payoff S ≤ b) (n : ℕ) (turn : Bool) (S : Transcript t)
    (hc : maxMoves n turn < (missing t C S).card) (hu : n < (unused t S).card) :
    value t payoff n turn S ≤ b := by
  induction n generalizing turn S with
  | zero =>
      apply hpay
      intro hcov
      have hz : missing t C S = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hcov
      simp [hz, maxMoves] at hc
  | succ n ih =>
      have hnonempty : (unused t S).Nonempty := Finset.card_pos.mp (by omega)
      rw [value_succ, dite_eq_left hnonempty]
      have hafter (v : V) (hv : v ∈ unused t S) : n < (unused t (reveal t S v)).card := by
        rw [unused_reveal]
        have hd := Finset.card_erase_add_one hv
        omega
      cases turn with
      | true =>
          simp only [ite_true]
          apply Finset.sup'_le
          intro v hv
          apply ih false (reveal t S v) _ (hafter v hv)
          have hd := missing_card_drop t C S v
          simp only [maxMoves] at hc
          omega
      | false =>
          simp only [Bool.false_eq_true, ite_false]
          by_cases hout : ∃ v ∈ unused t S, v ∉ C
          · obtain ⟨v, hv, hvC⟩ := hout
            apply Finset.inf'_le_of_le _ hv
            apply ih true (reveal t S v) _ (hafter v hv)
            have hnot : v ∉ missing t C S := fun h => hvC (Finset.mem_sdiff.mp h).1
            simpa only [missing_reveal, Finset.erase_eq_of_notMem hnot, maxMoves] using hc
          · have hEq : unused t S = missing t C S := by
              apply Finset.Subset.antisymm _ (missing_subset_unused t C S)
              intro v hv
              have hvC : v ∈ C := by by_contra hn; exact hout ⟨v, hv, hn⟩
              exact Finset.mem_sdiff.mpr ⟨hvC, (Finset.mem_sdiff.mp hv).2⟩
            obtain ⟨v, hv⟩ := hnonempty
            apply Finset.inf'_le_of_le _ hv
            apply ih true (reveal t S v) _ (hafter v hv)
            have hd := missing_card_drop t C S v
            have hm := maxMoves_le n true
            rw [hEq] at hu
            omega

end FactorGraphDebate.RevelationGame
