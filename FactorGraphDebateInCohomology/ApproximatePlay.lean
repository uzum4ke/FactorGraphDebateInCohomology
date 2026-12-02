module

public import FactorGraphDebateInCohomology.GameOrderPattern
public import FactorGraphDebateInCohomology.FiniteChoice

/-! # Finite-horizon error accumulation for approximate strategies -/

@[expose] public section

namespace FactorGraphDebate.RevelationGame

variable {V : Type*} [Fintype V] [DecidableEq V] (t : V)

abbrev Policy := ℕ → Bool → Transcript t → V

def PolicyLegal (ρ : Policy t) : Prop :=
  ∀ n turn S, (unused t S).Nonempty → ρ n turn S ∈ unused t S

/-- The policy loses at most `η` in the exact continuation value at its chosen move. -/
def LocallyNear (f : Transcript t → ℝ) (ρ : Policy t) (η : ℝ) : Prop :=
  ∀ n (turn : Bool) S, (unused t S).Nonempty →
    if turn then value t f (n + 1) true S ≤ value t f n false (reveal t S (ρ n turn S)) + η
    else value t f n true (reveal t S (ρ n turn S)) ≤ value t f (n + 1) false S + η

/-- Fix one player's policy and allow the other player to optimize against it. -/
noncomputable def responseValue (f : Transcript t → ℝ) (ρ : Policy t) (player : Bool) :
    ℕ → Bool → Transcript t → ℝ := by
  classical
  exact fun n => Nat.rec (fun _ S => f S)
    (fun n previous turn S =>
      if h : (unused t S).Nonempty then
        if turn = player then previous (!turn) (reveal t S (ρ n turn S))
        else if turn then (unused t S).sup' h (fun v => previous false (reveal t S v))
        else (unused t S).inf' h (fun v => previous true (reveal t S v))
      else f S) n

open Classical in
@[simp] theorem responseValue_succ (f : Transcript t → ℝ) (ρ : Policy t) (player : Bool)
    (n : ℕ) (turn : Bool) (S : Transcript t) :
    responseValue t f ρ player (n + 1) turn S =
      if h : (unused t S).Nonempty then
        if turn = player then responseValue t f ρ player n (!turn) (reveal t S (ρ n turn S))
        else if turn then (unused t S).sup' h
          (fun v => responseValue t f ρ player n false (reveal t S v))
        else (unused t S).inf' h
          (fun v => responseValue t f ρ player n true (reveal t S v))
      else f S := rfl

theorem max_policy_guarantee (f : Transcript t → ℝ) (ρ : Policy t) (η : ℝ)
    (hη : 0 ≤ η) (hρ : LocallyNear t f ρ η) (n : ℕ) (turn : Bool) (S : Transcript t) :
    value t f n turn S - n * η ≤ responseValue t f ρ true n turn S := by
  classical
  induction n generalizing turn S with
  | zero => simp [responseValue, value_zero]
  | succ n ih =>
    by_cases hn : (unused t S).Nonempty
    · cases turn
      · rw [responseValue_succ, dif_pos hn]
        simp only [Bool.false_eq_true, ite_false]
        apply Finset.le_inf'
        intro v hv
        have hi := ih true (reveal t S v)
        have hb : value t f (n + 1) false S ≤ value t f n true (reveal t S v) := by
          rw [value_succ, dif_pos hn]
          simp only [Bool.false_eq_true, ite_false]
          exact Finset.inf'_le _ hv
        push_cast
        nlinarith
      · have hl := hρ n true S hn
        simp only [ite_true] at hl
        have hi := ih false (reveal t S (ρ n true S))
        rw [responseValue_succ, dif_pos hn]
        simp only [ite_true, Bool.not_true]
        push_cast
        nlinarith
    · rw [responseValue_succ, dif_neg hn, value_succ, dif_neg hn]
      have hnn : 0 ≤ (n + 1 : ℝ) * η := mul_nonneg (by positivity) hη
      push_cast at *
      linarith

theorem min_policy_guarantee (f : Transcript t → ℝ) (ρ : Policy t) (η : ℝ)
    (hη : 0 ≤ η) (hρ : LocallyNear t f ρ η) (n : ℕ) (turn : Bool) (S : Transcript t) :
    responseValue t f ρ false n turn S ≤ value t f n turn S + n * η := by
  classical
  induction n generalizing turn S with
  | zero => simp [responseValue, value_zero]
  | succ n ih =>
    by_cases hn : (unused t S).Nonempty
    · cases turn
      · have hl := hρ n false S hn
        simp only [Bool.false_eq_true, ite_false] at hl
        have hi := ih true (reveal t S (ρ n false S))
        rw [responseValue_succ, dif_pos hn]
        simp only [ite_true, Bool.not_false]
        push_cast
        nlinarith
      · rw [responseValue_succ, dif_pos hn]
        simp only [Bool.true_eq_false, ite_false, ite_true]
        apply Finset.sup'_le
        intro v hv
        have hi := ih false (reveal t S v)
        have hb : value t f n false (reveal t S v) ≤ value t f (n + 1) true S := by
          rw [value_succ, dif_pos hn]
          simp only [ite_true]
          exact Finset.le_sup' (fun v => value t f n false (reveal t S v)) hv
        push_cast
        nlinarith
    · rw [responseValue_succ, dif_neg hn, value_succ, dif_neg hn]
      have hnn : 0 ≤ (n + 1 : ℝ) * η := mul_nonneg (by positivity) hη
      push_cast at *
      linarith

/-- The manuscript's choice of local tolerance leaves a strict global margin. -/
theorem approximate_budget_bound (h : ℕ) (ε : ℝ) (hε : 0 < ε) :
    (2 * h : ℝ) * (2 * (ε / (4 * h + 2))) < ε := by
  have hd : 0 < (4 * h + 2 : ℝ) := by positivity
  calc
    (2 * h : ℝ) * (2 * (ε / (4 * h + 2))) = (4 * h * ε) / (4 * h + 2) := by ring
    _ < ε := (div_lt_iff₀ hd).mpr (by nlinarith)

theorem epsilon_optimal_policies (f : Transcript t → ℝ) (ρ : Policy t)
    (h : ℕ) (ε : ℝ) (hε : 0 < ε)
    (hρ : LocallyNear t f ρ (2 * (ε / (4 * h + 2)))) (turn : Bool) (S : Transcript t) :
    value t f (2 * h) turn S - ε < responseValue t f ρ true (2 * h) turn S ∧
    responseValue t f ρ false (2 * h) turn S < value t f (2 * h) turn S + ε := by
  have hη : 0 ≤ 2 * (ε / (4 * h + 2)) := by positivity
  have hmax := max_policy_guarantee t f ρ _ hη hρ (2 * h) turn S
  have hmin := min_policy_guarantee t f ρ _ hη hρ (2 * h) turn S
  have hb := approximate_budget_bound h ε hε
  push_cast at *
  constructor <;> linarith

end FactorGraphDebate.RevelationGame
