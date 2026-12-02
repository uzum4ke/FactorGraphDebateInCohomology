module

public import FactorGraphDebateInCohomology.ApproximatePlay

/-! # Building legal approximate policies by rational tournaments -/

@[expose] public section

namespace FactorGraphDebate.RevelationGame

open Effective

variable {V : Type*} [Fintype V] [DecidableEq V] (t : V)

def orderedMoves (vertices : List V) (S : Transcript t) : List V :=
  vertices.filter (fun v => decide (v ∈ unused t S))

private theorem orderedMoves_mem (vertices : List V) (hv : ∀ v, v ∈ vertices)
    (S : Transcript t) (v : V) : v ∈ orderedMoves t vertices S ↔ v ∈ unused t S := by
  simp [orderedMoves, hv]

private theorem orderedMoves_nonempty (vertices : List V) (hv : ∀ v, v ∈ vertices)
    (S : Transcript t) (hn : (unused t S).Nonempty) : orderedMoves t vertices S ≠ [] := by
  obtain ⟨v, hv'⟩ := hn
  have hm := (orderedMoves_mem t vertices hv S v).mpr hv'
  intro he
  rw [he] at hm
  exact List.not_mem_nil hm

def rationalPolicy (vertices : List V) (q : ℕ → Bool → Transcript t → ℕ → RawQ) : Policy t :=
  fun n turn S =>
    let moves := orderedMoves t vertices S
    moves[pickIndex (rationalComparison (q n turn S)) turn (List.range moves.length)]?.getD t

private theorem getD_in_list {A : Type*} (l : List A) (j : ℕ) (hj : j < l.length) (d : A) :
    l[j]?.getD d ∈ l := by
  rw [List.getElem?_eq_getElem hj, Option.getD_some]
  exact List.getElem_mem _

theorem rationalPolicy_legal (vertices : List V) (hvertices : ∀ v, v ∈ vertices)
    (q : ℕ → Bool → Transcript t → ℕ → RawQ) :
    PolicyLegal t (rationalPolicy t vertices q) := by
  intro n turn S hn
  let moves := orderedMoves t vertices S
  have hl : List.range moves.length ≠ [] := by
    have hp : 0 < moves.length := List.length_pos_iff.mpr
      (orderedMoves_nonempty t vertices hvertices S hn)
    simpa using hp.ne'
  have hk := (pickIndex_correct _ (fun i => (q n turn S i).real)
    (rationalComparison_correct _) turn _ hl).1
  exact (orderedMoves_mem t vertices hvertices S _).mp
    (getD_in_list moves _ (List.mem_range.mp hk) t)

theorem rationalPolicy_locallyNear (vertices : List V) (hvertices : ∀ v, v ∈ vertices)
    (f : Transcript t → ℝ)
    (q : ℕ → Bool → Transcript t → ℕ → RawQ) (δ : ℝ)
    (herr : ∀ n turn S j, j < (orderedMoves t vertices S).length →
      |(q n turn S j).real - value t f n (!turn)
        (reveal t S ((orderedMoves t vertices S)[j]?.getD t))| ≤ δ) :
    LocallyNear t f (rationalPolicy t vertices q) (2 * δ) := by
  classical
  intro n turn S hn
  let moves := orderedMoves t vertices S
  let v : ℕ → ℝ := fun j => value t f n (!turn) (reveal t S (moves[j]?.getD t))
  have hl : List.range moves.length ≠ [] := by
    have hp : 0 < moves.length := List.length_pos_iff.mpr
      (orderedMoves_nonempty t vertices hvertices S hn)
    simpa using hp.ne'
  obtain ⟨hk, hnear⟩ := approximate_choice (q n turn S) v δ turn
    (List.range moves.length) hl (fun j hj => herr n turn S j (List.mem_range.mp hj))
  have hall (w : V) (hw : w ∈ unused t S) : ∃ j ∈ List.range moves.length, moves[j]?.getD t = w := by
    have hm : w ∈ moves := (orderedMoves_mem t vertices hvertices S w).mpr hw
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hm
    exact ⟨j, List.mem_range.mpr hj, by rw [List.getElem?_eq_getElem hj, Option.getD_some]; exact he⟩
  have hchosen : v (pickIndex (rationalComparison (q n turn S)) turn (List.range moves.length)) =
      value t f n (!turn) (reveal t S (rationalPolicy t vertices q n turn S)) := rfl
  cases turn
  · simp only [Bool.false_eq_true, ite_false, Bool.not_false] at *
    obtain ⟨w, hw, he⟩ := Finset.exists_mem_eq_inf' hn
      (fun w => value t f n true (reveal t S w))
    obtain ⟨j, hj, hjw⟩ := hall w hw
    have hh := hnear j hj
    rw [hchosen] at hh
    dsimp only [v] at hh
    rw [hjw] at hh
    rw [value_succ, dif_pos hn]
    simp only [Bool.false_eq_true, ite_false]
    rw [he]
    exact hh
  · simp only [ite_true, Bool.not_true] at *
    rw [value_succ, dif_pos hn]
    simp only [ite_true]
    apply Finset.sup'_le
    intro w hw
    obtain ⟨j, hj, hjw⟩ := hall w hw
    have hh := hnear j hj
    rw [hchosen] at hh
    dsimp only [v] at hh
    rw [hjw] at hh
    exact hh

theorem rational_epsilon_optimal (vertices : List V) (hvertices : ∀ v, v ∈ vertices)
    (f : Transcript t → ℝ)
    (q : ℕ → Bool → Transcript t → ℕ → RawQ) (h : ℕ) (ε : ℝ) (hε : 0 < ε)
    (herr : ∀ n turn S j, j < (orderedMoves t vertices S).length →
      |(q n turn S j).real - value t f n (!turn)
        (reveal t S ((orderedMoves t vertices S)[j]?.getD t))| ≤ ε / (4 * h + 2))
    (turn : Bool) (S : Transcript t) :
    PolicyLegal t (rationalPolicy t vertices q) ∧
    value t f (2 * h) turn S - ε < responseValue t f (rationalPolicy t vertices q) true (2 * h) turn S ∧
    responseValue t f (rationalPolicy t vertices q) false (2 * h) turn S < value t f (2 * h) turn S + ε :=
  ⟨rationalPolicy_legal t vertices hvertices q, epsilon_optimal_policies t f _ h ε hε
    (rationalPolicy_locallyNear t vertices hvertices f q _ herr) turn S⟩

end FactorGraphDebate.RevelationGame
