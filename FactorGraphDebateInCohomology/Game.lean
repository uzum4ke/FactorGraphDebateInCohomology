module

public import FactorGraphDebateInCohomology.FactorModel
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Alternating finite revelation games

The recursion is defined for every remaining move count. If the graph is
exhausted it returns the current payoff; legal budgets never stop early.
-/

@[expose] public section

namespace FactorGraphDebate

namespace RevelationGame

variable {V : Type*} [Fintype V] [DecidableEq V] (t : V)

abbrev Transcript := {S : Finset V // t ∈ S}

def unused (S : Transcript t) : Finset V := Finset.univ \ S.val

def reveal (S : Transcript t) (v : V) : Transcript t :=
  ⟨insert v S.val, Finset.mem_insert_of_mem S.property⟩

def initial : Transcript t := ⟨{t}, Finset.mem_singleton_self t⟩

variable {R T : Type*} [LinearOrder R] [LinearOrder T]

noncomputable def value (payoff : Transcript t → R) : ℕ → Bool → Transcript t → R := by
  classical
  exact fun n => Nat.rec (fun _ S => payoff S)
    (fun _ previous maxTurn S =>
      if h : (unused t S).Nonempty then
        if maxTurn then (unused t S).sup' h (fun v => previous false (reveal t S v))
        else (unused t S).inf' h (fun v => previous true (reveal t S v))
      else payoff S) n

@[simp] lemma value_zero (payoff : Transcript t → R) (turn : Bool) (S : Transcript t) :
    value t payoff 0 turn S = payoff S := rfl

open Classical in
lemma value_succ (payoff : Transcript t → R) (n : ℕ) (turn : Bool) (S : Transcript t) :
    value t payoff (n + 1) turn S =
      if h : (unused t S).Nonempty then
        if turn then (unused t S).sup' h (fun v => value t payoff n false (reveal t S v))
        else (unused t S).inf' h (fun v => value t payoff n true (reveal t S v))
      else payoff S := rfl

/-- Monotone changes of payoff commute with backward induction. -/
theorem map_value (payoff : Transcript t → R) (f : R → T) (hf : Monotone f)
    (n : ℕ) (turn : Bool) (S : Transcript t) :
    value t (f ∘ payoff) n turn S = f (value t payoff n turn S) := by
  classical
  induction n generalizing turn S with
  | zero => rfl
  | succ n ih =>
      simp only [value_succ]
      split_ifs with h ht
      · simp only [ih]
        exact (Finset.apply_sup'_eq_sup'_comp h f hf.map_sup).symm
      · simp only [ih]
        exact (Finset.apply_inf'_eq_inf'_comp h f hf.map_inf).symm
      · rfl

/-- Every node value is attained by a terminal continuation. -/
theorem value_attained (payoff : Transcript t → R) (n : ℕ) (turn : Bool)
    (S : Transcript t) : ∃ T : Transcript t, S.val ⊆ T.val ∧ value t payoff n turn S = payoff T := by
  classical
  induction n generalizing turn S with
  | zero => exact ⟨S, Finset.Subset.refl _, rfl⟩
  | succ n ih =>
      rw [value_succ]
      split_ifs with h ht
      · obtain ⟨v, hv, he⟩ := Finset.exists_mem_eq_sup' h
          (fun v => value t payoff n false (reveal t S v))
        obtain ⟨T, hST, hval⟩ := ih false (reveal t S v)
        exact ⟨T, (Finset.subset_insert _ _).trans hST, he.trans hval⟩
      · obtain ⟨v, hv, he⟩ := Finset.exists_mem_eq_inf' h
          (fun v => value t payoff n true (reveal t S v))
        obtain ⟨T, hST, hval⟩ := ih true (reveal t S v)
        exact ⟨T, (Finset.subset_insert _ _).trans hST, he.trans hval⟩
      · exact ⟨S, Finset.Subset.refl _, rfl⟩

noncomputable def val (payoff : Transcript t → R) (h : ℕ) : R := by
  classical
  exact value t payoff (2 * h) true (initial t)

def Legal (h : ℕ) : Prop := 2 * h ≤ Fintype.card V - 1

end RevelationGame

namespace FactorModel

variable {V E : Type*} [Fintype V] [Fintype E] (M : FactorModel V E)

noncomputable def optimalOdds (h : ℕ) : ℝ := by
  classical
  exact RevelationGame.val M.target M.transcriptOdds h

noncomputable def optimalLogOdds (h : ℕ) : ℝ := by
  classical
  exact RevelationGame.val M.target M.transcriptLogOdds h

private noncomputable def positiveOdds (S : M.Transcript) : Set.Ioi (0 : ℝ) :=
  ⟨M.transcriptOdds S, (M.restrict S).odds_pos⟩

theorem optimalLogOdds_eq_log (h : ℕ) : M.optimalLogOdds h = Real.log (M.optimalOdds h) := by
  classical
  have hval : Monotone (fun x : Set.Ioi (0 : ℝ) => x.val) := fun _ _ h => h
  have hlog : Monotone (fun x : Set.Ioi (0 : ℝ) => Real.log x.val) :=
    fun x y h => Real.log_le_log x.property h
  have hv := RevelationGame.map_value M.target M.positiveOdds Subtype.val hval
    (2 * h) true (RevelationGame.initial M.target)
  have hl := RevelationGame.map_value M.target M.positiveOdds (fun x => Real.log x.val) hlog
    (2 * h) true (RevelationGame.initial M.target)
  exact hl.trans (congrArg Real.log hv.symm)

end FactorModel
end FactorGraphDebate
