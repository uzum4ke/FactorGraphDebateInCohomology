module

public import FactorGraphDebateInCohomology.Coverage

/-! # Games whose proper transcripts all have the same payoff -/

@[expose] public section

namespace FactorGraphDebate.RevelationGame

variable {V R : Type*} [Fintype V] [DecidableEq V] [LinearOrder R] (t : V)

theorem value_eq_of_proper_constant (f : Transcript t → R) (b : R)
    (hf : ∀ S, S.val ≠ Finset.univ → f S = b) (n : ℕ) (turn : Bool)
    (S : Transcript t) (hn : n < (unused t S).card) : value t f n turn S = b := by
  classical
  induction n generalizing turn S with
  | zero =>
      apply hf
      intro he
      have hu : unused t S = ∅ := by simp [unused, he]
      simp [hu] at hn
  | succ n ih =>
      have hnon : (unused t S).Nonempty := Finset.card_pos.mp (by omega)
      have hafter (v : V) (hv : v ∈ unused t S) :
          value t f n (!turn) (reveal t S v) = b := by
        apply ih
        rw [unused_reveal]
        have hc := Finset.card_erase_add_one hv
        omega
      obtain ⟨v, hv⟩ := hnon
      rw [value_succ, dite_eq_left (show (unused t S).Nonempty from ⟨v, hv⟩)]
      cases turn with
      | true =>
          simp only [ite_true]
          apply le_antisymm
          · exact Finset.sup'_le _ _ (fun w hw => (hafter w hw).le)
          · exact Finset.le_sup'_of_le _ hv (hafter v hv).ge
      | false =>
          simp only [Bool.false_eq_true, ite_false]
          apply le_antisymm
          · exact Finset.inf'_le_of_le _ hv (hafter v hv).le
          · exact Finset.le_inf' _ _ (fun w hw => (hafter w hw).ge)

end FactorGraphDebate.RevelationGame
