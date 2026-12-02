module

public import FactorGraphDebateInCohomology.OriginalTableEncoding
public import FactorGraphDebateInCohomology.RevelationCompiler

/-! # The finite encoding agrees with original-table revelation games -/

@[expose] public section

namespace FactorGraphDebate.Effective

open RevelationGame

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (M : FactorModel V E) {N : ℕ}

noncomputable def expandedGame (ι : TableIndex V E → ℕ)
    (e : M.Transcript ≃ Fin N) (n : ℕ) (turn : Bool) (S : M.Transcript) : PolynomialGameCode :=
  (List.ofFn (fun j => originalPayoffCode M ι (e.symm j)), turn,
    (unused M.target S).toList.map (fun v =>
      (gameTerm M.target (fun T => (e T).val) n (!turn) (reveal M.target S v)).program))

theorem expandedGame_leaf (ι : TableIndex V E → ℕ) (e : M.Transcript ≃ Fin N)
    (n : ℕ) (turn : Bool) (S T : M.Transcript) :
    leafCode (expandedGame M ι e n turn S) (e T).val = originalPayoffCode M ι T := by
  unfold leafCode expandedGame
  simp only [List.length_ofFn, Nat.mod_eq_of_lt (e T).isLt]
  rw [List.getElem?_eq_getElem (by simpa using (e T).isLt)]
  simp

theorem expandedGame_valid (ι : TableIndex V E → ℕ) (e : M.Transcript ≃ Fin N)
    (n : ℕ) (turn : Bool) (S : M.Transcript) (hn : (unused M.target S).Nonempty) :
    ValidPolynomialGame (expandedGame M ι e n turn S) := by
  have hN : 0 < N := Nat.zero_lt_of_lt (e S).isLt
  refine ⟨?_, ?_, ?_⟩
  · simpa [expandedGame] using hN.ne'
  · simpa [expandedGame] using hn.ne_empty
  · intro c hc
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
    exact ⟨originalPartitionCode_nonempty M ι _ 0, originalPartitionCode_nonempty M ι _ 1⟩

theorem expandedGame_child_values (ι : TableIndex V E → ℕ) (e : M.Transcript ≃ Fin N)
    (θ : ℕ → ℝ) (hθ : ∀ i, 0 < θ i) (n : ℕ) (turn : Bool) (S : M.Transcript) :
    (expandedGame M ι e n turn S).2.2.map
        (programValue (leafValue (expandedGame M ι e n turn S) θ)) =
      (unused M.target S).toList.map (fun v =>
        value M.target (M.withTables (θ ∘ ι) (fun a => hθ (ι a))).transcriptOdds
          n (!turn) (reveal M.target S v)) := by
  have he (T : M.Transcript) : leafValue (expandedGame M ι e n turn S) θ (e T).val =
      (M.withTables (θ ∘ ι) (fun a => hθ (ι a))).transcriptOdds T := by
    rw [leafValue, expandedGame_leaf, originalPayoffCode_eval]
  simp only [expandedGame, List.map_map]
  apply List.map_congr_left
  intro v hv
  dsimp only [Function.comp_apply]
  rw [gameProgram_correct]
  congr 1
  exact funext he

end FactorGraphDebate.Effective

namespace FactorGraphDebate.RevelationGame

open Effective

variable {V : Type*} [Fintype V] [DecidableEq V] (t : V)

theorem optimalMoves_iff_dominates (f : Transcript t → ℝ) (n : ℕ) (turn : Bool)
    (S : Transcript t) (v : V) (hv : v ∈ unused t S) :
    v ∈ optimalMoves t f n turn S ↔
      ∀ w ∈ unused t S, Dominates turn (value t f n (!turn) (reveal t S v))
        (value t f n (!turn) (reveal t S w)) := by
  classical
  have hn : (unused t S).Nonempty := ⟨v, hv⟩
  simp only [optimalMoves, Finset.mem_filter, hv, true_and, value_succ, dif_pos hn]
  cases turn
  · simp only [Bool.false_eq_true, ite_false, Bool.not_false, Dominates]
    constructor
    · intro he w hw
      rw [he]
      exact Finset.inf'_le _ hw
    · intro h
      exact le_antisymm (Finset.le_inf' _ _ h) (Finset.inf'_le _ hv)
  · simp only [ite_true, Bool.not_true, Dominates]
    constructor
    · intro he w hw
      rw [he]
      exact Finset.le_sup' (fun w => value t f n false (reveal t S w)) hw
    · intro h
      exact le_antisymm (Finset.le_sup' (fun w => value t f n false (reveal t S w)) hv)
        (Finset.sup'_le _ _ h)

end FactorGraphDebate.RevelationGame

namespace FactorGraphDebate.Effective

open RevelationGame

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (M : FactorModel V E) {N : ℕ}

theorem expandedGame_optimal_moves (ι : TableIndex V E → ℕ) (e : M.Transcript ≃ Fin N)
    (θ : ℕ → ℝ) (hθ : ∀ i, 0 < θ i) (n : ℕ) (turn : Bool) (S : M.Transcript)
    (j : ℕ) (hj : j < (unused M.target S).toList.length) :
    j ∈ exactMoveList (expandedGame M ι e n turn S) θ ↔
      (unused M.target S).toList[j]?.getD M.target ∈ optimalMoves M.target
        (M.withTables (θ ∘ ι) (fun a => hθ (ι a))).transcriptOdds n turn S := by
  classical
  let moves := (unused M.target S).toList
  let f := (M.withTables (θ ∘ ι) (fun a => hθ (ι a))).transcriptOdds
  have hm : moves[j]?.getD M.target ∈ unused M.target S := by
    apply Finset.mem_toList.mp
    rw [List.getElem?_eq_getElem hj, Option.getD_some]
    exact List.getElem_mem _
  have hlen : (expandedGame M ι e n turn S).2.2.length = moves.length := by
    simp [expandedGame, moves]
  have hj' : j < moves.length := hj
  simp only [exactMoveList, List.mem_filter, List.mem_range, decide_eq_true_eq, hlen,
    hj', true_and]
  change OptimalIndex turn ((expandedGame M ι e n turn S).2.2.map
    (programValue (leafValue (expandedGame M ι e n turn S) θ))) j ↔ _
  rw [expandedGame_child_values M ι e θ hθ n turn S]
  change OptimalIndex turn (moves.map (fun v => value M.target f n (!turn)
    (reveal M.target S v))) j ↔ _
  simp only [OptimalIndex, List.length_map, hj', true_and]
  rw [optimalMoves_iff_dominates M.target f n turn S _ hm]
  have hget := getD_map_at (fun v => value M.target f n (!turn) (reveal M.target S v))
    moves j hj M.target 0
  rw [← hget]
  change (∀ x ∈ moves.map (fun v => value M.target f n (!turn) (reveal M.target S v)),
    Dominates turn (value M.target f n (!turn) (reveal M.target S (moves[j]?.getD M.target))) x) ↔ _
  constructor
  · intro h w hw
    exact h _ (List.mem_map.mpr ⟨w, Finset.mem_toList.mpr hw, rfl⟩)
  · intro h x hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    exact h w (Finset.mem_toList.mp hw)

end FactorGraphDebate.Effective
