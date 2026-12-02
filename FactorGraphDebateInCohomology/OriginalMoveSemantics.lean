module

public import FactorGraphDebateInCohomology.OriginalMoveProblem
public import FactorGraphDebateInCohomology.LogOptimalMoves

/-! # Decoding the discrete output as the complete original-game move set -/

@[expose] public section

namespace FactorGraphDebate.Effective

open RevelationGame

theorem OriginalGameWitness.move_list_correct {G : PolynomialGameCode}
    (W : OriginalGameWitness G) (θ : ℕ → ℝ) (hθ : ∀ i, 0 < θ i)
    (j : ℕ) (hj : j < W.labels.length) :
    j ∈ exactMoveList G θ ↔
      W.labels[j]?.getD W.skeleton.target ∈
        optimalMoves W.skeleton.target
          (W.skeleton.withTables (fun a => payoffValue θ (W.recipes a))
            (fun a => payoffCode_pos _ (W.recipes_valid a) θ hθ)).transcriptOdds
          W.remaining G.2.1 W.history := by
  classical
  let f := (W.skeleton.withTables (fun a => payoffValue θ (W.recipes a))
    (fun a => payoffCode_pos _ (W.recipes_valid a) θ hθ)).transcriptOdds
  have hv : W.labels[j]?.getD W.skeleton.target ∈ unused W.skeleton.target W.history := by
    apply (W.labels_correct _).mp
    rw [List.getElem?_eq_getElem hj, Option.getD_some]
    exact List.getElem_mem _
  have hlen : G.2.2.length = W.labels.length := by
    have hh := congrArg List.length (W.expansion θ hθ)
    simpa only [List.length_map] using hh
  simp only [exactMoveList, List.mem_filter, List.mem_range, decide_eq_true_eq, hlen,
    hj, true_and]
  rw [OptimalIndex, W.expansion θ hθ]
  simp only [List.length_map, hj, true_and]
  rw [optimalMoves_iff_dominates W.skeleton.target f W.remaining G.2.1 W.history _ hv]
  have hget := getD_map_at (fun v => value W.skeleton.target f W.remaining (!G.2.1)
    (reveal W.skeleton.target W.history v)) W.labels j hj W.skeleton.target 0
  rw [← hget]
  change (∀ x ∈ W.labels.map (fun v => value W.skeleton.target f W.remaining (!G.2.1)
    (reveal W.skeleton.target W.history v)),
    Dominates G.2.1 (value W.skeleton.target f W.remaining (!G.2.1)
      (reveal W.skeleton.target W.history (W.labels[j]?.getD W.skeleton.target))) x) ↔ _
  constructor
  · intro h w hw
    exact h _ (List.mem_map.mpr ⟨w, (W.labels_correct w).mpr hw, rfl⟩)
  · intro h x hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    exact h w ((W.labels_correct w).mp hw)

end FactorGraphDebate.Effective
