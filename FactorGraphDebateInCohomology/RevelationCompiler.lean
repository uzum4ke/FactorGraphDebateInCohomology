module

public import FactorGraphDebateInCohomology.LatticeCircuits
public import FactorGraphDebateInCohomology.GameOrderPattern
public import FactorGraphDebateInCohomology.FiniteChoice

/-! # Expanding arbitrary finite revelation games into min/max programs

The expression depends on the finite game skeleton and move count alone.
It contains no comparisons of real table entries.
-/

@[expose] public section

namespace FactorGraphDebate.Effective

def LatticeTerm.program : LatticeTerm → RankProgram
  | .leaf i => [(0, i)]
  | .sup a b => a.program ++ b.program ++ [(1, 0)]
  | .inf a b => a.program ++ b.program ++ [(2, 0)]

theorem LatticeTerm.program_exec (e : LatticeTerm) (v : ℕ → ℝ) (s : List ℝ) :
    e.program.foldl (evalStep v Max.max Min.min) s = e.eval v Max.max Min.min :: s := by
  induction e generalizing s with
  | leaf i => rfl
  | sup a b ha hb =>
    simp only [LatticeTerm.program, List.foldl_append, ha, hb, List.foldl_cons,
      List.foldl_nil, evalStep, Nat.one_ne_zero, ite_false, ite_true, List.headD_cons,
      List.tail_cons, LatticeTerm.eval]
    rw [max_comm]
  | inf a b ha hb =>
    simp only [LatticeTerm.program, List.foldl_append, ha, hb, List.foldl_cons,
      List.foldl_nil, evalStep, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
      ite_false, List.headD_cons, List.tail_cons, LatticeTerm.eval]
    rw [min_comm]

theorem LatticeTerm.program_value (e : LatticeTerm) (v : ℕ → ℝ) :
    programValue v e.program = e.eval v Max.max Min.min := by
  rw [← circuitEval_eq_programValue]
  simp only [circuitEval, e.program_exec, List.headD_cons]

def termJoin (turn : Bool) (a b : LatticeTerm) : LatticeTerm :=
  bif turn then .sup a b else .inf a b

def termAggregate (turn : Bool) (fallback : LatticeTerm) : List LatticeTerm → LatticeTerm
  | [] => fallback
  | e :: es => es.foldl (termJoin turn) e

private theorem fold_extreme (turn : Bool) (l : List ℝ) (a : ℝ) :
    let op := fun x y : ℝ => bif turn then Max.max x y else Min.min x y
    l.foldl op a ∈ a :: l ∧ ∀ x ∈ a :: l, Dominates turn (l.foldl op a) x := by
  dsimp only
  induction l generalizing a with
  | nil =>
    refine ⟨by simp, ?_⟩
    intro x hx
    have he : x = a := by simpa using hx
    subst x
    exact dominates_refl turn a
  | cons b l ih =>
    let c : ℝ := bif turn then Max.max a b else Min.min a b
    obtain ⟨hm, hd⟩ := ih c
    have hc : c = a ∨ c = b := by
      by_cases h : a ≤ b
      · cases turn <;> simp [c, min_eq_left h, max_eq_right h]
      · have h' : b ≤ a := le_of_not_ge h
        cases turn <;> simp [c, min_eq_right h', max_eq_left h']
    have hca : Dominates turn c a := by cases turn <;> simp [c, Dominates]
    have hcb : Dominates turn c b := by cases turn <;> simp [c, Dominates]
    constructor
    · change l.foldl _ c ∈ a :: b :: l
      rcases List.mem_cons.mp hm with hm | hm
      · simp only [List.mem_cons]
        rcases hc with hc | hc
        · exact Or.inl (hm.trans hc)
        · exact Or.inr (Or.inl (hm.trans hc))
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)
    · intro x hx
      change Dominates turn (l.foldl _ c) x
      rcases List.mem_cons.mp hx with rfl | hx
      · exact dominates_trans turn (hd c (by simp)) hca
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact dominates_trans turn (hd c (by simp)) hcb
        · exact hd x (by simp [hx])

private theorem termAggregate_eval (turn : Bool) (fallback : LatticeTerm)
    (l : List LatticeTerm) (hl : l ≠ []) (v : ℕ → ℝ) :
    (termAggregate turn fallback l).eval v Max.max Min.min ∈
        l.map (fun e => e.eval v Max.max Min.min) ∧
    ∀ x ∈ l.map (fun e => e.eval v Max.max Min.min),
      Dominates turn ((termAggregate turn fallback l).eval v Max.max Min.min) x := by
  have hf (es : List LatticeTerm) (e : LatticeTerm) :
      (es.foldl (termJoin turn) e).eval v Max.max Min.min =
      (es.map (fun e => e.eval v Max.max Min.min)).foldl
        (fun x y => bif turn then Max.max x y else Min.min x y) (e.eval v Max.max Min.min) := by
    induction es generalizing e with
    | nil => rfl
    | cons b es ih =>
      simp only [List.foldl_cons, ih, List.map_cons, termJoin]
      cases turn <;> rfl
  cases l with
  | nil => contradiction
  | cons e es =>
    simp only [termAggregate, hf, List.map_cons]
    exact fold_extreme turn _ _

open RevelationGame

variable {V : Type*} [Fintype V] [DecidableEq V] (t : V)

noncomputable def gameTerm (leaf : Transcript t → ℕ) : ℕ → Bool → Transcript t → LatticeTerm
  | 0, _, S => .leaf (leaf S)
  | n + 1, turn, S =>
    termAggregate turn (.leaf (leaf S))
      ((unused t S).toList.map (fun v => gameTerm leaf n (!turn) (reveal t S v)))

theorem gameTerm_correct (leaf : Transcript t → ℕ) (v : ℕ → ℝ)
    (n : ℕ) (turn : Bool) (S : Transcript t) :
    (gameTerm t leaf n turn S).eval v Max.max Min.min =
      value t (fun S => v (leaf S)) n turn S := by
  classical
  induction n generalizing turn S with
  | zero => rfl
  | succ n ih =>
    by_cases hn : (unused t S).Nonempty
    · have hl : ((unused t S).toList.map
          (fun v => gameTerm t leaf n (!turn) (reveal t S v))) ≠ [] := by
        simpa using hn.ne_empty
      obtain ⟨hm, hd⟩ := termAggregate_eval turn (.leaf (leaf S)) _ hl v
      have hvalues : (((unused t S).toList.map
          (fun w => gameTerm t leaf n (!turn) (reveal t S w))).map
          (fun e => e.eval v Max.max Min.min)) =
          (unused t S).toList.map (fun w => value t (fun S => v (leaf S)) n (!turn) (reveal t S w)) := by
        simp only [List.map_map]
        apply List.map_congr_left
        intro w hw
        exact ih _ _
      rw [hvalues] at hm hd
      change (gameTerm t leaf (n + 1) turn S).eval v Max.max Min.min ∈ _ at hm
      change ∀ x ∈ _, Dominates turn ((gameTerm t leaf (n + 1) turn S).eval v Max.max Min.min) x at hd
      obtain ⟨w, hw, he⟩ := List.mem_map.mp hm
      have hw' := Finset.mem_toList.mp hw
      rw [value_succ, dif_pos hn]
      cases turn
      · simp only [Bool.false_eq_true, ite_false, Bool.not_false] at *
        apply le_antisymm
        · have hh := hd _ (List.mem_map.mpr ⟨w, hw, rfl⟩)
          rw [he] at hh
          exact Finset.le_inf' _ _ (fun u hu => hd _ (List.mem_map.mpr ⟨u, by simpa using hu, rfl⟩))
        · rw [← he]
          exact Finset.inf'_le _ hw'
      · simp only [ite_true, Bool.not_true] at *
        apply le_antisymm
        · rw [← he]
          exact Finset.le_sup' (fun w => value t (fun S => v (leaf S)) n false
            (reveal t S w)) hw'
        · exact Finset.sup'_le _ _ (fun u hu => hd _ (List.mem_map.mpr ⟨u, by simpa using hu, rfl⟩))
    · have he : unused t S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
      rw [value_succ, dif_neg hn]
      simp only [gameTerm, he, Finset.toList_empty, List.map_nil, termAggregate,
        LatticeTerm.eval]

theorem gameProgram_correct (leaf : Transcript t → ℕ) (v : ℕ → ℝ)
    (n : ℕ) (turn : Bool) (S : Transcript t) :
    programValue v (gameTerm t leaf n turn S).program =
      value t (fun S => v (leaf S)) n turn S := by
  rw [LatticeTerm.program_value, gameTerm_correct]

end FactorGraphDebate.Effective
