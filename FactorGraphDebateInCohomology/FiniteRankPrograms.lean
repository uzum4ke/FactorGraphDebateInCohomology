module

public import FactorGraphDebateInCohomology.EffectivePrimitives

/-! # Effective finite min/max circuits and complete optimal-move lists

An instruction `(0,i)` pushes leaf `i`; `(1,0)` takes a maximum;
every other positive opcode takes a minimum. Empty stack entries use leaf
zero. Well-formed expression compilers never need that convention.
-/

@[expose] public section

namespace FactorGraphDebate.Effective

abbrev RankProgram := List (ℕ × ℕ)

def rankStep (le : ℕ → ℕ → Bool) (stack : List ℕ) (instruction : ℕ × ℕ) : List ℕ :=
  if instruction.1 = 0 then instruction.2 :: stack else
    let a := stack.headD 0
    let b := stack.tail.headD 0
    let smaller := bif le a b then a else b
    let larger := bif le a b then b else a
    (if instruction.1 = 1 then larger else smaller) :: stack.tail.tail

def rankEval (le : ℕ → ℕ → Bool) (program : RankProgram) : ℕ :=
  (program.foldl (rankStep le) []).headD 0

def completeMoveList (le : ℕ → ℕ → Bool) (turn : Bool) (programs : List RankProgram) : List ℕ :=
  let ranks := programs.map (rankEval le)
  (List.range ranks.length).filter (fun j =>
    ranks.all (fun r => bif turn then le r (ranks[j]?.getD 0) else le (ranks[j]?.getD 0) r))

noncomputable def realOrder (v : ℕ → ℝ) (i j : ℕ) : Bool := decide (v i ≤ v j)

noncomputable def programValue (v : ℕ → ℝ) (program : RankProgram) : ℝ :=
  v (rankEval (realOrder v) program)

def OptimalIndex (turn : Bool) (values : List ℝ) (j : ℕ) : Prop :=
  j < values.length ∧ ∀ x ∈ values,
    if turn then x ≤ values[j]?.getD 0 else values[j]?.getD 0 ≤ x

private theorem headD_map_eq (v : ℕ → ℝ) (s : List ℕ) :
    v (s.headD 0) = (s.map v).headD (v 0) := by cases s <;> rfl

theorem rankStep_respects_values (v : ℕ → ℝ) (le : ℕ → ℕ → Bool)
    (hle : ∀ i j, le i j = true ↔ v i ≤ v j)
    (s t : List ℕ) (hst : s.map v = t.map v) (instruction : ℕ × ℕ) :
    (rankStep le s instruction).map v =
      (rankStep (realOrder v) t instruction).map v := by
  have ha : v (s.headD 0) = v (t.headD 0) := by
    rw [headD_map_eq v s, headD_map_eq v t, hst]
  have htail : s.tail.map v = t.tail.map v := by simpa using congrArg List.tail hst
  have hb : v (s.tail.headD 0) = v (t.tail.headD 0) := by
    rw [headD_map_eq v s.tail, headD_map_eq v t.tail, htail]
  have htail' : s.tail.tail.map v = t.tail.tail.map v := by
    simpa using congrArg List.tail htail
  unfold rankStep
  split_ifs with hi hi'
  · simpa only [List.map_cons, hst]
  all_goals
    simp only [List.map_cons, htail']
    congr 1
    have hreal : realOrder v (t.headD 0) (t.tail.headD 0) = true ↔
        v (s.headD 0) ≤ v (s.tail.headD 0) := by
      simp only [realOrder, decide_eq_true_eq, ← ha, ← hb]
    cases hs : le (s.headD 0) (s.tail.headD 0) <;>
      cases ht : realOrder v (t.headD 0) (t.tail.headD 0) <;>
      simp only [Bool.cond_false, Bool.cond_true]
    all_goals first
      | exact ha
      | exact hb
      | have h1 := (hle _ _).mp hs
        have h2 : ¬v (s.headD 0) ≤ v (s.tail.headD 0) := by
          intro h; have := hreal.mpr h; rw [ht] at this; contradiction
        exact (h2 h1).elim
      | have h1 := hreal.mp ht
        have h2 : ¬v (s.headD 0) ≤ v (s.tail.headD 0) := by
          intro h; have := (hle _ _).mpr h; rw [hs] at this; contradiction
        exact (h2 h1).elim

theorem rankEval_value (v : ℕ → ℝ) (le : ℕ → ℕ → Bool)
    (hle : ∀ i j, le i j = true ↔ v i ≤ v j) (program : RankProgram) :
    v (rankEval le program) = programValue v program := by
  have hh (P : RankProgram) (s t : List ℕ) (hst : s.map v = t.map v) :
      (P.foldl (rankStep le) s).map v =
        (P.foldl (rankStep (realOrder v)) t).map v := by
    induction P generalizing s t with
    | nil => exact hst
    | cons i P ih =>
        exact ih _ _ (rankStep_respects_values v le hle s t hst i)
  unfold programValue rankEval
  rw [headD_map_eq v (program.foldl (rankStep le) []),
    headD_map_eq v (program.foldl (rankStep (realOrder v)) []), hh program [] [] rfl]

theorem getD_map_at {A B : Type*} (f : A → B) (l : List A) (j : ℕ)
    (hj : j < l.length) (a : A) (b : B) :
    f (l[j]?.getD a) = (l.map f)[j]?.getD b := by
  rw [List.getElem?_map]
  cases he : l[j]? with
  | none => have hh := List.getElem?_eq_none_iff.mp he; omega
  | some x => rfl

theorem completeMoveList_correct (v : ℕ → ℝ) (le : ℕ → ℕ → Bool)
    (hle : ∀ i j, le i j = true ↔ v i ≤ v j) (turn : Bool)
    (programs : List RankProgram) (j : ℕ) :
    j ∈ completeMoveList le turn programs ↔
      OptimalIndex turn (programs.map (programValue v)) j := by
  classical
  have hv : (programs.map (rankEval le)).map v = programs.map (programValue v) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro P _
    exact rankEval_value v le hle P
  unfold completeMoveList OptimalIndex
  simp only [List.mem_filter, List.mem_range, List.length_map, List.all_eq_true]
  constructor
  · rintro ⟨hj, hall⟩
    refine ⟨hj, ?_⟩
    intro x hx
    rw [← hv] at hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    have hget : v ((programs.map (rankEval le))[j]?.getD 0) =
        (programs.map (programValue v))[j]?.getD 0 := by
      rw [← hv]
      exact getD_map_at v _ j (by simpa using hj) 0 0
    cases turn <;> simpa only [Bool.cond_false, Bool.cond_true, hle, hget,
      Bool.false_eq_true, Bool.true_eq, ite_false, ite_true] using hall r hr
  · rintro ⟨hj, hall⟩
    refine ⟨hj, ?_⟩
    intro r hr
    have hh := hall (v r) (hv ▸ List.mem_map.mpr ⟨r, hr, rfl⟩)
    have hget : v ((programs.map (rankEval le))[j]?.getD 0) =
        (programs.map (programValue v))[j]?.getD 0 := by
      rw [← hv]
      exact getD_map_at v _ j (by simpa using hj) 0 0
    cases turn <;> simpa only [Bool.cond_false, Bool.cond_true, hle, hget,
      Bool.false_eq_true, Bool.true_eq, ite_false, ite_true] using hh

end FactorGraphDebate.Effective
