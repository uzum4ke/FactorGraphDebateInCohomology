module

public import FactorGraphDebateInCohomology.FiniteRankPrograms
public import FactorGraphDebateInCohomology.NamedRealArithmetic

/-! # Min/max circuit semantics and stable evaluation at ties -/

@[expose] public section

namespace FactorGraphDebate.Effective

open Filter Topology

def evalStep {A : Type*} (v : ℕ → A) (mx mn : A → A → A)
    (s : List A) (i : ℕ × ℕ) : List A :=
  if i.1 = 0 then v i.2 :: s else
    (if i.1 = 1 then mx (s.headD (v 0)) (s.tail.headD (v 0))
      else mn (s.headD (v 0)) (s.tail.headD (v 0))) :: s.tail.tail

def circuitEval {A : Type*} (v : ℕ → A) (mx mn : A → A → A) (P : RankProgram) : A :=
  (P.foldl (evalStep v mx mn) []).headD (v 0)

private theorem map_headD {A B : Type*} (f : A → B) (s : List A) (a : A) :
    f (s.headD a) = (s.map f).headD (f a) := by cases s <;> rfl

theorem evalStep_map {A B : Type*} (f : A → B) (v : ℕ → A)
    (mx mn : A → A → A) (mx' mn' : B → B → B)
    (hmx : ∀ a b, f (mx a b) = mx' (f a) (f b))
    (hmn : ∀ a b, f (mn a b) = mn' (f a) (f b)) (s : List A) (i : ℕ × ℕ) :
    (evalStep v mx mn s i).map f = evalStep (f ∘ v) mx' mn' (s.map f) i := by
  unfold evalStep
  split_ifs
  · simp
  all_goals
    cases s with
    | nil => simp [Function.comp_apply, hmx, hmn]
    | cons a s =>
      cases s with
      | nil => simp [Function.comp_apply, hmx, hmn]
      | cons b s => simp [Function.comp_apply, hmx, hmn]

theorem circuitEval_map {A B : Type*} (f : A → B) (v : ℕ → A)
    (mx mn : A → A → A) (mx' mn' : B → B → B)
    (hmx : ∀ a b, f (mx a b) = mx' (f a) (f b))
    (hmn : ∀ a b, f (mn a b) = mn' (f a) (f b)) (P : RankProgram) :
    f (circuitEval v mx mn P) = circuitEval (f ∘ v) mx' mn' P := by
  have hh (Q : RankProgram) (s : List A) :
      (Q.foldl (evalStep v mx mn) s).map f =
        Q.foldl (evalStep (f ∘ v) mx' mn') (s.map f) := by
    induction Q generalizing s with
    | nil => rfl
    | cons i Q ih =>
      simpa only [List.foldl_cons, evalStep_map f v mx mn mx' mn' hmx hmn] using
        ih (evalStep v mx mn s i)
  unfold circuitEval
  rw [map_headD f, hh]
  rfl

theorem circuitEval_eq_programValue (v : ℕ → ℝ) (P : RankProgram) :
    circuitEval v Max.max Min.min P = programValue v P := by
  classical
  let mx : ℕ → ℕ → ℕ := fun a b => if v a ≤ v b then b else a
  let mn : ℕ → ℕ → ℕ := fun a b => if v a ≤ v b then a else b
  have hmx : ∀ a b, v (mx a b) = Max.max (v a) (v b) := by
    intro a b
    dsimp only [mx]
    split_ifs with h
    · exact (max_eq_right h).symm
    · exact (max_eq_left (le_of_not_ge h)).symm
  have hmn : ∀ a b, v (mn a b) = Min.min (v a) (v b) := by
    intro a b
    dsimp only [mn]
    split_ifs with h
    · exact (min_eq_left h).symm
    · exact (min_eq_right (le_of_not_ge h)).symm
  have hs : evalStep id mx mn = rankStep (realOrder v) := by
    funext s i
    simp only [evalStep, rankStep, mx, mn, realOrder, decide_eq_true_eq,
      Bool.cond_decide, id_eq]
  have hh := circuitEval_map v id mx mn Max.max Min.min hmx hmn P
  simpa only [Function.comp_id, circuitEval, hs, programValue, rankEval, id_eq] using hh.symm

inductive LatticeTerm where
  | leaf (i : ℕ)
  | sup (a b : LatticeTerm)
  | inf (a b : LatticeTerm)

def LatticeTerm.eval {A : Type*} (v : ℕ → A) (mx mn : A → A → A) : LatticeTerm → A
  | .leaf i => v i
  | .sup a b => mx (a.eval v mx mn) (b.eval v mx mn)
  | .inf a b => mn (a.eval v mx mn) (b.eval v mx mn)

def circuitTerm (P : RankProgram) : LatticeTerm :=
  circuitEval LatticeTerm.leaf LatticeTerm.sup LatticeTerm.inf P

theorem circuitTerm_eval {A : Type*} (v : ℕ → A) (mx mn : A → A → A) (P : RankProgram) :
    (circuitTerm P).eval v mx mn = circuitEval v mx mn P :=
  circuitEval_map (fun t => t.eval v mx mn) LatticeTerm.leaf LatticeTerm.sup
    LatticeTerm.inf mx mn (fun _ _ => rfl) (fun _ _ => rfl) P

theorem LatticeTerm.eval_mono (t : LatticeTerm) {v w : ℕ → ℝ} (h : ∀ i, v i ≤ w i) :
    t.eval v Max.max Min.min ≤ t.eval w Max.max Min.min := by
  induction t with
  | leaf i => exact h i
  | sup a b ha hb => exact max_le_max ha hb
  | inf a b ha hb => exact min_le_min ha hb

theorem circuitEval_mono {v w : ℕ → ℝ} (h : ∀ i, v i ≤ w i) (P : RankProgram) :
    circuitEval v Max.max Min.min P ≤ circuitEval w Max.max Min.min P := by
  rw [← circuitTerm_eval, ← circuitTerm_eval]
  exact LatticeTerm.eval_mono _ h

theorem LatticeTerm.eval_tendsto (t : LatticeTerm) {v : ℕ → ℕ → ℝ} {w : ℕ → ℝ}
    (h : ∀ i, Tendsto (fun n => v n i) atTop (𝓝 (w i))) :
    Tendsto (fun n => t.eval (v n) Max.max Min.min) atTop
      (𝓝 (t.eval w Max.max Min.min)) := by
  induction t with
  | leaf i => exact h i
  | sup a b ha hb => exact ha.max hb
  | inf a b ha hb => exact ha.min hb

theorem circuitEval_tendsto {v : ℕ → ℕ → ℝ} {w : ℕ → ℝ}
    (h : ∀ i, Tendsto (fun n => v n i) atTop (𝓝 (w i))) (P : RankProgram) :
    Tendsto (fun n => circuitEval (v n) Max.max Min.min P) atTop
      (𝓝 (circuitEval w Max.max Min.min P)) := by
  simpa only [circuitTerm_eval] using LatticeTerm.eval_tendsto (circuitTerm P) h

theorem circuitEval_raw_real (v : ℕ → RawQ) (P : RankProgram) :
    (circuitEval v RawQ.max RawQ.min P).real =
      circuitEval (fun i => (v i).real) Max.max Min.min P :=
  circuitEval_map RawQ.real v RawQ.max RawQ.min Max.max Min.min
    RawQ.real_max RawQ.real_min P

end FactorGraphDebate.Effective
