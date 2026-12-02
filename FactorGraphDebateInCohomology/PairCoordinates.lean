module

public import FactorGraphDebateInCohomology.FactorModel
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-! # The three positive comparison coordinates of a binary pair table -/

@[expose] public section

namespace FactorGraphDebate

structure PairCoordinates where
  a : ℝ
  b : ℝ
  c : ℝ
  a_pos : 0 < a
  b_pos : 0 < b
  c_pos : 0 < c

def bitWeight (z : ℝ) (i : Bit) : ℝ := if i = 0 then 1 else z

@[simp] lemma bitWeight_zero (z : ℝ) : bitWeight z 0 = 1 := by simp [bitWeight]
@[simp] lemma bitWeight_one (z : ℝ) : bitWeight z 1 = z := by simp [bitWeight]

lemma bitWeight_pos {z : ℝ} (hz : 0 < z) (i : Bit) : 0 < bitWeight z i := by
  unfold bitWeight
  split_ifs <;> positivity

namespace PairCoordinates

def table (C : PairCoordinates) (i j : Bit) : ℝ :=
  bitWeight C.a i * bitWeight C.b j * bitWeight C.c (j - i)

@[simp] lemma table_zero_zero (C : PairCoordinates) : C.table 0 0 = 1 := by simp [table]
@[simp] lemma table_zero_one (C : PairCoordinates) : C.table 0 1 = C.b * C.c := by simp [table]
@[simp] lemma table_one_zero (C : PairCoordinates) : C.table 1 0 = C.a * C.c := by
  norm_num [table, bitWeight]
@[simp] lemma table_one_one (C : PairCoordinates) : C.table 1 1 = C.a * C.b := by simp [table]

/-- Construct the coordinates from the normalized entries `(1,p,q,r)`. -/
noncomputable def ofNormalized (p q r : ℝ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    PairCoordinates where
  a := Real.sqrt (q * r / p)
  b := r / Real.sqrt (q * r / p)
  c := q / Real.sqrt (q * r / p)
  a_pos := Real.sqrt_pos.2 (div_pos (mul_pos hq hr) hp)
  b_pos := div_pos hr (Real.sqrt_pos.2 (div_pos (mul_pos hq hr) hp))
  c_pos := div_pos hq (Real.sqrt_pos.2 (div_pos (mul_pos hq hr) hp))

lemma ofNormalized_ab (p q r : ℝ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    (ofNormalized p q r hp hq hr).a * (ofNormalized p q r hp hq hr).b = r := by
  dsimp [ofNormalized]
  exact mul_div_cancel₀ _ (ne_of_gt (Real.sqrt_pos.2 (div_pos (mul_pos hq hr) hp)))

lemma ofNormalized_ac (p q r : ℝ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    (ofNormalized p q r hp hq hr).a * (ofNormalized p q r hp hq hr).c = q := by
  dsimp [ofNormalized]
  exact mul_div_cancel₀ _ (ne_of_gt (Real.sqrt_pos.2 (div_pos (mul_pos hq hr) hp)))

lemma ofNormalized_bc (p q r : ℝ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    (ofNormalized p q r hp hq hr).b * (ofNormalized p q r hp hq hr).c = p := by
  have hs := Real.sq_sqrt (le_of_lt (div_pos (mul_pos hq hr) hp))
  have hn : Real.sqrt (q * r / p) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 (div_pos (mul_pos hq hr) hp))
  dsimp [ofNormalized]
  rw [div_mul_div_comm, ← sq, hs]
  field_simp

@[ext] lemma ext {C D : PairCoordinates} (ha : C.a = D.a) (hb : C.b = D.b)
    (hc : C.c = D.c) : C = D := by
  cases C
  cases D
  simp_all

/-- Positivity makes the three comparison coordinates unique. -/
lemma eq_of_products_eq (C D : PairCoordinates)
    (hbc : C.b * C.c = D.b * D.c) (hac : C.a * C.c = D.a * D.c)
    (hab : C.a * C.b = D.a * D.b) : C = D := by
  have ha2 : C.a ^ 2 = D.a ^ 2 := by
    have h : C.a ^ 2 * (C.b * C.c) = D.a ^ 2 * (C.b * C.c) := by
      calc
        _ = (C.a * C.b) * (C.a * C.c) := by ring
        _ = (D.a * D.b) * (D.a * D.c) := by rw [hab, hac]
        _ = D.a ^ 2 * (C.b * C.c) := by rw [hbc]; ring
    exact mul_right_cancel₀ (ne_of_gt (mul_pos C.b_pos C.c_pos)) h
  have ha : C.a = D.a := by nlinarith [C.a_pos, D.a_pos]
  apply ext ha
  · exact mul_left_cancel₀ (ne_of_gt D.a_pos) (by simpa [ha] using hab)
  · exact mul_left_cancel₀ (ne_of_gt D.a_pos) (by simpa [ha] using hac)

lemma table_injective : Function.Injective PairCoordinates.table := by
  intro C D h
  apply eq_of_products_eq C D
  · simpa using congrFun (congrFun h 0) 1
  · simpa using congrFun (congrFun h 1) 0
  · simpa using congrFun (congrFun h 1) 1

/-- Normalization followed by coordinate recovery is the identity. -/
theorem ofNormalized_products (C : PairCoordinates) :
    ofNormalized (C.b * C.c) (C.a * C.c) (C.a * C.b)
      (mul_pos C.b_pos C.c_pos) (mul_pos C.a_pos C.c_pos)
      (mul_pos C.a_pos C.b_pos) = C := by
  apply eq_of_products_eq
  · exact ofNormalized_bc _ _ _ _ _ _
  · exact ofNormalized_ac _ _ _ _ _ _
  · exact ofNormalized_ab _ _ _ _ _ _

end PairCoordinates

namespace FactorModel

variable {V E : Type*} (M : FactorModel V E)

noncomputable def pairCoordinates (e : E) : PairCoordinates :=
  PairCoordinates.ofNormalized
    (M.pair e 0 1 / M.pair e 0 0) (M.pair e 1 0 / M.pair e 0 0)
    (M.pair e 1 1 / M.pair e 0 0)
    (div_pos (M.pair_pos e 0 1) (M.pair_pos e 0 0))
    (div_pos (M.pair_pos e 1 0) (M.pair_pos e 0 0))
    (div_pos (M.pair_pos e 1 1) (M.pair_pos e 0 0))

lemma pair_eq_comparisons (e : E) (i j : Bit) :
    M.pair e i j = M.pair e 0 0 * (M.pairCoordinates e).table i j := by
  have h00 : M.pair e 0 0 ≠ 0 := ne_of_gt (M.pair_pos e 0 0)
  rcases bit_eq_zero_or_one i with rfl | rfl <;>
    rcases bit_eq_zero_or_one j with rfl | rfl
  · simp
  · rw [PairCoordinates.table_zero_one, pairCoordinates, PairCoordinates.ofNormalized_bc]
    exact (mul_div_cancel₀ _ h00).symm
  · rw [PairCoordinates.table_one_zero, pairCoordinates, PairCoordinates.ofNormalized_ac]
    exact (mul_div_cancel₀ _ h00).symm
  · rw [PairCoordinates.table_one_one, pairCoordinates, PairCoordinates.ofNormalized_ab]
    exact (mul_div_cancel₀ _ h00).symm

theorem pairCoordinates_unique (e : E) (C : PairCoordinates)
    (h : ∀ i j, M.pair e i j = M.pair e 0 0 * C.table i j) :
    M.pairCoordinates e = C := by
  apply PairCoordinates.table_injective
  funext i j
  apply mul_left_cancel₀ (ne_of_gt (M.pair_pos e 0 0))
  exact (M.pair_eq_comparisons e i j).symm.trans (h i j)

end FactorModel
end FactorGraphDebate
