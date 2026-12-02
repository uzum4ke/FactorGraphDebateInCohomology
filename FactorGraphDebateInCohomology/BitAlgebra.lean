module

public import FactorGraphDebateInCohomology.Graph
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Binary signs and characters
-/

@[expose] public section

namespace FactorGraphDebate

@[simp] theorem bit_add_self (b : Bit) : b + b = 0 := by
  rcases bit_eq_zero_or_one b with rfl | rfl <;> decide

@[simp] theorem bit_neg (b : Bit) : -b = b := by
  rcases bit_eq_zero_or_one b with rfl | rfl <;> decide

@[simp] theorem bit_sub_eq_add (a b : Bit) : a - b = a + b := by
  rw [sub_eq_add_neg, bit_neg]

def spin (b : Bit) : ℝ := if b = 0 then 1 else -1

@[simp] theorem spin_zero : spin 0 = 1 := by simp [spin]
@[simp] theorem spin_one : spin 1 = -1 := by simp [spin]

@[simp] theorem spin_add (a b : Bit) : spin (a + b) = spin a * spin b := by
  rcases bit_eq_zero_or_one a with rfl | rfl <;>
    rcases bit_eq_zero_or_one b with rfl | rfl <;>
    simp only [bit_add_self, zero_add, add_zero, spin_zero, spin_one] <;> norm_num

@[simp] theorem spin_sq (b : Bit) : spin b ^ 2 = 1 := by
  rcases bit_eq_zero_or_one b with rfl | rfl <;> norm_num

@[simp] theorem spin_ne_zero (b : Bit) : spin b ≠ 0 := by
  rcases bit_eq_zero_or_one b with rfl | rfl <;> norm_num

@[simp] theorem spin_abs (b : Bit) : |spin b| = 1 := by
  rcases bit_eq_zero_or_one b with rfl | rfl <;> norm_num

@[simp] theorem spin_neg (b : Bit) : spin (-b) = spin b := by rw [bit_neg]

@[simp] theorem spin_sub (a b : Bit) : spin (a - b) = spin a * spin b := by
  rw [bit_sub_eq_add, spin_add]

theorem spin_injective : Function.Injective spin := by
  intro a b h
  rcases bit_eq_zero_or_one a with rfl | rfl <;>
    rcases bit_eq_zero_or_one b with rfl | rfl <;> first | rfl | norm_num at h

end FactorGraphDebate
