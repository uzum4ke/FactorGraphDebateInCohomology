module

public import FactorGraphDebateInCohomology.CauchyNames

/-! # Effective arithmetic and lattice operations on fast Cauchy names -/

@[expose] public section

namespace FactorGraphDebate.Effective

theorem epsilon_succ (n : ℕ) : 2 * epsilon (n + 1) = epsilon n := by
  unfold epsilon
  rw [pow_succ, mul_inv_rev]
  ring

def nameNeg (q : ℕ → RawQ) (n : ℕ) : RawQ := (q n).neg
def nameAdd (q r : ℕ → RawQ) (n : ℕ) : RawQ := (q (n + 1)).add (r (n + 1))
def nameSub (q r : ℕ → RawQ) (n : ℕ) : RawQ := (q (n + 1)).sub (r (n + 1))
def nameMax (q r : ℕ → RawQ) (n : ℕ) : RawQ := (q n).max (r n)
def nameMin (q r : ℕ → RawQ) (n : ℕ) : RawQ := (q n).min (r n)

theorem Names.neg {q : ℕ → RawQ} {x : ℝ} (hq : Names q x) : Names (nameNeg q) (-x) := by
  intro n
  simpa only [nameNeg, RawQ.real_neg, neg_sub_neg, abs_sub_comm] using hq n

theorem Names.add {q r : ℕ → RawQ} {x y : ℝ} (hq : Names q x) (hr : Names r y) :
    Names (nameAdd q r) (x + y) := by
  intro n
  rw [nameAdd, RawQ.real_add]
  have hh := abs_add_le ((q (n + 1)).real - x) ((r (n + 1)).real - y)
  have he : (q (n + 1)).real + (r (n + 1)).real - (x + y) =
      ((q (n + 1)).real - x) + ((r (n + 1)).real - y) := by ring
  rw [he]
  linarith [hq (n + 1), hr (n + 1), epsilon_succ n]

theorem Names.sub {q r : ℕ → RawQ} {x y : ℝ} (hq : Names q x) (hr : Names r y) :
    Names (nameSub q r) (x - y) := by
  intro n
  have hh := hq.add hr.neg n
  simpa only [nameAdd, nameSub, nameNeg, RawQ.sub, sub_eq_add_neg] using hh

theorem Names.max {q r : ℕ → RawQ} {x y : ℝ} (hq : Names q x) (hr : Names r y) :
    Names (nameMax q r) (Max.max x y) := by
  intro n
  rw [nameMax, RawQ.real_max]
  have hq' := abs_le.mp (hq n)
  have hr' := abs_le.mp (hr n)
  apply abs_le.mpr
  constructor
  · have hh : Max.max x y ≤ Max.max (q n).real (r n).real + epsilon n := by
      apply max_le
      · linarith [le_max_left (q n).real (r n).real]
      · linarith [le_max_right (q n).real (r n).real]
    linarith
  · have hh : Max.max (q n).real (r n).real ≤ Max.max x y + epsilon n := by
      apply max_le
      · linarith [le_max_left x y]
      · linarith [le_max_right x y]
    linarith

theorem Names.min {q r : ℕ → RawQ} {x y : ℝ} (hq : Names q x) (hr : Names r y) :
    Names (nameMin q r) (Min.min x y) := by
  intro n
  rw [nameMin, RawQ.real_min]
  have hq' := abs_le.mp (hq n)
  have hr' := abs_le.mp (hr n)
  apply abs_le.mpr
  constructor
  · have hh : Min.min x y - epsilon n ≤ Min.min (q n).real (r n).real := by
      apply le_min
      · linarith [min_le_left x y]
      · linarith [min_le_right x y]
    linarith
  · have hh : Min.min (q n).real (r n).real ≤ Min.min x y + epsilon n := by
      have ha : Min.min (q n).real (r n).real - epsilon n ≤ Min.min x y := by
        apply le_min
        · linarith [min_le_left (q n).real (r n).real]
        · linarith [min_le_right (q n).real (r n).real]
      linarith
    linarith

theorem Names.constant (q : RawQ) : Names (fun _ => q) q.real := by
  intro n
  simpa only [sub_self, abs_zero] using (epsilon_pos n).le

end FactorGraphDebate.Effective
