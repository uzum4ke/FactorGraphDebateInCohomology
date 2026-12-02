module

public import Mathlib.Computability.Primrec.List
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

/-! # An effective rational encoding using three natural numbers

`(a,b,d)` denotes `(a-b)/max(1,d)`. Redundant encodings avoid assuming
computability of rational normalization. Every machine operation below
uses only primitive recursive arithmetic on natural numbers.
-/

@[expose] public section

namespace FactorGraphDebate.Effective

abbrev RawQ := ℕ × ℕ × ℕ

namespace RawQ

def denominator (q : RawQ) : ℕ := max 1 q.2.2

noncomputable def real (q : RawQ) : ℝ := ((q.1 : ℝ) - q.2.1) / q.denominator

def nat (n : ℕ) : RawQ := (n, 0, 1)
def neg (q : RawQ) : RawQ := (q.2.1, q.1, q.denominator)
def add (p q : RawQ) : RawQ :=
  (p.1 * q.denominator + q.1 * p.denominator,
    p.2.1 * q.denominator + q.2.1 * p.denominator, p.denominator * q.denominator)
def sub (p q : RawQ) : RawQ := p.add q.neg
def mul (p q : RawQ) : RawQ :=
  (p.1 * q.1 + p.2.1 * q.2.1, p.1 * q.2.1 + p.2.1 * q.1,
    p.denominator * q.denominator)
def le (p q : RawQ) : Prop :=
  p.1 * q.denominator + q.2.1 * p.denominator ≤
    q.1 * p.denominator + p.2.1 * q.denominator
def lt (p q : RawQ) : Prop := q.1 * p.denominator + p.2.1 * q.denominator >
    p.1 * q.denominator + q.2.1 * p.denominator
instance (p q : RawQ) : Decidable (p.le q) := inferInstanceAs (Decidable (_ ≤ _))
instance (p q : RawQ) : Decidable (p.lt q) := inferInstanceAs (Decidable (_ < _))
def min (p q : RawQ) : RawQ := if p.le q then p else q
def max (p q : RawQ) : RawQ := if p.le q then q else p
def abs (p : RawQ) : RawQ := if (nat 0).le p then p else p.neg
def dyadic (n : ℕ) : RawQ := (1, 0, 2 ^ n)

theorem denominator_pos (q : RawQ) : 0 < q.denominator := by
  exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

theorem real_mk (a b d : ℕ) (hd : 1 ≤ d) :
    real (a, b, d) = ((a : ℝ) - b) / d := by
  simp only [real, denominator, max_eq_right hd]

@[simp] theorem real_nat (n : ℕ) : (nat n).real = n := by simp [real, nat, denominator]

@[simp] theorem real_neg (q : RawQ) : q.neg.real = -q.real := by
  rw [neg, real_mk _ _ _ (Nat.one_le_iff_ne_zero.mpr q.denominator_pos.ne')]
  unfold real
  ring

@[simp] theorem real_add (p q : RawQ) : (p.add q).real = p.real + q.real := by
  have hp : 0 < (p.denominator : ℝ) := by exact_mod_cast p.denominator_pos
  have hq : 0 < (q.denominator : ℝ) := by exact_mod_cast q.denominator_pos
  rw [add, real_mk _ _ _ (by nlinarith [p.denominator_pos, q.denominator_pos])]
  simp only [Nat.cast_add, Nat.cast_mul, real]
  field_simp
  <;> ring

@[simp] theorem real_sub (p q : RawQ) : (p.sub q).real = p.real - q.real := by
  simp only [sub, real_add, real_neg, sub_eq_add_neg]

@[simp] theorem real_mul (p q : RawQ) : (p.mul q).real = p.real * q.real := by
  rw [mul, real_mk _ _ _ (by nlinarith [p.denominator_pos, q.denominator_pos])]
  simp only [Nat.cast_add, Nat.cast_mul, real]
  ring

theorem le_iff (p q : RawQ) : p.le q ↔ p.real ≤ q.real := by
  have hp : 0 < (p.denominator : ℝ) := by exact_mod_cast p.denominator_pos
  have hq : 0 < (q.denominator : ℝ) := by exact_mod_cast q.denominator_pos
  rw [real, real, div_le_div_iff₀ hp hq]
  unfold le
  constructor <;> intro h
  · have hh : (p.1 : ℝ) * q.denominator + q.2.1 * p.denominator ≤
        q.1 * p.denominator + p.2.1 * q.denominator := by exact_mod_cast h
    nlinarith
  · exact_mod_cast (show (p.1 : ℝ) * q.denominator + q.2.1 * p.denominator ≤
        q.1 * p.denominator + p.2.1 * q.denominator by nlinarith)

theorem lt_iff (p q : RawQ) : p.lt q ↔ p.real < q.real := by
  have h : p.lt q ↔ ¬q.le p := by unfold lt le; omega
  rw [h, q.le_iff, not_le]

@[simp] theorem real_min (p q : RawQ) : (p.min q).real = Min.min p.real q.real := by
  unfold min
  split_ifs with h
  · exact (min_eq_left ((p.le_iff q).mp h)).symm
  · exact (min_eq_right (le_of_not_ge (fun hh => h ((p.le_iff q).mpr hh)))).symm

@[simp] theorem real_max (p q : RawQ) : (p.max q).real = Max.max p.real q.real := by
  unfold max
  split_ifs with h
  · exact (max_eq_right ((p.le_iff q).mp h)).symm
  · exact (max_eq_left (le_of_not_ge (fun hh => h ((p.le_iff q).mpr hh)))).symm

@[simp] theorem real_abs (p : RawQ) : p.abs.real = |p.real| := by
  unfold abs
  split_ifs with h
  · exact (abs_of_nonneg (by simpa using ((nat 0).le_iff p).mp h)).symm
  · rw [real_neg, abs_of_neg (by
      have hh := not_le.mp (fun hh => h (((nat 0).le_iff p).mpr (by simpa using hh)))
      exact hh)]

@[simp] theorem real_dyadic (n : ℕ) : (dyadic n).real = ((2 : ℝ) ^ n)⁻¹ := by
  rw [dyadic, real_mk _ _ _ (Nat.one_le_two_pow)]
  simp

theorem primrec_denominator : Primrec denominator :=
  Primrec.nat_max.comp (Primrec.const 1) (Primrec.snd.comp Primrec.snd)

theorem primrec_nat : Primrec nat :=
  Primrec.id.pair ((Primrec.const 0).pair (Primrec.const 1))

theorem primrec_neg : Primrec neg :=
  (Primrec.fst.comp Primrec.snd).pair (Primrec.fst.pair primrec_denominator)

theorem primrec_add : Primrec₂ add := by
  unfold add
  apply Primrec.pair
  · exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst)
      (primrec_denominator.comp Primrec.snd))
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd)
        (primrec_denominator.comp Primrec.fst))
  · apply Primrec.pair
    · exact Primrec.nat_add.comp (Primrec.nat_mul.comp
        (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        (primrec_denominator.comp Primrec.snd))
        (Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
          (primrec_denominator.comp Primrec.fst))
    · exact Primrec.nat_mul.comp (primrec_denominator.comp Primrec.fst)
        (primrec_denominator.comp Primrec.snd)

end RawQ
end FactorGraphDebate.Effective
