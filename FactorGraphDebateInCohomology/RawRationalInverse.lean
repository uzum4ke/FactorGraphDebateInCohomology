module

public import FactorGraphDebateInCohomology.EffectivePrimitives

/-! # Effective reciprocal on redundant rational codes -/

@[expose] public section

namespace FactorGraphDebate.Effective.RawQ

def inv (q : RawQ) : RawQ :=
  if q.2.1 < q.1 then (q.denominator, 0, q.1 - q.2.1) else
    if q.1 < q.2.1 then (0, q.denominator, q.2.1 - q.1) else nat 0

def div (p q : RawQ) : RawQ := p.mul q.inv

@[simp] theorem real_inv (q : RawQ) : q.inv.real = q.real⁻¹ := by
  unfold inv
  split_ifs with hp hn
  · rw [real_mk _ _ _ (by omega)]
    simp only [Nat.cast_zero, sub_zero, Nat.cast_sub hp.le, real, inv_div]
  · rw [real_mk _ _ _ (by omega)]
    simp only [Nat.cast_zero, zero_sub, Nat.cast_sub hn.le, real, inv_div]
    rw [show (q.1 : ℝ) - q.2.1 = -((q.2.1 : ℝ) - q.1) by ring, div_neg]
    ring
  · have he : q.1 = q.2.1 := by omega
    rw [real_nat]
    simp only [Nat.cast_zero, real, he, sub_self, zero_div, inv_zero]

@[simp] theorem real_div (p q : RawQ) : (p.div q).real = p.real / q.real := by
  simp only [div, real_mul, real_inv, div_eq_mul_inv]

theorem primrec_inv : Primrec inv := by
  unfold inv
  apply Primrec.ite
    (Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd) Primrec.fst)
  · fun_prop
  · apply Primrec.ite
      (Primrec.nat_lt.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
    · fun_prop
    · exact Primrec.const (nat 0)

theorem primrec_div : Primrec₂ div :=
  primrec_mul.comp Primrec.fst (primrec_inv.comp Primrec.snd)

end FactorGraphDebate.Effective.RawQ
