module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! # Rational functions with rational coefficients and no positive poles -/

@[expose] public section

namespace FactorGraphDebate

noncomputable def rationalEval (p : Polynomial ℚ) (r : ℝ) : ℝ :=
  Polynomial.eval₂RingHom (Rat.castHom ℝ) r p

def IsRationalOnPositive (f : ℝ → ℝ) : Prop :=
  ∃ p q : Polynomial ℚ, (∀ r, 0 < r → rationalEval q r ≠ 0) ∧
    ∀ r, 0 < r → f r = rationalEval p r / rationalEval q r

namespace IsRationalOnPositive

theorem const (c : ℚ) : IsRationalOnPositive (fun _ : ℝ => (c : ℝ)) := by
  refine ⟨Polynomial.C c, 1, ?_, ?_⟩ <;> simp [rationalEval]

theorem id : IsRationalOnPositive (fun r : ℝ => r) := by
  refine ⟨Polynomial.X, 1, ?_, ?_⟩ <;> simp [rationalEval]

theorem congr {f g : ℝ → ℝ} (hf : IsRationalOnPositive f)
    (h : ∀ r, 0 < r → g r = f r) : IsRationalOnPositive g := by
  obtain ⟨p, q, hq, hp⟩ := hf
  exact ⟨p, q, hq, fun r hr => (h r hr).trans (hp r hr)⟩

theorem add {f g : ℝ → ℝ} (hf : IsRationalOnPositive f) (hg : IsRationalOnPositive g) :
    IsRationalOnPositive (fun r => f r + g r) := by
  obtain ⟨p, q, hq, hp⟩ := hf
  obtain ⟨a, b, hb, ha⟩ := hg
  refine ⟨p * b + a * q, q * b, ?_, ?_⟩
  · intro r hr
    simpa only [rationalEval, map_mul] using mul_ne_zero (hq r hr) (hb r hr)
  · intro r hr
    dsimp only
    rw [hp r hr, ha r hr]
    change rationalEval p r / rationalEval q r + rationalEval a r / rationalEval b r = _
    simpa only [rationalEval, map_mul, map_add, mul_comm] using
      (div_add_div (rationalEval p r) (rationalEval a r) (hq r hr) (hb r hr))

theorem neg {f : ℝ → ℝ} (hf : IsRationalOnPositive f) :
    IsRationalOnPositive (fun r => -f r) := by
  obtain ⟨p, q, hq, hp⟩ := hf
  refine ⟨-p, q, hq, ?_⟩
  intro r hr
  dsimp only
  rw [hp r hr]
  simp only [rationalEval, map_neg]
  ring

theorem sub {f g : ℝ → ℝ} (hf : IsRationalOnPositive f) (hg : IsRationalOnPositive g) :
    IsRationalOnPositive (fun r => f r - g r) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem mul {f g : ℝ → ℝ} (hf : IsRationalOnPositive f) (hg : IsRationalOnPositive g) :
    IsRationalOnPositive (fun r => f r * g r) := by
  obtain ⟨p, q, hq, hp⟩ := hf
  obtain ⟨a, b, hb, ha⟩ := hg
  refine ⟨p * a, q * b, ?_, ?_⟩
  · intro r hr
    simpa only [rationalEval, map_mul] using mul_ne_zero (hq r hr) (hb r hr)
  · intro r hr
    dsimp only
    rw [hp r hr, ha r hr]
    simp only [rationalEval, map_mul]
    exact div_mul_div_comm _ _ _ _

theorem inv {f : ℝ → ℝ} (hf : IsRationalOnPositive f) (hfn : ∀ r, 0 < r → f r ≠ 0) :
    IsRationalOnPositive (fun r => (f r)⁻¹) := by
  obtain ⟨p, q, hq, hp⟩ := hf
  refine ⟨q, p, ?_, ?_⟩
  · intro r hr hzero
    apply hfn r hr
    rw [hp r hr, hzero, zero_div]
  · intro r hr
    dsimp only
    rw [hp r hr, inv_div]

theorem div {f g : ℝ → ℝ} (hf : IsRationalOnPositive f) (hg : IsRationalOnPositive g)
    (hgn : ∀ r, 0 < r → g r ≠ 0) : IsRationalOnPositive (fun r => f r / g r) := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv hgn)

theorem finset_sum {I : Type*} (s : Finset I) (f : I → ℝ → ℝ)
    (hf : ∀ i ∈ s, IsRationalOnPositive (f i)) :
    IsRationalOnPositive (fun r => ∑ i ∈ s, f i r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | @insert i s hi ih =>
      simpa only [Finset.sum_insert hi] using
        (hf i (Finset.mem_insert_self _ _)).add (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem finset_prod {I : Type*} (s : Finset I) (f : I → ℝ → ℝ)
    (hf : ∀ i ∈ s, IsRationalOnPositive (f i)) :
    IsRationalOnPositive (fun r => ∏ i ∈ s, f i r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 1
  | @insert i s hi ih =>
      simpa only [Finset.prod_insert hi] using
        (hf i (Finset.mem_insert_self _ _)).mul (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem exists_rat_value {f : ℝ → ℝ} (hf : IsRationalOnPositive f) (r : ℚ) (hr : 0 < r) :
    ∃ q : ℚ, f (r : ℝ) = q := by
  obtain ⟨p, q, _, hp⟩ := hf
  have he (a : Polynomial ℚ) : rationalEval a (r : ℝ) = (a.eval r : ℚ) := by
    exact Polynomial.eval₂_at_apply (p := a) (Rat.castHom ℝ) r
  refine ⟨p.eval r / q.eval r, ?_⟩
  rw [hp r (by exact_mod_cast hr), he p, he q, Rat.cast_div]

end IsRationalOnPositive
end FactorGraphDebate
