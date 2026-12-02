module

public import FactorGraphDebateInCohomology.BitAlgebra
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Tactic.Linarith

/-!
# The finite binary Fourier characters and their orthogonality
-/

@[expose] public section

namespace FactorGraphDebate

variable {V : Type*} [Fintype V]

def character (a s : V → Bit) : ℝ := spin (∑ v, a v * s v)

@[simp] theorem character_zero (s : V → Bit) : character 0 s = 1 := by simp [character]

@[simp] theorem character_add_left (a b s : V → Bit) :
    character (a + b) s = character a s * character b s := by
  simp only [character, Pi.add_apply, add_mul, Finset.sum_add_distrib, spin_add]

@[simp] theorem character_add_right (a s t : V → Bit) :
    character a (s + t) = character a s * character a t := by
  simp only [character, Pi.add_apply, mul_add, Finset.sum_add_distrib, spin_add]

open Classical in
@[simp] theorem character_single (a : V → Bit) (v : V) (b : Bit) :
    character a (Pi.single v b) = spin (a v * b) := by
  simp [character, Pi.single_apply]

open Classical in
@[simp] theorem character_single_left (s : V → Bit) (v : V) (b : Bit) :
    character (Pi.single v b) s = spin (b * s v) := by
  simp [character, Pi.single_apply]

open Classical in
/-- Orthogonality of all characters of the binary assignment group. -/
theorem sum_character (a : V → Bit) :
    (∑ s : V → Bit, character a s) = if a = 0 then (2 : ℝ) ^ Fintype.card V else 0 := by
  classical
  let : DecidableEq V := Classical.decEq _
  by_cases ha : a = 0
  · subst a
    simp [Fintype.card_fun, Bit]
  · obtain ⟨v, hv⟩ : ∃ v, a v ≠ 0 := by
      by_contra! h
      exact ha (funext h)
    have hv1 : a v = 1 := (bit_eq_zero_or_one (a v)).resolve_left hv
    let b : V → Bit := Pi.single v 1
    have hsign (s : V → Bit) : character a ((Equiv.addRight b) s) = -character a s := by
      have happly : (Equiv.addRight b) s = s + b := rfl
      rw [happly, character_add_right]
      have hb : character a b = -1 := by simp only [b, character_single, hv1, one_mul, spin_one]
      rw [hb, mul_neg_one]
    have h : (∑ s : V → Bit, character a s) = -(∑ s : V → Bit, character a s) := by
      calc
        _ = ∑ s : V → Bit, character a ((Equiv.addRight b) s) :=
          (Equiv.sum_comp (Equiv.addRight b) (fun s => character a s)).symm
        _ = ∑ s : V → Bit, -character a s := by
          apply Finset.sum_congr rfl
          intro s _
          exact hsign s
        _ = _ := by rw [Finset.sum_neg_distrib]

    rw [ite_eq_right ha]
    linarith

end FactorGraphDebate
