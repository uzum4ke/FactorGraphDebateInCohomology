module

public import FactorGraphDebateInCohomology.MaskedModels
public import FactorGraphDebateInCohomology.GameOrderPattern
public import FactorGraphDebateInCohomology.BitAlgebra

/-! # Original positive factor tables realizing arbitrarily many independent ties -/

@[expose] public section

namespace FactorGraphDebate

namespace FactorModel

variable {V E : Type*} [Fintype V] [Fintype E] (M : FactorModel V E)

theorem odds_eq_of_target_only (r : ℝ)
    (h0 : ∀ s : V → Bit, s M.target = 0 → M.assignmentWeight s = r)
    (h1 : ∀ s : V → Bit, s M.target = 1 → M.assignmentWeight s = 1) : M.odds = r := by
  classical
  let : DecidableEq V := Classical.decEq _
  let one : V → Bit := fun _ => 1
  have hpart : M.partition 0 = r * M.partition 1 := by
    unfold partition
    rw [← Equiv.sum_comp (Equiv.addRight one)
      (fun s => if s M.target = 0 then M.assignmentWeight s else 0), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    change (if (s + one) M.target = 0 then M.assignmentWeight (s + one) else 0) = _
    rcases bit_eq_zero_or_one (s M.target) with hs | hs
    · have hflip : (s + one) M.target = 1 := by simp only [Pi.add_apply, one, hs, zero_add]
      simp only [hflip, one_ne_zero, ite_false, hs, zero_ne_one, mul_zero]
    · have hflip : (s + one) M.target = 0 := by simp only [Pi.add_apply, one, hs, bit_add_self]
      simp only [hflip, ite_true, hs, h0 _ hflip, h1 _ hs, mul_one]
  rw [odds, hpart]
  exact mul_div_cancel_right₀ r (M.partition_pos 1).ne'

end FactorModel

namespace Effective

def starVariable {k : ℕ} (j : Fin k) : Fin (k + 3) := ⟨j.val + 3, by omega⟩

def tieStar (k : ℕ) (r : Fin k → ℝ) (hr : ∀ j, 0 < r j) :
    FactorModel (Fin (k + 3)) (Fin k) where
  graph := {
    src := fun _ => 0
    dst := starVariable
    loopless := by intro e he; have hh := congrArg Fin.val he; dsimp [starVariable] at hh; omega
    simple := by
      intro e f hf
      rcases hf with hf | hf
      · apply Fin.ext
        have hh := congrArg Fin.val hf.2
        dsimp [starVariable] at hh
        omega
      · have hh := congrArg Fin.val hf.1
        dsimp [starVariable] at hh
        omega }
  target := 0
  unary _ _ := 1
  pair e i _ := if i = 0 then r e else 1
  unary_pos := by intros; exact zero_lt_one
  pair_pos := by intro e i j; split_ifs; exact hr e; exact zero_lt_one

theorem tieStar_transcriptOdds (k : ℕ) (r : Fin k → ℝ) (hr : ∀ j, 0 < r j)
    (S : (tieStar k r hr).Transcript) :
    (tieStar k r hr).transcriptOdds S =
      ∏ j, if starVariable j ∈ S.val then r j else 1 := by
  classical
  have ht : (0 : Fin (k + 3)) ∈ S.val := S.property
  rw [← FactorModel.masked_odds]
  apply FactorModel.odds_eq_of_target_only
  · intro s hs
    change s 0 = 0 at hs
    simp [FactorModel.assignmentWeight, FactorModel.masked, tieStar, hs, ht]
  · intro s hs
    change s 0 = 1 at hs
    simp [FactorModel.assignmentWeight, FactorModel.masked, tieStar, hs, ht]

def tieHistory (k : ℕ) (r : Fin k → ℝ) (hr : ∀ j, 0 < r j) :
    (tieStar k r hr).Transcript := ⟨{0, 1}, by simp [tieStar]⟩

theorem tieStar_dummy_odds (k : ℕ) (r : Fin k → ℝ) (hr : ∀ j, 0 < r j) :
    (tieStar k r hr).transcriptOdds
      (RevelationGame.reveal (tieStar k r hr).target (tieHistory k r hr) 2) = 1 := by
  classical
  rw [tieStar_transcriptOdds]
  apply Finset.prod_eq_one
  intro j _
  apply ite_eq_right
  intro hm
  simp only [RevelationGame.reveal, tieHistory, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with hm | hm | hm <;>
    have hh := congrArg Fin.val hm <;>
    simp only [starVariable, Fin.val_zero, Fin.val_one, Fin.val_two] at hh <;> omega

theorem tieStar_parameter_odds (k : ℕ) (r : Fin k → ℝ) (hr : ∀ j, 0 < r j) (j : Fin k) :
    (tieStar k r hr).transcriptOdds
      (RevelationGame.reveal (tieStar k r hr).target (tieHistory k r hr) (starVariable j)) = r j := by
  classical
  rw [tieStar_transcriptOdds]
  have hmem (e : Fin k) : starVariable e ∈
      (RevelationGame.reveal (tieStar k r hr).target
        (tieHistory k r hr) (starVariable j)).val ↔ e = j := by
    simp only [RevelationGame.reveal, tieHistory, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h | h)
      · apply Fin.ext
        have hh := congrArg Fin.val h
        dsimp [starVariable] at hh
        omega
      · have hh := congrArg Fin.val h
        simp only [starVariable, Fin.val_zero] at hh
        omega
      · have hh := congrArg Fin.val h
        simp only [starVariable, Fin.val_one] at hh
        omega
    · rintro rfl; exact Or.inl rfl
  rw [Finset.prod_eq_single j]
  · rw [ite_eq_left ((hmem j).mpr rfl)]
  · intro e he hne
    exact ite_eq_right (fun h => hne ((hmem e).mp h))
  · simp

theorem tieStar_legal (k : ℕ) (r : Fin k → ℝ) (hr : ∀ j, 0 < r j) :
    RevelationGame.Legal (V := Fin (k + 3)) 1 := by
  simp only [RevelationGame.Legal, Fintype.card_fin]
  omega

end Effective
end FactorGraphDebate
