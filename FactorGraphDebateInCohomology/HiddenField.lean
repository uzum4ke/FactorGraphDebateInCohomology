module

public import FactorGraphDebateInCohomology.Examples
public import Mathlib.Tactic.Linarith

/-! # The exact hidden-field reversal threshold -/

@[expose] public section

namespace FactorGraphDebate.Examples

open FactorModel

def hiddenField (r : ℝ) (hr : 0 < r) : FactorModel Bool Unit where
  graph := opening.graph
  target := false
  unary v i := if v then (if i = 0 then 3 else 1) else (if i = 0 then r else 1)
  pair := opening.pair
  unary_pos := by
    intro v i
    cases v <;> dsimp <;> split_ifs <;> first | exact hr | norm_num
  pair_pos := opening.pair_pos

private def assignments : (Bool → Bit) ≃ Bit × Bit where
  toFun s := (s false, s true)
  invFun p b := if b then p.2 else p.1
  left_inv s := by funext b; cases b <;> rfl
  right_inv p := by cases p; rfl

theorem hiddenField_partitions (r : ℝ) (hr : 0 < r) :
    (hiddenField r hr).partition 0 = 10 * r ∧ (hiddenField r hr).partition 1 = 6 := by
  classical
  let : DecidableEq Bool := Classical.decEq _
  constructor <;> unfold partition
  all_goals
    rw [← assignments.symm.sum_comp
      (fun s => if s (hiddenField r hr).target = _ then
        (hiddenField r hr).assignmentWeight s else 0), Fintype.sum_prod_type, sum_bit]
    norm_num [sum_bit, assignments, assignmentWeight, hiddenField, opening, Fintype.prod_bool]
    <;> ring

theorem hiddenField_full_odds (r : ℝ) (hr : 0 < r) :
    (hiddenField r hr).odds = 5 * r / 3 := by
  rw [odds, (hiddenField_partitions r hr).1, (hiddenField_partitions r hr).2]
  ring

def hiddenFieldSingleton (r : ℝ) (hr : 0 < r) : (hiddenField r hr).Transcript :=
  ⟨{false}, by simp [hiddenField]⟩

theorem hiddenField_singleton_odds (r : ℝ) (hr : 0 < r) :
    (hiddenField r hr).transcriptOdds (hiddenFieldSingleton r hr) = r := by
  let : Unique (hiddenFieldSingleton r hr).val :=
    { default := ⟨false, by simp [hiddenFieldSingleton]⟩
      uniq v := by apply Subtype.ext; simpa [hiddenFieldSingleton] using v.property }
  let : IsEmpty ((hiddenField r hr).VisibleEdge (hiddenFieldSingleton r hr)) :=
    ⟨fun e => by simpa [hiddenFieldSingleton, hiddenField, opening] using e.property.2⟩
  change (hiddenField r hr |>.restrict (hiddenFieldSingleton r hr)).partition 0 /
    (hiddenField r hr |>.restrict (hiddenFieldSingleton r hr)).partition 1 = _
  rw [partition_unique, partition_unique]
  norm_num [restrict, hiddenField]

theorem hiddenField_reversal_iff (r : ℝ) (hr : 0 < r) :
    (hiddenField r hr).transcriptLogOdds (hiddenFieldSingleton r hr) *
      (hiddenField r hr).logOdds < 0 ↔ 3 / 5 < r ∧ r < 1 := by
  change Real.log ((hiddenField r hr).transcriptOdds _) *
    Real.log ((hiddenField r hr).odds) < 0 ↔ _
  rw [hiddenField_singleton_odds, hiddenField_full_odds, mul_neg_iff,
    Real.log_pos_iff hr.le, Real.log_neg_iff hr,
    Real.log_pos_iff (show 0 ≤ 5 * r / 3 by positivity),
    Real.log_neg_iff (show 0 < 5 * r / 3 by positivity)]
  constructor
  · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩) <;> constructor <;> linarith
  · intro h
    exact Or.inr ⟨h.2, by linarith [h.1]⟩

theorem hiddenField_boundary : (hiddenField (3 / 5) (by norm_num)).odds = 1 := by
  rw [hiddenField_full_odds]
  norm_num

theorem hiddenField_half : (hiddenField (1 / 2) (by norm_num)).odds = 5 / 6 := by
  rw [hiddenField_full_odds]
  norm_num

end FactorGraphDebate.Examples
