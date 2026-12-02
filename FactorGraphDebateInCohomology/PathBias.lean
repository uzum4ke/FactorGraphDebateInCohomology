module

public import FactorGraphDebateInCohomology.FactorModel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

/-!
# Transfer sums and endpoint bias on a path

The pair records the pinned sums for equal and unequal endpoint bits.
-/

@[expose] public section

namespace FactorGraphDebate.Path

noncomputable def sums : List ℝ → ℝ × ℝ
  | [] => (1, 0)
  | z :: zs => ((sums zs).1 + z * (sums zs).2,
      z * (sums zs).1 + (sums zs).2)

theorem sum_sums (zs : List ℝ) :
    (sums zs).1 + (sums zs).2 = (zs.map (fun z => 1 + z)).prod := by
  induction zs with
  | nil => norm_num [sums]
  | cons z zs ih => simp only [sums, List.map_cons, List.prod_cons]; rw [← ih]; ring

theorem sub_sums (zs : List ℝ) :
    (sums zs).1 - (sums zs).2 = (zs.map (fun z => 1 - z)).prod := by
  induction zs with
  | nil => norm_num [sums]
  | cons z zs ih => simp only [sums, List.map_cons, List.prod_cons]; rw [← ih]; ring

theorem sums_nonneg (zs : List ℝ) (hz : ∀ z ∈ zs, 0 ≤ z) :
    0 < (sums zs).1 ∧ 0 ≤ (sums zs).2 := by
  induction zs with
  | nil => norm_num [sums]
  | cons z zs ih =>
      have ht := ih (fun w hw => hz w (List.mem_cons_of_mem _ hw))
      have h := hz z (List.mem_cons_self ..)
      obtain ⟨hA, hB⟩ := ht
      simp only [sums]
      constructor <;> positivity

theorem sums_snd_pos (zs : List ℝ) (hne : zs ≠ []) (hz : ∀ z ∈ zs, 0 < z) :
    0 < (sums zs).2 := by
  cases zs with
  | nil => exact (hne rfl).elim
  | cons z zs =>
      have ht := sums_nonneg zs (fun w hw => (hz w (List.mem_cons_of_mem _ hw)).le)
      have h := hz z (List.mem_cons_self ..)
      obtain ⟨hA, hB⟩ := ht
      change 0 < z * (sums zs).1 + (sums zs).2
      positivity

noncomputable def odds (zs : List ℝ) : ℝ := (sums zs).1 / (sums zs).2

noncomputable def edgeBias (z : ℝ) : ℝ := (1 - z) / (1 + z)

/-- Equation (path-bias), obtained by diagonalizing each transfer matrix. -/
theorem odds_bias (zs : List ℝ) (hne : zs ≠ []) (hz : ∀ z ∈ zs, 0 < z) :
    (odds zs - 1) / (odds zs + 1) = (zs.map edgeBias).prod := by
  have hB := sums_snd_pos zs hne hz
  have hA := (sums_nonneg zs (fun z hz' => (hz z hz').le)).1
  have hAB : (sums zs).1 + (sums zs).2 ≠ 0 := by positivity
  calc
    _ = ((sums zs).1 - (sums zs).2) / ((sums zs).1 + (sums zs).2) := by
      unfold odds
      field_simp
    _ = _ := by
      rw [sum_sums, sub_sums]
      clear hne hz hB hA hAB
      induction zs with
      | nil => norm_num
      | cons z zs ih =>
          simp only [List.map_cons, List.prod_cons]
          rw [mul_div_mul_comm, ih]
          rfl

theorem edgeBias_injectiveOn : Set.InjOn edgeBias (Set.Ioi (0 : ℝ)) := by
  intro x hx y hy h
  unfold edgeBias at h
  have hx' : 1 + x ≠ 0 := by linarith [show 0 < x from hx]
  have hy' : 1 + y ≠ 0 := by linarith [show 0 < y from hy]
  have hc := (div_eq_div_iff hx' hy').mp h
  nlinarith

end FactorGraphDebate.Path
