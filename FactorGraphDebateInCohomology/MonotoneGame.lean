module

public import FactorGraphDebateInCohomology.Coverage

/-! # Ordered revelation, exact oscillation, and monotone game budgets -/

@[expose] public section

namespace FactorGraphDebate.RevelationGame

variable {V : Type*} [Fintype V] [DecidableEq V] (t : V)

def Increasing (f : Transcript t → ℝ) : Prop :=
  ∀ S T, S.val ⊆ T.val → f S ≤ f T

theorem value_bounds (f : Transcript t → ℝ) (hf : Increasing t f)
    (n : ℕ) (turn : Bool) (S : Transcript t) :
    f S ≤ value t f n turn S ∧ value t f n turn S ≤ f (full t) := by
  obtain ⟨T, hST, he⟩ := value_attained t f n turn S
  rw [he]
  exact ⟨hf S T hST, hf T (full t) (Finset.subset_univ _)⟩

/-- With a monotone transcript payoff, adding one complete round increases value. -/
theorem value_add_two_mono (f : Transcript t → ℝ) (hf : Increasing t f)
    (n : ℕ) (turn : Bool) (S : Transcript t) :
    value t f n turn S ≤ value t f (n + 2) turn S := by
  classical
  induction n generalizing turn S with
  | zero => exact (value_bounds t f hf 2 turn S).1
  | succ n ih =>
      rw [value_succ, show n + 1 + 2 = (n + 2) + 1 by omega, value_succ]
      split_ifs with h ht
      · exact Finset.sup'_mono_fun fun v _ => ih false (reveal t S v)
      · exact Finset.inf'_mono_fun fun v _ => ih true (reveal t S v)
      · exact le_rfl

theorem val_mono (f : Transcript t → ℝ) (hf : Increasing t f) : Monotone (val t f) := by
  apply monotone_nat_of_le_succ
  intro h
  unfold val
  rw [show 2 * (h + 1) = 2 * h + 2 by omega]
  exact value_add_two_mono t f hf _ _ _

/-- Additional complete rounds cannot increase the error from the full payoff. -/
theorem budget_error_antitone (f : Transcript t → ℝ) (hf : Increasing t f) :
    Antitone (fun h => |val t f h - f (full t)|) := by
  intro h k hhk
  dsimp only
  have hh := (value_bounds t f hf (2 * h) true (initial t)).2
  have hk := (value_bounds t f hf (2 * k) true (initial t)).2
  change val t f h ≤ f (full t) at hh
  change val t f k ≤ f (full t) at hk
  rw [abs_of_nonpos (sub_nonpos.mpr hh), abs_of_nonpos (sub_nonpos.mpr hk)]
  have hm := val_mono t f hf hhk
  linarith

open Classical in
noncomputable def completions (S : Transcript t) : Finset (Transcript t) :=
  Finset.univ.filter (fun T => S.val ⊆ T.val)

theorem completions_nonempty (S : Transcript t) : (completions t S).Nonempty := by
  classical
  exact ⟨S, by simp [completions]⟩

noncomputable def oscillation (f : Transcript t → ℝ) (S : Transcript t) : ℝ := by
  classical
  exact ((completions t S) ×ˢ (completions t S)).sup'
    ((completions_nonempty t S).product (completions_nonempty t S))
    (fun p => |f p.1 - f p.2|)

/-- Both extrema over all completions occur at the current and full transcript. -/
theorem oscillation_eq (f : Transcript t → ℝ) (hf : Increasing t f) (S : Transcript t) :
    oscillation t f S = |f (full t) - f S| := by
  classical
  unfold oscillation
  apply le_antisymm
  · apply Finset.sup'_le
    intro p hp
    obtain ⟨hA, hB⟩ := Finset.mem_product.mp hp
    have hSA := (Finset.mem_filter.mp hA).2
    have hSB := (Finset.mem_filter.mp hB).2
    have h1 := hf S p.1 hSA
    have h2 := hf S p.2 hSB
    have h3 := hf p.1 (full t) (Finset.subset_univ _)
    have h4 := hf p.2 (full t) (Finset.subset_univ _)
    rw [abs_of_nonneg (sub_nonneg.mpr (hf S (full t) (Finset.subset_univ _)))]
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  · exact Finset.le_sup' (fun p : Transcript t × Transcript t => |f p.1 - f p.2|)
      (show (full t, S) ∈ completions t S ×ˢ completions t S from
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Finset.subset_univ _⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.refl _⟩⟩)

def Decreasing (f : Transcript t → ℝ) : Prop :=
  ∀ S T, S.val ⊆ T.val → f T ≤ f S

theorem value_bounds_decreasing (f : Transcript t → ℝ) (hf : Decreasing t f)
    (n : ℕ) (turn : Bool) (S : Transcript t) :
    f (full t) ≤ value t f n turn S ∧ value t f n turn S ≤ f S := by
  obtain ⟨T, hST, he⟩ := value_attained t f n turn S
  rw [he]
  exact ⟨hf T (full t) (Finset.subset_univ _), hf S T hST⟩

theorem value_add_two_antitone (f : Transcript t → ℝ) (hf : Decreasing t f)
    (n : ℕ) (turn : Bool) (S : Transcript t) :
    value t f (n + 2) turn S ≤ value t f n turn S := by
  classical
  induction n generalizing turn S with
  | zero => exact (value_bounds_decreasing t f hf 2 turn S).2
  | succ n ih =>
      rw [show n + 1 + 2 = (n + 2) + 1 by omega, value_succ, value_succ]
      split_ifs with h ht
      · exact Finset.sup'_mono_fun fun v _ => ih false (reveal t S v)
      · exact Finset.inf'_mono_fun fun v _ => ih true (reveal t S v)
      · exact le_rfl

theorem val_antitone (f : Transcript t → ℝ) (hf : Decreasing t f) : Antitone (val t f) := by
  apply antitone_nat_of_succ_le
  intro h
  unfold val
  rw [show 2 * (h + 1) = 2 * h + 2 by omega]
  exact value_add_two_antitone t f hf _ _ _

theorem budget_error_decreasing (f : Transcript t → ℝ) (hf : Decreasing t f) :
    Antitone (fun h => |val t f h - f (full t)|) := by
  intro h k hhk
  dsimp only
  have hh := (value_bounds_decreasing t f hf (2 * h) true (initial t)).1
  have hk := (value_bounds_decreasing t f hf (2 * k) true (initial t)).1
  change f (full t) ≤ val t f h at hh
  change f (full t) ≤ val t f k at hk
  rw [abs_of_nonneg (sub_nonneg.mpr hh), abs_of_nonneg (sub_nonneg.mpr hk)]
  exact sub_le_sub_right (val_antitone t f hf hhk) _

theorem oscillation_eq_decreasing (f : Transcript t → ℝ) (hf : Decreasing t f)
    (S : Transcript t) : oscillation t f S = |f (full t) - f S| := by
  classical
  have hneg : Increasing t (fun T => -f T) := fun A B h => neg_le_neg (hf A B h)
  have h := oscillation_eq t (fun T => -f T) hneg S
  have he : oscillation t (fun T => -f T) S = oscillation t f S := by
    unfold oscillation
    congr 1
    funext p
    rw [neg_sub_neg, abs_sub_comm]
  rw [he, neg_sub_neg, abs_sub_comm] at h
  exact h

end FactorGraphDebate.RevelationGame
