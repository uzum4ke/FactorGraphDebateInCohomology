module

public import FactorGraphDebateInCohomology.PinSeparation
public import FactorGraphDebateInCohomology.SpinWeights
public import FactorGraphDebateInCohomology.DiscardedComponents
public import FactorGraphDebateInCohomology.DisconnectedPins

/-!
# Edge-dependence witnesses at the zero-agreement limit
-/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E : Type*} [Fintype V] [Fintype E] (K : Graph V E)
  {g t u v : V}

def monochrome (h : K.PinSeparator g t u v) (f : E) : Prop :=
  h.color (K.src f) = h.color (K.dst f)

open Classical in
noncomputable def separatorWeights (h : K.PinSeparator g t u v) (e : E)
    (a ε : ℝ) (f : E) : ℝ :=
  (if f = e then a else 1) * neutralize (K.monochrome h) (fun _ => ε) f

theorem separatorWeights_pos (h : K.PinSeparator g t u v) (e : E)
    (a ε : ℝ) (ha : 0 < a) (hε : 0 < ε) : ∀ f, 0 < K.separatorWeights h e a ε f := by
  classical
  intro f
  unfold separatorWeights
  apply mul_pos
  · split_ifs
    · exact ha
    · exact zero_lt_one
  · exact neutralize_pos _ _ (fun _ => hε) f

open Classical in
theorem separator_zero_weight (h : K.PinSeparator g t u v) (e : E)
    (a : ℝ) (s : V → Bit) :
    K.spinWeight (K.separatorWeights h e a 0) s =
      bitWeight a (K.coboundary s e) *
        (K.restrictEdges (K.monochrome h)).spinWeight (fun _ => 0) s := by
  classical
  unfold separatorWeights
  rw [K.spinWeight_mul, K.spinWeight_single, K.spinWeight_neutralize]

open Classical in
theorem separator_partition_zero (h : K.PinSeparator g t u v) (e : E)
    (he : (K.src e = u ∧ K.dst e = v) ∨ (K.src e = v ∧ K.dst e = u))
    (a : ℝ) (i : Bit) :
    K.pinPartition (K.separatorWeights h e a 0) g t i =
      bitWeight a i * (K.restrictEdges (K.monochrome h)).pinPartition (fun _ => 0) g t i := by
  classical
  unfold pinPartition
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hpin : s g = 0 ∧ s t = i
  · simp only [hpin, and_true, true_and, ite_true, K.separator_zero_weight]
    by_cases hw : (K.restrictEdges (K.monochrome h)).spinWeight (fun _ => 0) s = 0
    · simp only [hw, mul_zero]
    · have hflat := (K.restrictEdges (K.monochrome h)).flat_of_zero_weight_ne_zero s hw
      have hs : ∀ f, h.color (K.src f) = h.color (K.dst f) → s (K.src f) = s (K.dst f) := by
        intro f hf
        have hh := congrFun hflat ⟨f, hf⟩
        exact (sub_eq_zero.mp hh).symm
      have hc := h.control s hs
      congr 1
      rcases he with he | he <;>
        simp [coboundary_apply, he.1, he.2, ← hc.1, hc.2, hpin.1, hpin.2,
          bitWeight, sub_eq_zero, eq_comm]
  · simp only [hpin, ite_false, mul_zero]

theorem separator_monochrome_disconnected (h : K.PinSeparator g t u v) :
    (K.restrictEdges (K.monochrome h)).component g ≠
      (K.restrictEdges (K.monochrome h)).component t := by
  classical
  intro hc
  have he := (K.restrictEdges (K.monochrome h)).eq_of_component_eq h.color
    (fun f => f.property) hc
  rw [h.ground_zero, h.target_one] at he
  exact zero_ne_one he

theorem separator_odds_zero (h : K.PinSeparator g t u v) (e : E)
    (he : (K.src e = u ∧ K.dst e = v) ∨ (K.src e = v ∧ K.dst e = u)) (a : ℝ) :
    K.pinOdds (K.separatorWeights h e a 0) g t = 1 / a := by
  classical
  let F := K.restrictEdges (K.monochrome h)
  have hC : F.pinPartition (fun _ => 0) g t 0 ≠ 0 := ne_of_gt (F.pinPartition_zero_pos g t)
  have h₁ : F.pinPartition (fun _ => 0) g t 1 = F.pinPartition (fun _ => 0) g t 0 :=
    F.pinPartition_eq_of_disconnected _ g t (K.separator_monochrome_disconnected h) 1 0
  rw [pinOdds, K.separator_partition_zero h e he a 0, K.separator_partition_zero h e he a 1]
  simp only [bitWeight_zero, bitWeight_one, one_mul]
  change F.pinPartition (fun _ => 0) g t 0 / (a * F.pinPartition (fun _ => 0) g t 1) = _
  rw [h₁]
  simpa only [one_mul] using mul_div_mul_right (1 : ℝ) a hC

theorem separator_denominator_zero_pos (h : K.PinSeparator g t u v) (e : E)
    (he : (K.src e = u ∧ K.dst e = v) ∨ (K.src e = v ∧ K.dst e = u))
    (a : ℝ) (ha : 0 < a) : 0 < K.pinPartition (K.separatorWeights h e a 0) g t 1 := by
  classical
  rw [K.separator_partition_zero h e he a 1, bitWeight_one,
    (K.restrictEdges (K.monochrome h)).pinPartition_eq_of_disconnected _ g t
      (K.separator_monochrome_disconnected h) 1 0]
  exact mul_pos ha ((K.restrictEdges (K.monochrome h)).pinPartition_zero_pos g t)

theorem continuous_separatorPartition (h : K.PinSeparator g t u v) (e : E)
    (a : ℝ) (i : Bit) :
    Continuous (fun ε => K.pinPartition (K.separatorWeights h e a ε) g t i) := by
  classical
  apply K.continuous_pinPartition
  intro f
  unfold separatorWeights neutralize
  split_ifs <;> first | exact continuous_const | exact continuous_const.mul continuous_id

theorem continuousAt_separatorOdds_zero (h : K.PinSeparator g t u v) (e : E)
    (he : (K.src e = u ∧ K.dst e = v) ∨ (K.src e = v ∧ K.dst e = u))
    (a : ℝ) (ha : 0 < a) :
    ContinuousAt (fun ε => K.pinOdds (K.separatorWeights h e a ε) g t) 0 := by
  classical
  exact (K.continuous_separatorPartition h e a 0).continuousAt.div
    (K.continuous_separatorPartition h e a 1).continuousAt
    (ne_of_gt (K.separator_denominator_zero_pos h e he a ha))

end FactorGraphDebate.Graph
