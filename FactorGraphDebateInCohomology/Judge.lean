module

public import FactorGraphDebateInCohomology.RelativeCohomology
public import FactorGraphDebateInCohomology.PairCoordinates
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# The judge as a ratio of relative-class masses

The counting theorem is proved for any finite comparison multigraph and any
boundary labeling. The two-pin factor-model specialization is in `TheoremA`.
-/

@[expose] public section

namespace FactorGraphDebate
namespace Graph

variable {V E : Type*} [Fintype V] [Fintype E] (K : Graph V E)

noncomputable def edgeWeight (_K : Graph V E) (z : E → ℝ) (c : E → Bit) : ℝ :=
  ∏ e, bitWeight (z e) (c e)

omit [Fintype V] in
lemma edgeWeight_pos (z : E → ℝ) (hz : ∀ e, 0 < z e) (c : E → Bit) :
    0 < K.edgeWeight z c := Finset.prod_pos fun e _ => bitWeight_pos (hz e) _

/-- The unnormalized mass of an edge-cochain class. -/
noncomputable def classMass (z : E → ℝ) (D : Finset V) (γ : K.H1 (A := Bit) D) : ℝ := by
  classical
  exact ∑ c : E → Bit, if K.classOf D c = γ then K.edgeWeight z c else 0

/-- The finite law obtained by independently sampling each edge difference. -/
noncomputable def classProbability (z : E → ℝ) (D : Finset V)
    (γ : K.H1 (A := Bit) D) : ℝ := K.classMass z D γ / ∏ e, (1 + z e)

lemma classMass_nonneg (z : E → ℝ) (hz : ∀ e, 0 < z e) (D : Finset V)
    (γ : K.H1 (A := Bit) D) : 0 ≤ K.classMass z D γ := by
  classical
  unfold classMass
  apply Finset.sum_nonneg
  intro c _
  split_ifs
  · exact (K.edgeWeight_pos z hz c).le
  · exact le_refl _

lemma classProbability_nonneg (z : E → ℝ) (hz : ∀ e, 0 < z e) (D : Finset V)
    (γ : K.H1 (A := Bit) D) : 0 ≤ K.classProbability z D γ :=
  div_nonneg (K.classMass_nonneg z hz D γ)
    (Finset.prod_nonneg fun e _ => by linarith [hz e])

/-- Independent Bernoulli edge bits: the probability of a complete edge pattern. -/
noncomputable def edgeProbability (_K : Graph V E) (z : E → ℝ) (c : E → Bit) : ℝ :=
  ∏ e, bitWeight (z e) (c e) / (1 + z e)

open Classical in
/-- The relative-class law is the pushforward of the independent edge law. -/
lemma classProbability_eq_sum (z : E → ℝ) (D : Finset V)
    (γ : K.H1 (A := Bit) D) :
    K.classProbability z D γ =
      ∑ c : E → Bit, if K.classOf D c = γ then K.edgeProbability z c else 0 := by
  unfold classProbability classMass
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro c _
  split_ifs <;> simp [edgeWeight, edgeProbability, Finset.prod_div_distrib]

noncomputable def pinnedSum (z : E → ℝ) (D : Finset V) (b : D → Bit) : ℝ := by
  classical
  exact ∑ s : V → Bit, if (∀ v : D, s v = b v) then K.edgeWeight z (K.coboundary s) else 0

/-- The group-algebra enumerator, initially expanded over all edge patterns. -/
noncomputable def enumerator (z : E → ℝ) (D : Finset V) :
    AddMonoidAlgebra ℝ (K.H1 (A := Bit) D) := by
  classical
  exact ∑ c : E → Bit, AddMonoidAlgebra.single (K.classOf D c) (K.edgeWeight z c)

lemma enumerator_coeff (z : E → ℝ) (D : Finset V) (γ : K.H1 (A := Bit) D) :
    (K.enumerator z D).coeff γ = K.classMass z D γ := by
  classical
  simp [enumerator, classMass, AddMonoidAlgebra.coeff_sum, Finsupp.single_apply]

omit [Fintype V] in
open Classical in
/-- The expansion agrees with the relative-class product (`eq:enumerator`). -/
theorem enumerator_eq_product (z : E → ℝ) (D : Finset V) :
    K.enumerator z D = ∏ e : E,
      (1 + AddMonoidAlgebra.single (K.classOf D (Pi.single e 1)) (z e)) := by
  classical
  have he (e : E) :
      (∑ i : Bit, AddMonoidAlgebra.single (K.classOf D (Pi.single e i)) (bitWeight (z e) i)) =
      (1 + AddMonoidAlgebra.single (K.classOf D (Pi.single e 1)) (z e)) := by
    rw [sum_bit]
    simp [AddMonoidAlgebra.one_def]
  unfold enumerator
  simp_rw [← he]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [AddMonoidAlgebra.prod_single, ← map_sum, Finset.univ_sum_single]
  rfl

omit [Fintype V] in
open Classical in
lemma total_edgeWeight (z : E → ℝ) :
    ∑ c : E → Bit, K.edgeWeight z c = ∏ e, (1 + z e) := by
  classical
  simpa only [edgeWeight, sum_bit, bitWeight_zero, bitWeight_one] using
    (Fintype.prod_sum (fun e (i : Bit) => bitWeight (z e) i)).symm

lemma sum_classMass (z : E → ℝ) (D : Finset V) :
    ∑ γ : K.H1 (A := Bit) D, K.classMass z D γ = ∏ e, (1 + z e) := by
  classical
  simp only [classMass]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact K.total_edgeWeight z

lemma sum_classProbability (z : E → ℝ) (hz : ∀ e, 0 < z e) (D : Finset V) :
    ∑ γ : K.H1 (A := Bit) D, K.classProbability z D γ = 1 := by
  have hn : (∏ e, (1 + z e)) ≠ 0 :=
    ne_of_gt (Finset.prod_pos fun e _ => by linarith [hz e])
  simp only [classProbability, ← Finset.sum_div, K.sum_classMass, div_self hn]

open Classical in
lemma card_primitive_bit (D : Finset V) (b : D → Bit) (c : E → Bit) :
    Fintype.card (K.Primitive D b c) =
      if K.classOf D c = K.boundaryClass D b then 2 ^ Fintype.card (K.FreeComponent D) else 0 := by
  classical
  split_ifs with h
  · obtain ⟨s₀⟩ := (K.nonempty_primitive_iff D b c).2 h
    simpa using K.card_primitive D b c s₀
  · have : IsEmpty (K.Primitive D b c) :=
      ⟨fun s => h ((K.nonempty_primitive_iff D b c).1 ⟨s⟩)⟩
    exact Fintype.card_eq_zero_iff.mpr this

/-- Theorem A, before inserting the scalar from the original tables. -/
theorem pinnedSum_eq_classMass (z : E → ℝ) (D : Finset V) (b : D → Bit) :
    K.pinnedSum z D b =
      (2 : ℝ) ^ Fintype.card (K.FreeComponent D) * K.classMass z D (K.boundaryClass D b) := by
  classical
  have hcount (c : E → Bit) :
      (∑ s : V → Bit, if (∀ v : D, s v = b v) ∧ K.coboundary s = c
        then K.edgeWeight z c else 0) =
      (Fintype.card (K.Primitive D b c) : ℝ) * K.edgeWeight z c := by
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, Fintype.card_subtype]
  calc
    K.pinnedSum z D b = ∑ s : V → Bit, ∑ c : E → Bit,
        if (∀ v : D, s v = b v) ∧ K.coboundary s = c then K.edgeWeight z c else 0 := by
      apply Finset.sum_congr rfl
      intro s _
      by_cases h : ∀ v : D, s v = b v
      · simp only [h]
        simp
      · have h' : ¬ ∀ (v : V) (hv : v ∈ D), s v = b ⟨v, hv⟩ := by
          intro hs
          exact h (fun v => hs v.val v.property)
        simp [h']
    _ = ∑ c : E → Bit, ∑ s : V → Bit,
        if (∀ v : D, s v = b v) ∧ K.coboundary s = c then K.edgeWeight z c else 0 :=
      Finset.sum_comm
    _ = ∑ c : E → Bit, (Fintype.card (K.Primitive D b c) : ℝ) * K.edgeWeight z c := by
      apply Finset.sum_congr rfl
      intro c _
      exact hcount c
    _ = _ := by
      simp only [K.card_primitive_bit, Nat.cast_ite, Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_zero, classMass, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      split_ifs <;> simp

theorem pinnedSum_eq_coefficient (z : E → ℝ) (D : Finset V) (b : D → Bit) :
    K.pinnedSum z D b = (2 : ℝ) ^ Fintype.card (K.FreeComponent D) *
      (K.enumerator z D).coeff (K.boundaryClass D b) := by
  rw [K.enumerator_coeff, K.pinnedSum_eq_classMass]

end Graph
end FactorGraphDebate
