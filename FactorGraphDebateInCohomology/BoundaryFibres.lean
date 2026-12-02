module

public import FactorGraphDebateInCohomology.BoundaryCancellation

/-!
# Summing over prescribed boundary fibres
-/

@[expose] public section

namespace FactorGraphDebate

open Classical in
theorem sum_by_fibres {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X → Y) (a : Y → ℝ) (w : X → ℝ) :
    (∑ x, a (f x) * w x) = ∑ y, a y * ∑ x, if f x = y then w x else 0 := by
  classical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (f x)]
  · simp
  · intro y _ hy
    have hxy : f x ≠ y := Ne.symm hy
    simp [hxy]
  · simp

namespace Graph

variable {V E : Type*} [Fintype V] [Fintype E] (K : Graph V E)

def boundaryCore (D : Finset V) (p : E → Prop)
    (hs : ∀ e, p e → K.src e ∈ D) (hd : ∀ e, p e → K.dst e ∈ D) :
    Graph D {e : E // p e} where
  src e := ⟨K.src e.val, hs e.val e.property⟩
  dst e := ⟨K.dst e.val, hd e.val e.property⟩

open Classical in
theorem spinWeight_split (D : Finset V) (p : E → Prop)
    (hs : ∀ e, p e → K.src e ∈ D) (hd : ∀ e, p e → K.dst e ∈ D)
    (z : E → ℝ) (s : V → Bit) :
    K.spinWeight z s =
      (K.boundaryCore D p hs hd).spinWeight (fun e => z e.val) (s ∘ Subtype.val) *
        (K.restrictEdges (fun e => ¬ p e)).spinWeight (fun e => z e.val) s := by
  classical
  unfold spinWeight edgeWeight
  rw [← (Equiv.sumCompl p).prod_comp, Fintype.prod_sum_type]
  rfl

noncomputable def boundarySum (_K : Graph V E) (D : Finset V) (a : (D → Bit) → ℝ) : ℝ := by
  let : DecidableEq D := Classical.decEq _
  exact ∑ b, a b

open Classical in
theorem pinPartition_by_boundary (D : Finset V) (p : E → Prop)
    (hs : ∀ e, p e → K.src e ∈ D) (hd : ∀ e, p e → K.dst e ∈ D)
    (z : E → ℝ) (g t : V) (hg : g ∈ D) (ht : t ∈ D) (i : Bit) :
    K.pinPartition z g t i = K.boundarySum D (fun a =>
      (if a ⟨g, hg⟩ = 0 ∧ a ⟨t, ht⟩ = i then
        (K.boundaryCore D p hs hd).spinWeight (fun e => z e.val) a else 0) *
          (K.restrictEdges (fun e => ¬ p e)).pinnedSum (fun e => z e.val) D a) := by
  classical
  unfold boundarySum
  let : DecidableEq V := Classical.decEq _
  let : DecidableEq D := Classical.decEq _
  let f : (V → Bit) → (D → Bit) := fun s => s ∘ Subtype.val
  let a : (D → Bit) → ℝ := fun a =>
    if a ⟨g, hg⟩ = 0 ∧ a ⟨t, ht⟩ = i then
      (K.boundaryCore D p hs hd).spinWeight (fun e => z e.val) a else 0
  let w : (V → Bit) → ℝ := fun s =>
    (K.restrictEdges (fun e => ¬ p e)).spinWeight (fun e => z e.val) s
  have he : K.pinPartition z g t i = ∑ s, a (f s) * w s := by
    unfold pinPartition
    apply Finset.sum_congr rfl
    intro s _
    dsimp only [a, f, Function.comp_apply]
    by_cases hpin : s g = 0 ∧ s t = i
    · simp only [hpin, ite_true]
      exact K.spinWeight_split D p hs hd z s
    · simp only [hpin, ite_false, zero_mul]
  rw [he, sum_by_fibres f a w]
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  unfold pinnedSum
  apply Finset.sum_congr rfl
  intro s _
  have h : f s = b ↔ ∀ v : D, s v.val = b v := funext_iff
  simp only [h]
  rfl

end Graph
end FactorGraphDebate
