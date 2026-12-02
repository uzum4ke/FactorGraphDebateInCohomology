module

public import FactorGraphDebateInCohomology.BoundaryFibres
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Comparison sums on a finite chain
-/

@[expose] public section

namespace FactorGraphDebate.Path

def chain (n : ℕ) : Graph (Fin (n + 1)) (Fin n) where
  src := Fin.castSucc
  dst := Fin.succ

theorem chain_weight_snoc (n : ℕ) (z : Fin (n + 1) → ℝ)
    (s : Fin (n + 1) → Bit) (b : Bit) :
    (chain (n + 1)).spinWeight z (Fin.snoc s b) =
      (chain n).spinWeight (fun e => z e.castSucc) s *
        bitWeight (z (Fin.last n)) (b - s (Fin.last n)) := by
  unfold Graph.spinWeight Graph.edgeWeight
  rw [Fin.prod_univ_castSucc]
  simp [Graph.coboundary_apply, chain, ← Fin.castSucc_succ]

private def oneAssignment : (Fin 1 → Bit) ≃ Bit where
  toFun s := s 0
  invFun i := fun _ => i
  left_inv s := by funext v; exact congrArg s (Subsingleton.elim 0 v)
  right_inv _ := rfl

theorem chain_zero (z : Fin 0 → ℝ) (i : Bit) :
    (chain 0).pinPartition z 0 (Fin.last 0) i = if i = 0 then 1 else 0 := by
  classical
  let : DecidableEq (Fin 1) := Classical.decEq _
  unfold Graph.pinPartition
  rw [← oneAssignment.symm.sum_comp
    (fun s => if s 0 = 0 ∧ s (Fin.last 0) = i then (chain 0).spinWeight z s else 0)]
  rw [sum_bit]
  rcases bit_eq_zero_or_one i with rfl | rfl <;>
    simp [oneAssignment, Graph.spinWeight, Graph.edgeWeight]

theorem chain_partition_succ (n : ℕ) (z : Fin (n + 1) → ℝ) (i : Bit) :
    (chain (n + 1)).pinPartition z 0 (Fin.last (n + 1)) i =
      ∑ j : Bit, (chain n).pinPartition (fun e => z e.castSucc) 0 (Fin.last n) j *
        bitWeight (z (Fin.last n)) (i - j) := by
  classical
  let : DecidableEq (Fin (n + 2)) := Classical.decEq _
  let : DecidableEq (Fin (n + 1)) := Classical.decEq _
  let z' : Fin n → ℝ := fun e => z e.castSucc
  have hs0 (s : Fin (n + 1) → Bit) (b : Bit) : (Fin.snoc s b : Fin (n + 2) → Bit) 0 = s 0 := by
    exact Fin.snoc_castSucc (α := fun _ : Fin (n + 2) => Bit) b s 0
  have hreindex : (chain (n + 1)).pinPartition z 0 (Fin.last (n + 1)) i =
      ∑ s : Fin (n + 1) → Bit, (if s 0 = 0 then
        (chain n).spinWeight z' s * bitWeight (z (Fin.last n)) (i - s (Fin.last n)) else 0) := by
    unfold Graph.pinPartition
    rw [← (Fin.snocEquiv (fun _ : Fin (n + 2) => Bit)).sum_comp,
      Fintype.sum_prod_type, Finset.sum_eq_single i]
    · simp only [Fin.snocEquiv_apply, Fin.snoc_last, hs0, and_true, chain_weight_snoc]
      rfl
    · intro b _ hbi
      simp [Fin.snocEquiv_apply, hbi]
    · simp
  rw [hreindex]
  let f : (Fin (n + 1) → Bit) → Bit := fun s => s (Fin.last n)
  let a : Bit → ℝ := fun j => bitWeight (z (Fin.last n)) (i - j)
  let w : (Fin (n + 1) → Bit) → ℝ := fun s =>
    if s 0 = 0 then (chain n).spinWeight z' s else 0
  have he : (∑ s : Fin (n + 1) → Bit, (if s 0 = 0 then
      (chain n).spinWeight z' s * bitWeight (z (Fin.last n)) (i - s (Fin.last n)) else 0)) =
      ∑ s, a (f s) * w s := by
    apply Finset.sum_congr rfl
    intro s _
    by_cases hs : s 0 = 0 <;> simp [a, f, w, hs, mul_comm]
  rw [he, sum_by_fibres f a w]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]
  congr 1
  unfold Graph.pinPartition
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : s 0 = 0 <;> by_cases hj : s (Fin.last n) = j <;>
    simp [f, w, hs, hj, z']

end FactorGraphDebate.Path
