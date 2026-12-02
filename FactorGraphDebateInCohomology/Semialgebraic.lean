module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Real.Basic

/-! # Finite Boolean combinations of polynomial inequalities

This is the usual definition of a semialgebraic subset of a real coordinate
space. The closure rules are kept explicit so certificates have a small,
auditable interface.
-/

@[expose] public section

namespace FactorGraphDebate

inductive IsSemialgebraic {ι : Type*} : Set (ι → ℝ) → Prop
  | le (p : MvPolynomial ι ℝ) : IsSemialgebraic {x | MvPolynomial.eval x p ≤ 0}
  | compl {s : Set (ι → ℝ)} : IsSemialgebraic s → IsSemialgebraic sᶜ
  | inter {s t : Set (ι → ℝ)} : IsSemialgebraic s → IsSemialgebraic t → IsSemialgebraic (s ∩ t)
  | univ : IsSemialgebraic Set.univ

namespace IsSemialgebraic

variable {ι κ : Type*}

theorem finite_inter (s : Finset κ) (f : κ → Set (ι → ℝ))
    (hf : ∀ k ∈ s, IsSemialgebraic (f k)) :
    IsSemialgebraic {x | ∀ k ∈ s, x ∈ f k} := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (@IsSemialgebraic.univ ι)
  | @insert k s hk ih =>
      have he : {x | ∀ j ∈ insert k s, x ∈ f j} =
          f k ∩ {x | ∀ j ∈ s, x ∈ f j} := by ext x; simp
      rw [he]
      exact (hf k (Finset.mem_insert_self _ _)).inter
        (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem forall_finite [Fintype κ] (f : κ → Set (ι → ℝ))
    (hf : ∀ k, IsSemialgebraic (f k)) :
    IsSemialgebraic {x | ∀ k, x ∈ f k} := by
  simpa using finite_inter (Finset.univ : Finset κ) f (fun k _ => hf k)

theorem positive_orthant [Fintype ι] : IsSemialgebraic {x : ι → ℝ | ∀ i, 0 < x i} := by
  have hi (i : ι) : IsSemialgebraic {x : ι → ℝ | 0 < x i} := by
    have h := (IsSemialgebraic.le (MvPolynomial.X i : MvPolynomial ι ℝ)).compl
    simpa only [Set.compl_setOf, MvPolynomial.eval_X, not_le] using h
  exact forall_finite (fun i => {x : ι → ℝ | 0 < x i}) hi

end IsSemialgebraic
end FactorGraphDebate
