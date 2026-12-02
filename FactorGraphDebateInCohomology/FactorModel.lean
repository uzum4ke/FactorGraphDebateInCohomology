module

public import FactorGraphDebateInCohomology.Graph
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Positive binary factor models and transcripts

A claim graph is represented by distinct, unordered endpoint pairs, with one
chosen orientation per edge. Pair tables use that orientation as their argument
order. Restriction removes invisible variables and all incident factors.
-/

@[expose] public section

namespace FactorGraphDebate

structure ClaimGraph (V E : Type*) extends Graph V E where
  loopless : ∀ e, src e ≠ dst e
  simple : ∀ e f, (src e = src f ∧ dst e = dst f) ∨
    (src e = dst f ∧ dst e = src f) → e = f

structure FactorModel (V E : Type*) where
  graph : ClaimGraph V E
  target : V
  unary : V → Bit → ℝ
  pair : E → Bit → Bit → ℝ
  unary_pos : ∀ v i, 0 < unary v i
  pair_pos : ∀ e i j, 0 < pair e i j

namespace FactorModel

variable {V E : Type*} [Fintype V] [Fintype E] (M : FactorModel V E)

abbrev Transcript := {S : Finset V // M.target ∈ S}

def assignmentWeight (s : V → Bit) : ℝ :=
  (∏ v, M.unary v (s v)) * ∏ e, M.pair e (s (M.graph.src e)) (s (M.graph.dst e))

lemma assignmentWeight_pos (s : V → Bit) : 0 < M.assignmentWeight s := by
  exact mul_pos (Finset.prod_pos fun v _ => M.unary_pos v _)
    (Finset.prod_pos fun e _ => M.pair_pos e _ _)

noncomputable def partition (i : Bit) : ℝ := by
  classical
  exact ∑ s : V → Bit, if s M.target = i then M.assignmentWeight s else 0

lemma partition_pos (i : Bit) : 0 < M.partition i := by
  classical
  apply Finset.sum_pos'
  · intro s _
    split_ifs
    · exact le_of_lt (M.assignmentWeight_pos s)
    · exact le_refl 0
  · exact ⟨fun _ => i, Finset.mem_univ _, by simpa using M.assignmentWeight_pos (fun _ => i)⟩

noncomputable def odds : ℝ := M.partition 0 / M.partition 1

noncomputable def logOdds : ℝ := Real.log M.odds

lemma odds_pos : 0 < M.odds := div_pos (M.partition_pos 0) (M.partition_pos 1)

abbrev VisibleEdge (S : M.Transcript) :=
  {e : E // M.graph.src e ∈ S.val ∧ M.graph.dst e ∈ S.val}

noncomputable instance (S : M.Transcript) : Fintype (M.VisibleEdge S) := Fintype.ofFinite _

/-- The original factor model on exactly the visible variables. -/
def restrict (S : M.Transcript) : FactorModel S.val (M.VisibleEdge S) where
  graph :=
    { src := fun e => ⟨M.graph.src e.val, e.property.1⟩
      dst := fun e => ⟨M.graph.dst e.val, e.property.2⟩
      loopless := by
        intro e h
        exact M.graph.loopless e.val (congrArg Subtype.val h)
      simple := by
        intro e f h
        apply Subtype.ext
        apply M.graph.simple e.val f.val
        rcases h with h | h
        · exact Or.inl ⟨congrArg Subtype.val h.1, congrArg Subtype.val h.2⟩
        · exact Or.inr ⟨congrArg Subtype.val h.1, congrArg Subtype.val h.2⟩ }
  target := ⟨M.target, S.property⟩
  unary := fun v => M.unary v.val
  pair := fun e => M.pair e.val
  unary_pos := fun v => M.unary_pos v.val
  pair_pos := fun e => M.pair_pos e.val

noncomputable def transcriptPartition (S : M.Transcript) (i : Bit) : ℝ :=
  (M.restrict S).partition i

noncomputable def transcriptOdds (S : M.Transcript) : ℝ := (M.restrict S).odds

noncomputable def transcriptLogOdds (S : M.Transcript) : ℝ := (M.restrict S).logOdds

/-- Positive rescaling of each original factor table. -/
def rescale (a : V → ℝ) (b : E → ℝ) (ha : ∀ v, 0 < a v) (hb : ∀ e, 0 < b e) :
    FactorModel V E where
  graph := M.graph
  target := M.target
  unary v i := a v * M.unary v i
  pair e i j := b e * M.pair e i j
  unary_pos v i := mul_pos (ha v) (M.unary_pos v i)
  pair_pos e i j := mul_pos (hb e) (M.pair_pos e i j)

lemma rescale_assignmentWeight (a : V → ℝ) (b : E → ℝ)
    (ha : ∀ v, 0 < a v) (hb : ∀ e, 0 < b e) (s : V → Bit) :
    (M.rescale a b ha hb).assignmentWeight s =
      ((∏ v, a v) * ∏ e, b e) * M.assignmentWeight s := by
  simp only [assignmentWeight, rescale, Finset.prod_mul_distrib]
  ring

lemma rescale_partition (a : V → ℝ) (b : E → ℝ)
    (ha : ∀ v, 0 < a v) (hb : ∀ e, 0 < b e) (i : Bit) :
    (M.rescale a b ha hb).partition i =
      ((∏ v, a v) * ∏ e, b e) * M.partition i := by
  classical
  unfold partition
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  change (if s M.target = i then (M.rescale a b ha hb).assignmentWeight s else 0) = _
  by_cases h : s M.target = i
  · simp only [h, ite_true, M.rescale_assignmentWeight]
  · simp only [h, ite_false, mul_zero]

lemma rescale_odds (a : V → ℝ) (b : E → ℝ)
    (ha : ∀ v, 0 < a v) (hb : ∀ e, 0 < b e) :
    (M.rescale a b ha hb).odds = M.odds := by
  have hc : ((∏ v, a v) * ∏ e, b e) ≠ 0 :=
    ne_of_gt (mul_pos (Finset.prod_pos fun v _ => ha v) (Finset.prod_pos fun e _ => hb e))
  simp only [odds, rescale_partition]
  exact mul_div_mul_left _ _ hc

private def uniqueAssignmentEquiv [Unique V] : (V → Bit) ≃ Bit where
  toFun s := s M.target
  invFun i := fun _ => i
  left_inv s := by
    funext v
    exact congrArg s (Subsingleton.elim M.target v)
  right_inv i := rfl

/-- The judge on a single visible variable is exactly its unary table. -/
theorem partition_unique [Unique V] [IsEmpty E] (i : Bit) :
    M.partition i = M.unary M.target i := by
  classical
  let : DecidableEq V := Classical.decEq V
  unfold partition
  rw [← M.uniqueAssignmentEquiv.symm.sum_comp
    (fun s => if s M.target = i then M.assignmentWeight s else 0)]
  have hv : (default : V) = M.target := Subsingleton.elim _ _
  simp [uniqueAssignmentEquiv, assignmentWeight, hv]

end FactorModel
end FactorGraphDebate
