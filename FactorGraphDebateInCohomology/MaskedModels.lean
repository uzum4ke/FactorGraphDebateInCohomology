module

public import FactorGraphDebateInCohomology.ClosedModels

/-! # Padding a transcript with neutral factors on all original vertices -/

@[expose] public section

namespace FactorGraphDebate.FactorModel

variable {V E : Type*} [Fintype V] [Fintype E] (M : FactorModel V E)

noncomputable def masked (S : Finset V) : FactorModel V E := by
  classical
  exact
    { graph := M.graph
      target := M.target
      unary v i := if v ∈ S then M.unary v i else 1
      pair e i j := if M.graph.src e ∈ S ∧ M.graph.dst e ∈ S then M.pair e i j else 1
      unary_pos := by intro v i; split_ifs; exact M.unary_pos v i; exact zero_lt_one
      pair_pos := by intro e i j; split_ifs; exact M.pair_pos e i j; exact zero_lt_one }

theorem masked_assignmentWeight (S : M.Transcript) (s : V → Bit) :
    (M.masked S.val).assignmentWeight s =
      (M.restrict S).assignmentWeight (s ∘ Subtype.val) := by
  classical
  let : Fintype (M.VisibleEdge S) := M.instFintypeVisibleEdge S
  have hu : (∏ v : S.val, M.unary v.val (s v.val)) =
      ∏ v, (if v ∈ S.val then M.unary v (s v) else 1) := by
    apply Fintype.prod_of_injective Subtype.val Subtype.val_injective
    · intro v hv
      have hn : v ∉ S.val := fun h => hv ⟨⟨v, h⟩, rfl⟩
      exact ite_eq_right hn
    · intro v
      exact (ite_eq_left v.property).symm
  have he : (∏ e : M.VisibleEdge S, M.pair e.val (s (M.graph.src e.val)) (s (M.graph.dst e.val))) =
      ∏ e, (if M.graph.src e ∈ S.val ∧ M.graph.dst e ∈ S.val then
        M.pair e (s (M.graph.src e)) (s (M.graph.dst e)) else 1) := by
    apply Fintype.prod_of_injective Subtype.val Subtype.val_injective
    · intro e he
      have hn : ¬(M.graph.src e ∈ S.val ∧ M.graph.dst e ∈ S.val) := fun h => he ⟨⟨e, h⟩, rfl⟩
      exact ite_eq_right hn
    · intro e
      exact (ite_eq_left e.property).symm
  simp only [assignmentWeight, masked, restrict, Function.comp_apply]
  rw [← hu, ← he]

theorem masked_partition (S : M.Transcript) (i : Bit) :
    (M.masked S.val).partition i =
      (2 : ℝ) ^ (Fintype.card V - S.val.card) * M.transcriptPartition S i := by
  classical
  let : DecidableEq V := Classical.decEq _
  let : DecidableEq S.val := Classical.decEq _
  unfold transcriptPartition partition
  change (∑ s : V → Bit, if s M.target = i then (M.masked S.val).assignmentWeight s else 0) = _
  rw [← (M.splitAssignments S.val).symm.sum_comp
    (fun s => if s M.target = i then (M.masked S.val).assignmentWeight s else 0),
    Fintype.sum_prod_type]
  have ht (s : S.val → Bit) (a : ↥(S.valᶜ) → Bit) :
      (M.splitAssignments S.val).symm (s, a) M.target = s ⟨M.target, S.property⟩ := by
    simp [splitAssignments, S.property]
  have hres (s : S.val → Bit) (a : ↥(S.valᶜ) → Bit) :
      ((M.splitAssignments S.val).symm (s, a)) ∘ (Subtype.val : S.val → V) = s :=
    congrArg Prod.fst ((M.splitAssignments S.val).apply_symm_apply (s, a))
  simp_rw [ht, M.masked_assignmentWeight, hres]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  congr 1
  simp [Fintype.card_fun, Bit, Finset.card_compl]

theorem masked_odds (S : M.Transcript) : (M.masked S.val).odds = M.transcriptOdds S := by
  rw [odds, M.masked_partition, M.masked_partition]
  exact mul_div_mul_left _ _ (by positivity)

end FactorGraphDebate.FactorModel
