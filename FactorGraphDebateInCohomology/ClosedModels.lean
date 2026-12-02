module

public import FactorGraphDebateInCohomology.ModelEquivalence
public import FactorGraphDebateInCohomology.Restriction

/-!
# Restriction to closed unions of claim components
-/

@[expose] public section

namespace FactorGraphDebate.FactorModel

variable {V E : Type*} [Fintype V] [Fintype E] (M : FactorModel V E)

abbrev InducedEdge (S : Finset V) :=
  {e : E // M.graph.src e ∈ S ∧ M.graph.dst e ∈ S}

noncomputable instance (S : Finset V) : Fintype (M.InducedEdge S) := Fintype.ofFinite _

/-- Assignment weight on a set which need not contain the target. -/
noncomputable def weightOn (S : Finset V) (s : S → Bit) : ℝ :=
  (∏ v : S, M.unary v.val (s v)) *
    ∏ e : M.InducedEdge S, M.pair e.val
      (s ⟨M.graph.src e.val, e.property.1⟩) (s ⟨M.graph.dst e.val, e.property.2⟩)

lemma weightOn_pos (S : Finset V) (s : S → Bit) : 0 < M.weightOn S s :=
  mul_pos (Finset.prod_pos fun v _ => M.unary_pos _ _)
    (Finset.prod_pos fun e _ => M.pair_pos _ _ _)

lemma restrict_assignmentWeight (S : M.Transcript) (s : S.val → Bit) :
    (M.restrict S).assignmentWeight s = M.weightOn S.val s := rfl

def Closed (S : Finset V) : Prop :=
  ∀ e, M.graph.src e ∈ S ↔ M.graph.dst e ∈ S

open Classical in
noncomputable def vertexSplit (_M : FactorModel V E) (S : Finset V) : V ≃ S ⊕ ↥(Sᶜ) where
  toFun v := if h : v ∈ S then .inl ⟨v, h⟩ else .inr ⟨v, by simpa using h⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv v := by dsimp only; split_ifs <;> rfl
  right_inv v := by
    rcases v with v | v
    · simp [v.property]
    · have h : v.val ∉ S := Finset.mem_compl.mp v.property
      simp [h]

open Classical in
noncomputable def edgeSplit (S : Finset V) (hc : M.Closed S) :
    E ≃ M.InducedEdge S ⊕ M.InducedEdge (Sᶜ) where
  toFun e := if h : M.graph.src e ∈ S then .inl ⟨e, h, (hc e).mp h⟩
    else .inr ⟨e, by simpa using h, by simpa using mt (hc e).mpr h⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv e := by dsimp only; split_ifs <;> rfl
  right_inv e := by
    rcases e with e | e
    · simp [e.property.1]
    · have h : M.graph.src e.val ∉ S := by simpa using e.property.1
      simp [h]

open Classical in
theorem assignmentWeight_split (S : Finset V) (hc : M.Closed S) (s : V → Bit) :
    M.assignmentWeight s = M.weightOn S (s ∘ Subtype.val) *
      M.weightOn (Sᶜ) (s ∘ Subtype.val) := by
  have hv : (∏ v, M.unary v (s v)) =
      (∏ v : S, M.unary v.val (s v.val)) * ∏ v : ↥(Sᶜ), M.unary v.val (s v.val) := by
    rw [← (M.vertexSplit S).symm.prod_comp, Fintype.prod_sum_type]
    rfl
  have he : (∏ e, M.pair e (s (M.graph.src e)) (s (M.graph.dst e))) =
      (∏ e : M.InducedEdge S, M.pair e.val (s (M.graph.src e.val)) (s (M.graph.dst e.val))) *
      ∏ e : M.InducedEdge (Sᶜ), M.pair e.val (s (M.graph.src e.val)) (s (M.graph.dst e.val)) := by
    rw [← (M.edgeSplit S hc).symm.prod_comp, Fintype.prod_sum_type]
    rfl
  rw [assignmentWeight, hv, he]
  unfold weightOn
  simp only [Function.comp_apply]
  ring

open Classical in
noncomputable def splitAssignments (_M : FactorModel V E) (S : Finset V) :
    (V → Bit) ≃ (S → Bit) × (↥(Sᶜ) → Bit) where
  toFun s := (s ∘ Subtype.val, s ∘ Subtype.val)
  invFun p v := if h : v ∈ S then p.1 ⟨v, h⟩ else p.2 ⟨v, by simpa using h⟩
  left_inv s := by funext v; dsimp only; split_ifs <;> rfl
  right_inv p := by
    apply Prod.ext
    · funext v
      simp [v.property]
    · funext v
      have h : v.val ∉ S := Finset.mem_compl.mp v.property
      simp [h]

open Classical in
theorem partition_split_closed (S : M.Transcript) (hc : M.Closed S.val) (i : Bit) :
    M.partition i = (M.restrict S).partition i *
      ∑ s : ↥(S.valᶜ) → Bit, M.weightOn (S.valᶜ) s := by
  classical
  let : DecidableEq V := Classical.decEq V
  let : DecidableEq S.val := Classical.decEq S.val
  unfold partition
  rw [← (M.splitAssignments S.val).symm.sum_comp
    (fun s => if s M.target = i then M.assignmentWeight s else 0),
    Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  have ht (a : ↥(S.valᶜ) → Bit) :
      (M.splitAssignments S.val).symm (s, a) M.target = s (M.restrict S).target := by
    simp [splitAssignments, S.property, restrict]
  have hleft (a : ↥(S.valᶜ) → Bit) :
      ((M.splitAssignments S.val).symm (s, a)) ∘ (Subtype.val : S.val → V) = s :=
    congrArg Prod.fst ((M.splitAssignments S.val).apply_symm_apply (s, a))
  have hright (a : ↥(S.valᶜ) → Bit) :
      ((M.splitAssignments S.val).symm (s, a)) ∘ (Subtype.val : ↥(S.valᶜ) → V) = a :=
    congrArg Prod.snd ((M.splitAssignments S.val).apply_symm_apply (s, a))
  simp_rw [ht, M.assignmentWeight_split S.val hc, hleft, hright]
  rw [M.restrict_assignmentWeight]
  by_cases h : s (M.restrict S).target = i
  · simp only [h, ite_true, ← Finset.mul_sum]
  · simp only [h, ite_false, zero_mul, Finset.sum_const_zero]

theorem odds_eq_restrict_closed (S : M.Transcript) (hc : M.Closed S.val) :
    M.odds = (M.restrict S).odds := by
  classical
  have hn : (∑ s : ↥(S.valᶜ) → Bit, M.weightOn (S.valᶜ) s) ≠ 0 := by
    apply ne_of_gt
    exact Finset.sum_pos (fun s _ => M.weightOn_pos _ s) Finset.univ_nonempty
  simp only [odds, M.partition_split_closed S hc]
  exact mul_div_mul_right _ _ hn

noncomputable def targetComponent : Finset V := by
  classical
  exact Finset.univ.filter (fun v => M.graph.toGraph.component v = M.graph.toGraph.component M.target)

@[simp] lemma mem_targetComponent (v : V) :
    v ∈ M.targetComponent ↔
      M.graph.toGraph.component v = M.graph.toGraph.component M.target := by
  classical
  simp [targetComponent]

lemma target_mem_targetComponent : M.target ∈ M.targetComponent := by simp

lemma targetComponent_closed : M.Closed M.targetComponent := by
  intro e
  simp only [mem_targetComponent, M.graph.toGraph.component_src_eq_dst e]

def claimInclusion (S : M.Transcript) :
    Graph.Inclusion (M.restrict S).graph.toGraph M.graph.toGraph where
  vertex := Subtype.val
  edge := Subtype.val
  src _ := rfl
  dst _ := rfl

end FactorGraphDebate.FactorModel
