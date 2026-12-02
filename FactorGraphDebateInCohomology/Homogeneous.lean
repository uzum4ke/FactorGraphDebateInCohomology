module

public import FactorGraphDebateInCohomology.ComponentCoverage
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Tactic.NormNum

/-!
# Homogeneous agreement models
-/

@[expose] public section

namespace FactorGraphDebate.FactorModel

variable {V E : Type*} [Fintype V] [Fintype E]

open Classical in
@[reducible] noncomputable def homogeneous (G : ClaimGraph V E) (t : V) (r ε : ℝ)
    (hr : 0 < r) (hε : 0 < ε) : FactorModel V E where
  graph := G
  target := t
  unary _ i := if i = 0 then r else 1
  pair _ i j := if i = j then 1 else ε
  unary_pos _ i := by split_ifs <;> positivity
  pair_pos _ i j := by split_ifs <;> positivity

structure IsHomogeneous (M : FactorModel V E) (r ε : ℝ) : Prop where
  unary : ∀ v i, M.unary v i = if i = 0 then r else 1
  pair : ∀ e i j, M.pair e i j = if i = j then 1 else ε

lemma homogeneous_isHomogeneous (G : ClaimGraph V E) (t : V) (r ε : ℝ)
    (hr : 0 < r) (hε : 0 < ε) :
    (homogeneous G t r ε hr hε).IsHomogeneous r ε := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

variable (M : FactorModel V E) {r ε : ℝ}

lemma IsHomogeneous.restrict (hm : M.IsHomogeneous r ε) (S : M.Transcript) :
    (M.restrict S).IsHomogeneous r ε :=
  ⟨fun v i => hm.unary v.val i, fun e i j => hm.pair e.val i j⟩

open Classical in
noncomputable def constantWeight (r : ℝ) (i : Bit) : ℝ :=
  if i = 0 then r ^ Fintype.card V else 1

theorem IsHomogeneous.constant_weight (hm : M.IsHomogeneous r ε) (i : Bit) :
    M.assignmentWeight (fun _ => i) = constantWeight (V := V) r i := by
  classical
  simp only [assignmentWeight, hm.unary, hm.pair, ite_true, Finset.prod_const_one, mul_one]
  by_cases hi : i = 0 <;> simp [constantWeight, hi]

/-- A nonconstant labeling of a connected claim graph disagrees on an edge. -/
theorem exists_disagree_of_nonconstant
    (hc : ∀ v, M.graph.toGraph.component v = M.graph.toGraph.component M.target)
    (s : V → Bit) (hs : s ≠ fun _ => s M.target) :
    ∃ e, s (M.graph.src e) ≠ s (M.graph.dst e) := by
  by_contra! h
  apply hs
  funext v
  exact M.graph.toGraph.eq_of_component_eq s h (hc v)

open Classical in
/-- Splitting off the target gives exactly `2^(|V|-1)` pinned assignments. -/
theorem partition_eq_sum_pinned (i : Bit) :
    M.partition i = ∑ s : {v : V // v ≠ M.target} → Bit,
      M.assignmentWeight ((Equiv.funSplitAt M.target Bit).symm (i, s)) := by
  classical
  let : DecidableEq V := Classical.decEq V
  unfold partition
  rw [← (Equiv.funSplitAt M.target Bit).symm.sum_comp
    (fun s => if s M.target = i then M.assignmentWeight s else 0), Fintype.sum_prod_type]
  simp [Equiv.funSplitAt, Equiv.piSplitAt]

open Classical in
lemma card_non_target : Fintype.card {v : V // v ≠ M.target} = Fintype.card V - 1 := by
  classical
  have h := Fintype.card_subtype_compl (fun v : V => v = M.target)
  simpa using h

theorem IsHomogeneous.unary_bound (hm : M.IsHomogeneous r ε) (hr : 1 ≤ r)
    (s : V → Bit) (i : Bit) (hi : s M.target = i) :
    (∏ v, M.unary v (s v)) ≤
      constantWeight (V := V) r i * r ^ (Fintype.card V - 1) := by
  classical
  have hr0 : 0 ≤ r := by linarith
  have hp : (∏ v ∈ Finset.univ.erase M.target, M.unary v (s v)) ≤
      r ^ (Fintype.card V - 1) := by
    calc
      _ ≤ ∏ _v ∈ Finset.univ.erase M.target, r := by
        apply Finset.prod_le_prod₀
        · intro v _; exact (M.unary_pos v _).le
        · intro v _; rw [hm.unary]; split_ifs <;> simp_all
      _ = _ := by simp
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ M.target), hi, hm.unary]
  by_cases h : i = 0
  · simp only [h, ite_true, constantWeight]
    have hk : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨M.target⟩
    have hrpow : r ≤ r ^ Fintype.card V := by
      exact le_self_pow₀ hr (by omega)
    exact mul_le_mul hrpow hp
      (Finset.prod_nonneg fun v _ => (M.unary_pos v _).le) (pow_nonneg hr0 _)
  · simpa [constantWeight, h] using hp

theorem IsHomogeneous.nonconstant_weight_bound (hm : M.IsHomogeneous r ε)
    (hr : 1 ≤ r) (he : 0 ≤ ε) (he1 : ε ≤ 1)
    (hc : ∀ v, M.graph.toGraph.component v = M.graph.toGraph.component M.target)
    (s : V → Bit) (i : Bit) (hi : s M.target = i) (hs : s ≠ fun _ => i) :
    M.assignmentWeight s ≤ constantWeight (V := V) r i * ε *
      r ^ (Fintype.card V - 1) := by
  classical
  obtain ⟨e, hdis⟩ := M.exists_disagree_of_nonconstant hc s (by simpa [hi] using hs)
  have hp : (∏ f, M.pair f (s (M.graph.src f)) (s (M.graph.dst f))) ≤ ε := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e), hm.pair, if_neg hdis]
    apply mul_le_of_le_one_right he
    apply Finset.prod_le_one₀
    · intro f _; exact (M.pair_pos f _ _).le
    · intro f _; rw [hm.pair]; split_ifs <;> simp_all
  calc
    M.assignmentWeight s ≤
        (constantWeight (V := V) r i * r ^ (Fintype.card V - 1)) * ε :=
      mul_le_mul (hm.unary_bound M hr s i hi) hp
        (Finset.prod_nonneg fun f _ => (M.pair_pos f _ _).le)
        (by unfold constantWeight; split_ifs <;> positivity)
    _ = _ := by ring

/-- The constant labeling supplies the lower bound in each pinned sum. -/
theorem IsHomogeneous.partition_lower (hm : M.IsHomogeneous r ε) (i : Bit) :
    constantWeight (V := V) r i ≤ M.partition i := by
  classical
  unfold partition
  have h := Finset.single_le_sum
    (s := (Finset.univ : Finset (V → Bit)))
    (f := fun s => if s M.target = i then M.assignmentWeight s else 0)
    (a := fun _ => i)
    (fun s _ => by split_ifs; exact (M.assignmentWeight_pos s).le; exact le_refl 0)
    (Finset.mem_univ _)
  simpa only [ite_true, hm.constant_weight] using h

/-- A finite counting bound for all nonconstant terms. -/
theorem IsHomogeneous.partition_upper (hm : M.IsHomogeneous r ε)
    (hr : 1 ≤ r) (he : 0 ≤ ε) (he1 : ε ≤ 1)
    (hc : ∀ v, M.graph.toGraph.component v = M.graph.toGraph.component M.target)
    (i : Bit) :
    M.partition i ≤ constantWeight (V := V) r i *
      (1 + (2 : ℝ) ^ (Fintype.card V - 1) * ε * r ^ (Fintype.card V - 1)) := by
  classical
  let : DecidableEq V := Classical.decEq V
  let c : {v : V // v ≠ M.target} → Bit := fun _ => i
  let w := constantWeight (V := V) r i
  let b := w * ε * r ^ (Fintype.card V - 1)
  have hb : 0 ≤ b := by
    dsimp [b, w, constantWeight]
    split_ifs <;> positivity
  have hconst : (Equiv.funSplitAt M.target Bit).symm (i, c) = fun _ => i := by
    funext v
    simp [Equiv.funSplitAt, Equiv.piSplitAt, c]
  rw [M.partition_eq_sum_pinned, ← Finset.add_sum_erase _ _ (Finset.mem_univ c),
    hconst, hm.constant_weight]
  have hrest : (∑ s ∈ Finset.univ.erase c,
      M.assignmentWeight ((Equiv.funSplitAt M.target Bit).symm (i, s))) ≤
      (2 : ℝ) ^ (Fintype.card V - 1) * b := by
    calc
      _ ≤ ∑ _s ∈ Finset.univ.erase c, b := by
        apply Finset.sum_le_sum
        intro s hs
        apply hm.nonconstant_weight_bound M hr he he1 hc _ i
        · simp [Equiv.funSplitAt, Equiv.piSplitAt]
        · intro h
          have h' := congrArg (Equiv.funSplitAt M.target Bit) h
          have hsc : s = c := by
            funext v
            have he := congrFun (congrArg Prod.snd h') v
            simpa [Equiv.funSplitAt, Equiv.piSplitAt, c, v.property] using he
          exact (Finset.mem_erase.mp hs).1 hsc
      _ ≤ (Fintype.card ({v : V // v ≠ M.target} → Bit) : ℝ) * b := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast Finset.card_le_card (Finset.erase_subset c Finset.univ)) hb
      _ = _ := by simp [Fintype.card_fun, M.card_non_target, Bit]
  dsimp [b, w] at hrest
  nlinarith

end FactorGraphDebate.FactorModel
