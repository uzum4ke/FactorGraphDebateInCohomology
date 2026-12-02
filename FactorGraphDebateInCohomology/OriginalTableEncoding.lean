module

public import FactorGraphDebateInCohomology.TablePolynomials
public import FactorGraphDebateInCohomology.PolynomialMoveProblem

/-! # Finite positive-polynomial expansions of the original table judge

The expansion contains only table indices. It is independent of the real
entries, so the same finite game description applies to every choice of
positive Cauchy-named tables on the skeleton.
-/

@[expose] public section

namespace FactorGraphDebate.Effective

variable {V E : Type*} [Fintype V] [Fintype E] (M : FactorModel V E)

noncomputable def originalMonomial (ι : TableIndex V E → ℕ) (S : M.Transcript)
    (s : S.val → Bit) : List ℕ :=
  (Finset.univ.toList.map (fun v : S.val => ι (.inl (v.val, s v)))) ++
    (Finset.univ.toList.map (fun e : M.VisibleEdge S =>
      ι (.inr (e.val, s ⟨M.graph.src e.val, e.property.1⟩,
        s ⟨M.graph.dst e.val, e.property.2⟩))))

noncomputable def originalPartitionCode (ι : TableIndex V E → ℕ) (S : M.Transcript)
    (i : Bit) : PositivePolynomial := by
  classical
  let : DecidableEq S.val := Classical.decEq _
  exact ((Finset.univ : Finset (S.val → Bit)).filter
    (fun s => s ⟨M.target, S.property⟩ = i)).toList.map (originalMonomial M ι S)

noncomputable def originalPayoffCode (ι : TableIndex V E → ℕ) (S : M.Transcript) : PayoffCode :=
  (originalPartitionCode M ι S 0, originalPartitionCode M ι S 1)

theorem originalMonomial_eval (ι : TableIndex V E → ℕ) (θ : ℕ → ℝ)
    (hθ : ∀ i, 0 < θ i) (S : M.Transcript) (s : S.val → Bit) :
    ((originalMonomial M ι S s).map θ).prod =
      @FactorModel.assignmentWeight S.val (M.VisibleEdge S) inferInstance
        (M.instFintypeVisibleEdge S)
        ((M.withTables (θ ∘ ι) (fun a => hθ (ι a))).restrict S) s := by
  simp only [originalMonomial, List.map_append, List.prod_append, List.map_map,
    Finset.prod_map_toList, FactorModel.assignmentWeight, FactorModel.withTables,
    FactorModel.restrict, Function.comp_apply]

theorem originalPartitionCode_eval (ι : TableIndex V E → ℕ) (θ : ℕ → ℝ)
    (hθ : ∀ i, 0 < θ i) (S : M.Transcript) (i : Bit) :
    (originalPartitionCode M ι S i).eval θ =
      (M.withTables (θ ∘ ι) (fun a => hθ (ι a))).transcriptPartition S i := by
  classical
  let : DecidableEq S.val := Classical.decEq _
  simp only [originalPartitionCode, PositivePolynomial.eval, List.map_map,
    Finset.sum_map_toList, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s hs
  change (if s ⟨M.target, S.property⟩ = i then _ else 0) =
    (if s ⟨M.target, S.property⟩ = i then _ else 0)
  by_cases hi : s ⟨M.target, S.property⟩ = i
  · simp only [hi, ite_true, Function.comp_apply]
    exact originalMonomial_eval M ι θ hθ S s
  · simp only [hi, ite_false]

theorem originalPayoffCode_eval (ι : TableIndex V E → ℕ) (θ : ℕ → ℝ)
    (hθ : ∀ i, 0 < θ i) (S : M.Transcript) :
    payoffValue θ (originalPayoffCode M ι S) =
      (M.withTables (θ ∘ ι) (fun a => hθ (ι a))).transcriptOdds S := by
  simp only [payoffValue, originalPayoffCode, originalPartitionCode_eval M ι θ hθ,
    FactorModel.transcriptOdds, FactorModel.odds, FactorModel.transcriptPartition]

theorem originalPartitionCode_nonempty (ι : TableIndex V E → ℕ) (S : M.Transcript)
    (i : Bit) : originalPartitionCode M ι S i ≠ [] := by
  classical
  let : DecidableEq S.val := Classical.decEq _
  simp only [originalPartitionCode, ne_eq, List.map_eq_nil_iff, Finset.toList_eq_nil,
    Finset.filter_eq_empty_iff]
  push_neg
  exact ⟨fun _ => i, Finset.mem_univ _, rfl⟩

end FactorGraphDebate.Effective
