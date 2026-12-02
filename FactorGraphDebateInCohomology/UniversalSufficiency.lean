module

public import FactorGraphDebateInCohomology.Separation

/-!
# Least universally sufficient transcript for variable original tables

When every positive original table is allowed to vary, universal sufficiency is
exactly coverage of the target claim component.
-/

@[expose] public section

namespace FactorGraphDebate.FactorModel

variable {V E : Type*} [Fintype V] [Fintype E] (M : FactorModel V E)

def UniversalSufficient (S : M.Transcript) : Prop :=
  ∀ (N : FactorModel V E) (_hG : N.graph = M.graph) (ht : N.target = M.target),
    N.transcriptOdds ⟨S.val, ht.symm ▸ S.property⟩ = N.odds

theorem universalSufficient_iff (S : M.Transcript) :
    M.UniversalSufficient S ↔ M.targetComponent ⊆ S.val := by
  constructor
  · intro hs
    by_contra hC
    let N := M.separatingModel 1
    have he := hs N rfl rfl
    have hl := congrArg Real.log he
    have hf := M.separatingModel_full 1 (by norm_num)
    have hp := M.separatingModel_incomplete 1 (by norm_num) S hC
    change (M.separatingModel 1).transcriptLogOdds S = (M.separatingModel 1).logOdds at hl
    linarith
  · intro hc N hG ht
    apply N.transcriptOdds_eq_of_component_covered
    have hC : N.targetComponent = M.targetComponent := by
      cases N
      cases hG
      cases ht
      rfl
    rw [hC]
    exact hc

theorem componentTranscript_universalSufficient : M.UniversalSufficient M.componentTranscript :=
  (M.universalSufficient_iff _).2 (Finset.Subset.refl _)

/-- The target component is the least universally sufficient transcript. -/
theorem componentTranscript_least (S : M.Transcript) (hS : M.UniversalSufficient S) :
    M.componentTranscript.val ⊆ S.val := (M.universalSufficient_iff S).1 hS

end FactorGraphDebate.FactorModel
