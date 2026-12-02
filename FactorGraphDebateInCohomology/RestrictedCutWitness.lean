module

public import FactorGraphDebateInCohomology.RationalOddsSection
public import FactorGraphDebateInCohomology.ActivePathReduction

/-! # Transporting the two-cut construction back to all active edges -/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E : Type*} (K : Graph V E)

noncomputable def TwoCutWitness.include {p : E → Prop} {α : E → Bit} {g t : V}
    (W : (K.restrictEdges p).TwoCutWitness (fun e => α e.val) g t) :
    K.TwoCutWitness α g t := by
  classical
  let j : {e // p e} ↪ E := ⟨Subtype.val, Subtype.val_injective⟩
  have hco (s : V → Bit) (e : {e // p e}) :
      (K.restrictEdges p).coboundary s e = K.coboundary s e.val := rfl
  refine {
    zeroEdges := W.zeroEdges.map j, e := W.e.val, f := W.f.val
    distinct := fun h => W.distinct (Subtype.ext h)
    e_not := ?_, f_not := ?_
    base := W.base, flip := W.flip, base_g := W.base_g, base_t := W.base_t
    flip_g := W.flip_g, flip_t := W.flip_t
    base_flat := ?_, flip_flat := ?_, cut := ?_ }
  · intro hm
    obtain ⟨e, he, heq⟩ := Finset.mem_map.mp hm
    exact W.e_not ((Subtype.ext heq : e = W.e) ▸ he)
  · intro hm
    obtain ⟨e, he, heq⟩ := Finset.mem_map.mp hm
    exact W.f_not ((Subtype.ext heq : e = W.f) ▸ he)
  · intro e he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp he
    exact W.base_flat f hf
  · intro e he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp he
    exact W.flip_flat f hf
  · intro s i hg ht hf
    exact W.cut s i hg ht (fun e he => hf e.val (Finset.mem_map.mpr ⟨e, he, rfl⟩))

variable [Fintype V] [Fintype E]

/-- Off-path active edges are restored in the same rational family. -/
theorem exists_rationalOddsSection_of_path_unbalanced (α : E → Bit) (g t : V)
    (hgt : g ≠ t)
    (hunbal : (K.pinPathSupport g t).classOf ∅ (fun e => α e.val) ≠ 0) :
    Nonempty (K.RationalOddsSection α g t) := by
  classical
  obtain ⟨F⟩ := (K.pinPathSupport g t).exists_conflictingFork
    (fun e => α e.val) g t (K.pinPathSupport_allEdges g t) hunbal
  obtain ⟨W⟩ := F.exists_twoCutWitness
  exact ⟨(W.include K).rationalSection hgt⟩

end FactorGraphDebate.Graph
