module

public import FactorGraphDebateInCohomology.PathLabeling

/-! # Gluing compatible path labelings -/

@[expose] public section

namespace FactorGraphDebate

theorem exists_glued_labeling {V : Type*} (S T : Set V) (u v : V → Bit)
    (h : ∀ x ∈ S, x ∈ T → u x = v x) :
    ∃ w : V → Bit, (∀ x ∈ S, w x = u x) ∧ (∀ x ∈ T, w x = v x) := by
  classical
  refine ⟨fun x => if x ∈ S then u x else v x, ?_, ?_⟩
  · intro x hx
    exact if_pos hx
  · intro x hx
    by_cases hs : x ∈ S
    · exact (if_pos hs).trans (h x hs hx)
    · exact if_neg hs

namespace Graph.EdgeWalk

variable {V E : Type*} {K : Graph V E} {g t : V}

theorem exists_labeling_from (p : K.EdgeWalk g t) (hp : p.IsPath) (α : E → Bit)
    (c : Bit) : ∃ s : V → Bit, s g = c ∧ s t = c + p.parity α ∧
      ∀ e ∈ p.edges, K.coboundary s e = α e := by
  obtain ⟨s, hg, ht, hf⟩ := p.exists_labeling hp α
  refine ⟨fun x => c + s x, by simp only [hg, add_zero], by simp only [ht], ?_⟩
  intro e he
  calc
    _ = K.coboundary s e := by simp only [Graph.coboundary_apply]; abel
    _ = _ := hf e he

theorem flat_of_agree (p : K.EdgeWalk g t) (α : E → Bit) (u v : V → Bit)
    (h : ∀ x ∈ p.support, u x = v x)
    (hv : ∀ e ∈ p.edges, K.coboundary v e = α e) :
    ∀ e ∈ p.edges, K.coboundary u e = α e := by
  intro e he
  obtain ⟨hs, hd⟩ := p.endpoints_mem_support he
  rw [Graph.coboundary_apply, h _ hd, h _ hs, ← Graph.coboundary_apply]
  exact hv e he

theorem parity_of_flat (p : K.EdgeWalk g t) (α : E → Bit) (s : V → Bit)
    (hf : ∀ e ∈ p.edges, K.coboundary s e = α e) :
    p.parity α = s t - s g := by
  rw [← p.parity_coboundary s]
  unfold parity
  congr 1
  exact List.map_congr_left hf |>.symm

end Graph.EdgeWalk
end FactorGraphDebate
