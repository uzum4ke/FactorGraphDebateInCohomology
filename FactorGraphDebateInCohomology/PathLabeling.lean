module

public import FactorGraphDebateInCohomology.EdgeWalkCuts

/-! # Satisfying every preferred comparison on one simple edge-labelled path -/

@[expose] public section

namespace FactorGraphDebate.Graph.EdgeWalk

variable {V E : Type*} {K : Graph V E} {g t : V}

theorem exists_labeling (p : K.EdgeWalk g t) (hp : p.IsPath) (α : E → Bit) :
    ∃ s : V → Bit, s g = 0 ∧ s t = p.parity α ∧
      ∀ e ∈ p.edges, K.coboundary s e = α e := by
  classical
  induction p with
  | nil a => exact ⟨fun _ => 0, rfl, rfl, by simp [edges]⟩
  | @cons a b c e p ih =>
      obtain ⟨ha, hp'⟩ := List.nodup_cons.mp hp
      obtain ⟨s, hs, ht, hflat⟩ := ih hp'
      let u : V → Bit := fun x => if x = a then 0 else s x + α e.edge
      have hb : b ≠ a := fun h => ha (h ▸ p.start_mem_support)
      have hc : c ≠ a := fun h => ha (h ▸ p.end_mem_support)
      have hua : u a = 0 := ite_eq_left rfl
      have hub : u b = α e.edge := by simp only [u, ite_eq_right hb, hs, zero_add]
      refine ⟨u, hua, ?_, ?_⟩
      · simp only [u, ite_eq_right hc, ht, parity_cons, add_comm]
      · intro f hf
        rcases List.mem_cons.mp hf with hf | hf
        · subst f
          rcases e.ends with he | he
          · simp only [Graph.coboundary_apply, he.1, he.2, hua, hub, sub_zero]
          · simp only [Graph.coboundary_apply, he.1, he.2, hua, hub, zero_sub, bit_neg]
        · obtain ⟨hsrc, hdst⟩ := p.endpoints_mem_support hf
          have hsne : K.src f ≠ a := fun h => ha (h ▸ hsrc)
          have hdne : K.dst f ≠ a := fun h => ha (h ▸ hdst)
          have hco : K.coboundary u f = K.coboundary s f := by
            simp only [Graph.coboundary_apply, u, ite_eq_right hsne, ite_eq_right hdne]
            abel
          exact hco.trans (hflat f hf)

end FactorGraphDebate.Graph.EdgeWalk
