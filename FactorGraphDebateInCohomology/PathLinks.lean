module

public import FactorGraphDebateInCohomology.PathSupport

/-!
# Disjoint outer segments of a simple pin path
-/

@[expose] public section

namespace FactorGraphDebate

namespace SimplePath

variable {V : Type*} {G : SimpleGraph V} {g t u v : V}

theorem disjoint_outer_segments (a : G.Walk g u) (b : G.Walk u v) (c : G.Walk v t)
    (hp : ((a.append b).append c).IsPath) (huv : u ≠ v) :
    a.support.Disjoint c.support := by
  intro x ha hc
  have hp' : (a.append (b.append c)).IsPath := by
    simpa only [SimpleGraph.Walk.append_assoc] using hp
  by_cases hxv : x = v
  · subst x
    exact hp'.ne_of_mem_support_of_append huv.symm ha
      (SimpleGraph.Walk.support_subset_support_append_left b c b.end_mem_support) rfl
  · exact hp.ne_of_mem_support_of_append hxv
      (SimpleGraph.Walk.support_subset_support_append_left a b ha) hc rfl

def OuterLinks (g t u v : V) : Prop :=
  (∃ (a : G.Walk g u) (b : G.Walk v t), a.IsPath ∧ b.IsPath ∧
    a.support.Disjoint b.support) ∨
  (∃ (a : G.Walk g v) (b : G.Walk u t), a.IsPath ∧ b.IsPath ∧
    a.support.Disjoint b.support)

/-- Two distinct vertices on one simple pin path have disjoint links to opposite pins. -/
theorem outerLinks_of_one_path (p : G.Walk g t) (hp : p.IsPath)
    (hu : u ∈ p.support) (hv : v ∈ p.support) (huv : u ≠ v) :
    OuterLinks (G := G) g t u v := by
  obtain ⟨a, b, ha, hb, heq⟩ := hp.mem_support_iff_exists_append.mp hu
  subst p
  by_cases hvb : v ∈ b.support
  · obtain ⟨c, d, hc, hd, hbd⟩ := hb.mem_support_iff_exists_append.mp hvb
    subst b
    left
    refine ⟨a, d, ha, hd, ?_⟩
    apply disjoint_outer_segments a c d _ huv
    simpa only [SimpleGraph.Walk.append_assoc] using hp
  · have hva : v ∈ a.support := (SimpleGraph.Walk.mem_support_append_iff a b).mp hv |>.resolve_right hvb
    obtain ⟨c, d, hc, hd, had⟩ := ha.mem_support_iff_exists_append.mp hva
    subst a
    right
    exact ⟨c, b, hc, hb, disjoint_outer_segments c d b hp huv.symm⟩

end SimplePath
end FactorGraphDebate
