module

public import FactorGraphDebateInCohomology.PathLinkExtension

/-!
# Linking vertices of the pin-path support to opposite pins
-/

@[expose] public section

namespace FactorGraphDebate.SimplePath

variable {V : Type*} {G : SimpleGraph V} {g t u v : V}

def linkPairFromTriple (a : G.Walk g u) (b : G.Walk u v) (c : G.Walk v t)
    (hp : ((a.append b).append c).IsPath) (huv : u ≠ v) :
    LinkPair (G := G) (fun x => x ∈ ((a.append b).append c).support) g t u v where
  left := a
  right := c
  left_path := hp.of_append_left.of_append_left
  right_path := hp.of_append_right
  disjoint := disjoint_outer_segments a b c hp huv
  left_within x hx := SimpleGraph.Walk.support_subset_support_append_left (a.append b) c
    (SimpleGraph.Walk.support_subset_support_append_left a b hx)
  right_within x hx := SimpleGraph.Walk.support_subset_support_append_right (a.append b) c hx

theorem linkPair_on_one_path (p : G.Walk g t) (hp : p.IsPath)
    (hu : u ∈ p.support) (hv : v ∈ p.support) (huv : u ≠ v) :
    Nonempty (LinkPair (G := G) (fun x => x ∈ p.support) g t u v) ∨
      Nonempty (LinkPair (G := G) (fun x => x ∈ p.support) g t v u) := by
  obtain ⟨a, b, ha, hb, heq⟩ := hp.mem_support_iff_exists_append.mp hu
  subst p
  by_cases hvb : v ∈ b.support
  · obtain ⟨c, d, hc, hd, hbd⟩ := hb.mem_support_iff_exists_append.mp hvb
    subst b
    left
    have hp' : ((a.append c).append d).IsPath := by
      simpa only [SimpleGraph.Walk.append_assoc] using hp
    have h := linkPairFromTriple a c d hp' huv
    simpa only [SimpleGraph.Walk.append_assoc] using Nonempty.intro h
  · have hva : v ∈ a.support :=
      (SimpleGraph.Walk.mem_support_append_iff a b).mp hv |>.resolve_right hvb
    obtain ⟨c, d, hc, hd, had⟩ := ha.mem_support_iff_exists_append.mp hva
    subst a
    exact Or.inr ⟨linkPairFromTriple c d b hp huv.symm⟩

end FactorGraphDebate.SimplePath
