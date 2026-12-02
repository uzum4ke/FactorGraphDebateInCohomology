module

public import FactorGraphDebateInCohomology.Graph
public import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Simple pin paths and their revelation tags

The underlying simple graph is used only for paths. The support retains each
original edge identity, including parallel edges with the same endpoints.
-/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E : Type*} (K : Graph V E)

def simpleGraph : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e, (K.src e = u ∧ K.dst e = v) ∨
    (K.src e = v ∧ K.dst e = u)
  symm := ⟨by
    rintro u v ⟨hne, e, h | h⟩
    · exact ⟨hne.symm, e, Or.inr h⟩
    · exact ⟨hne.symm, e, Or.inl h⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def OnPinPath (g t : V) (e : E) : Prop :=
  ∃ p : K.simpleGraph.Walk g t, p.IsPath ∧ s(K.src e, K.dst e) ∈ p.edges

lemma OnPinPath.ne {g t : V} {e : E} (he : K.OnPinPath g t e) : K.src e ≠ K.dst e := by
  obtain ⟨p, _, hp⟩ := he
  exact (p.adj_of_mem_edges hp).1

def pinPathSupport (g t : V) : Graph V {e : E // K.OnPinPath g t e} :=
  K.restrictEdges (K.OnPinPath g t)

variable [Fintype E] [DecidableEq V]

noncomputable def supportTags (g t : V) (tag : E → Finset V) : Finset V := by
  classical
  exact insert t ((Finset.univ.filter (K.OnPinPath g t)).biUnion tag)

theorem supportTags_subset_iff (g t : V) (tag : E → Finset V) (S : Finset V) :
    K.supportTags g t tag ⊆ S ↔ t ∈ S ∧ ∀ e, K.OnPinPath g t e → tag e ⊆ S := by
  classical
  constructor
  · intro h
    constructor
    · exact h (Finset.mem_insert_self ..)
    · intro e he v hv
      apply h
      apply Finset.mem_insert_of_mem
      exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, hv⟩
  · rintro ⟨ht, h⟩ v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact ht
    · obtain ⟨e, he, hv⟩ := Finset.mem_biUnion.mp hv
      exact h e (Finset.mem_filter.mp he).2 hv

theorem supportTags_retains (g t : V) (tag : E → Finset V) (e : E)
    (he : K.OnPinPath g t e) : tag e ⊆ K.supportTags g t tag :=
  ((K.supportTags_subset_iff g t tag _).mp (Finset.Subset.refl _)).2 e he

end FactorGraphDebate.Graph
