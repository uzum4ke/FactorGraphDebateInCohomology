module

public import FactorGraphDebateInCohomology.ConflictingFork
public import FactorGraphDebateInCohomology.BranchLabeling

/-! # A consistent zero-penalty face with two opposed cut edges -/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E : Type*} (K : Graph V E)

structure TwoCutWitness (α : E → Bit) (g t : V) where
  zeroEdges : Finset E
  e : E
  f : E
  distinct : e ≠ f
  e_not : e ∉ zeroEdges
  f_not : f ∉ zeroEdges
  base : V → Bit
  flip : V → Bit
  base_g : base g = 0
  base_t : base t = 0
  flip_g : flip g = 0
  flip_t : flip t = 1
  base_flat : ∀ h ∈ zeroEdges, K.coboundary base h = α h
  flip_flat : ∀ h ∈ zeroEdges, K.coboundary flip h = 0
  cut : ∀ (s : V → Bit) (i : Bit), s g = 0 → s t = i →
    (∀ h ∈ zeroEdges, K.coboundary s h = α h) →
    K.coboundary s e + α e = i ∧ K.coboundary s f + α f = i + 1

namespace EdgeWalk

variable {K} {g a b t : V}

theorem exists_cons (p : K.EdgeWalk a b) (h : a ≠ b) :
    ∃ u, ∃ e : K.Step a u, ∃ q : K.EdgeWalk u b, p = .cons e q := by
  cases p with
  | nil => exact (h rfl).elim
  | cons e q => exact ⟨_, e, q, rfl⟩

theorem cut_violation (α : E → Bit) (l : K.EdgeWalk g a)
    (e : K.Step a b) (p : K.EdgeWalk b t) (s : V → Bit) (i : Bit)
    (hg : s g = 0) (ht : s t = i)
    (hl : ∀ h ∈ l.edges, K.coboundary s h = α h)
    (hp : ∀ h ∈ p.edges, K.coboundary s h = α h) :
    K.coboundary s e.edge + α e.edge =
      i + (l.append (.cons e p)).parity α := by
  rw [parity_append, parity_cons, l.parity_of_flat α s hl,
    p.parity_of_flat α s hp, step_coboundary, hg, ht]
  simp only [bit_sub_eq_add, add_zero]
  symm
  calc
    _ = s b + s a + α e.edge + (i + i) := by abel
    _ = _ := by rw [bit_add_self, add_zero]

end EdgeWalk

end FactorGraphDebate.Graph
