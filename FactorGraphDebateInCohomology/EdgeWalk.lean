module

public import FactorGraphDebateInCohomology.RelativePreference
public import FactorGraphDebateInCohomology.PathSupport

/-!
# Edge-labelled walks and preferred path parity

The edge identifier is part of each step, so parallel edges with different
preferred differences remain different paths.
-/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E : Type*} (K : Graph V E)

structure Step (u v : V) where
  edge : E
  ends : (K.src edge = u ∧ K.dst edge = v) ∨ (K.src edge = v ∧ K.dst edge = u)

inductive EdgeWalk : V → V → Type _
  | nil (v : V) : EdgeWalk v v
  | cons {u v w : V} (e : K.Step u v) (p : EdgeWalk v w) : EdgeWalk u w

namespace EdgeWalk

variable {K} {u v w x : V}

def support : {u v : V} → K.EdgeWalk u v → List V
  | u, _, .nil _ => [u]
  | u, _, .cons _ p => u :: support p

def edges : {u v : V} → K.EdgeWalk u v → List E
  | _, _, .nil _ => []
  | _, _, .cons e p => e.edge :: edges p

def parity (α : E → Bit) (p : K.EdgeWalk u v) : Bit := (p.edges.map α).sum

def IsPath (p : K.EdgeWalk u v) : Prop := p.support.Nodup

def append : {u v w : V} → K.EdgeWalk u v → K.EdgeWalk v w → K.EdgeWalk u w
  | _, _, _, .nil _, q => q
  | _, _, _, .cons e p, q => .cons e (append p q)

@[simp] theorem edges_append (p : K.EdgeWalk u v) (q : K.EdgeWalk v w) :
    (p.append q).edges = p.edges ++ q.edges := by induction p <;> simp [append, edges, *]

@[simp] theorem parity_append (α : E → Bit) (p : K.EdgeWalk u v) (q : K.EdgeWalk v w) :
    (p.append q).parity α = p.parity α + q.parity α := by simp [parity]

@[simp] theorem parity_nil (α : E → Bit) : (EdgeWalk.nil (K := K) u).parity α = 0 := rfl

@[simp] theorem parity_cons (α : E → Bit) (e : K.Step u v) (p : K.EdgeWalk v w) :
    (EdgeWalk.cons e p).parity α = α e.edge + p.parity α := by simp [parity, edges]

theorem step_coboundary (s : V → Bit) (e : K.Step u v) :
    K.coboundary s e.edge = s v - s u := by
  rcases e.ends with he | he
  · simp only [coboundary_apply, he.1, he.2]
  · simp only [coboundary_apply, he.1, he.2, bit_sub_eq_add, add_comm]

/-- A coboundary's path parity is the difference of its endpoint labels. -/
theorem parity_coboundary (s : V → Bit) (p : K.EdgeWalk u v) :
    p.parity (K.coboundary s) = s v - s u := by
  induction p with
  | nil v => simp
  | @cons u v w e p ih =>
      rw [parity_cons, step_coboundary, ih]
      abel

theorem parity_add (α β : E → Bit) (p : K.EdgeWalk u v) :
    p.parity (α + β) = p.parity α + p.parity β := by
  induction p with
  | nil => simp
  | cons e p ih => simp only [parity_cons, Pi.add_apply, ih]; abel

/-- Every path reads the target bit of a pinned primitive. -/
theorem parity_of_primitive (α : E → Bit) (g t : V) (hgt : g ≠ t) (i : Bit)
    (hc : K.classOf (K.twoBoundary g t) α = K.boundaryClass _ (K.boundaryBit g t i))
    (p : K.EdgeWalk g t) : p.parity α = i := by
  obtain ⟨s, hg, ht, hd⟩ := (K.relative_preference_iff g t hgt α i).mp hc
  rw [← hd, p.parity_coboundary, hg, ht, sub_zero]

end EdgeWalk
end FactorGraphDebate.Graph
