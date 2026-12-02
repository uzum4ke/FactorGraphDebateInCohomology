module

public import FactorGraphDebateInCohomology.EdgeWalk

/-! # Closed-walk balance and primitives -/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E : Type*} (K : Graph V E)

def Step.symm {u v : V} (e : K.Step u v) : K.Step v u :=
  ⟨e.edge, e.ends.symm⟩

namespace EdgeWalk

variable {K} {u v w : V}

def reverse : {u v : V} → K.EdgeWalk u v → K.EdgeWalk v u
  | _, _, .nil _ => .nil _
  | _, _, .cons e p => p.reverse.append (.cons e.symm (.nil _))

@[simp] theorem parity_reverse (α : E → Bit) (p : K.EdgeWalk u v) :
    p.reverse.parity α = p.parity α := by
  induction p with
  | nil => rfl
  | cons e p ih => simp [reverse, ih, Step.symm, add_comm]

theorem component_eq (p : K.EdgeWalk u v) : K.component u = K.component v := by
  induction p with
  | nil => rfl
  | @cons a b c e p ih =>
      have he : K.component a = K.component b := by
        rcases e.ends with he | he
        · simpa only [he.1, he.2] using K.component_src_eq_dst e.edge
        · simpa only [he.1, he.2] using (K.component_src_eq_dst e.edge).symm
      exact he.trans ih

end EdgeWalk

theorem nonempty_edgeWalk_iff {u v : V} : Nonempty (K.EdgeWalk u v) ↔
    K.component u = K.component v := by
  constructor
  · rintro ⟨p⟩
    exact p.component_eq
  · intro h
    have hr := Quotient.exact h
    change Relation.EqvGen _ u v at hr
    clear h
    induction hr with
    | rel a b hab =>
        obtain ⟨e, rfl, rfl⟩ := hab
        exact ⟨.cons ⟨e, Or.inl ⟨rfl, rfl⟩⟩ (.nil _)⟩
    | refl => exact ⟨.nil _⟩
    | symm _ _ _ ih => obtain ⟨p⟩ := ih; exact ⟨p.reverse⟩
    | trans _ _ _ _ _ ih₁ ih₂ => obtain ⟨p⟩ := ih₁; obtain ⟨q⟩ := ih₂; exact ⟨p.append q⟩

def ClosedBalanced (α : E → Bit) : Prop :=
  ∀ v (p : K.EdgeWalk v v), p.parity α = 0

theorem closedBalanced_coboundary (s : V → Bit) : K.ClosedBalanced (K.coboundary s) := by
  intro v p
  rw [p.parity_coboundary, sub_self]

/-- On a connected graph, closed-walk balance integrates to a primitive
normalized at an arbitrary root. -/
theorem primitive_of_closedBalanced (α : E → Bit) (hα : K.ClosedBalanced α)
    (g : V) (hconn : ∀ v, K.component g = K.component v) :
    ∃ s : V → Bit, s g = 0 ∧ K.coboundary s = α := by
  classical
  let p (v : V) : K.EdgeWalk g v := Classical.choice ((K.nonempty_edgeWalk_iff).mpr (hconn v))
  let s : V → Bit := fun v => (p v).parity α
  have hg : s g = 0 := hα g (p g)
  refine ⟨s, hg, ?_⟩
  funext e
  let a : K.Step (K.src e) (K.dst e) := ⟨e, Or.inl ⟨rfl, rfl⟩⟩
  have h := hα g (((p (K.src e)).append (.cons a (.nil _))).append (p (K.dst e)).reverse)
  simp only [EdgeWalk.parity_append, EdgeWalk.parity_cons, EdgeWalk.parity_nil,
    add_zero, EdgeWalk.parity_reverse] at h
  change s (K.src e) + α e + s (K.dst e) = 0 at h
  change s (K.dst e) - s (K.src e) = α e
  have hh := congrArg (fun b => b + s (K.src e) + s (K.dst e)) h
  simpa only [bit_sub_eq_add, add_assoc, bit_add_self, add_zero, zero_add,
    add_left_comm, add_comm] using hh.symm

end FactorGraphDebate.Graph
