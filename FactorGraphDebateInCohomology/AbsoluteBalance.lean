module

public import FactorGraphDebateInCohomology.WalkPrimitives
public import Mathlib.Data.Quot

/-! # Closed-walk balance is precisely the vanishing absolute class -/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E : Type*} (K : Graph V E)

def EdgeWalk.copy {u v u' v' : V} (p : K.EdgeWalk u v) (hu : u = u') (hv : v = v') :
    K.EdgeWalk u' v' := hu ▸ hv ▸ p

@[simp] theorem EdgeWalk.parity_copy {u v u' v' : V} (p : K.EdgeWalk u v)
    (hu : u = u') (hv : v = v') (α : E → Bit) :
    (p.copy K hu hv).parity α = p.parity α := by cases hu; cases hv; rfl

theorem parity_eq_of_closedBalanced (α : E → Bit) (hα : K.ClosedBalanced α)
    {u v : V} (p q : K.EdgeWalk u v) : p.parity α = q.parity α := by
  have h := hα u (p.append q.reverse)
  rw [EdgeWalk.parity_append, EdgeWalk.parity_reverse] at h
  simpa only [bit_neg] using eq_neg_of_add_eq_zero_left h

/-- Integrate separately on every component; isolated vertices cause no exception. -/
theorem exists_primitive_of_closedBalanced (α : E → Bit) (hα : K.ClosedBalanced α) :
    ∃ u : V → Bit, K.coboundary u = α := by
  classical
  let root : K.Component → V := Quotient.out
  have hroot (v : V) : K.component (root (K.component v)) = K.component v :=
    Quotient.out_eq _
  let p (v : V) : K.EdgeWalk (root (K.component v)) v :=
    Classical.choice ((K.nonempty_edgeWalk_iff).mpr (hroot v))
  let u : V → Bit := fun v => (p v).parity α
  refine ⟨u, ?_⟩
  funext e
  let a : K.Step (K.src e) (K.dst e) := ⟨e, Or.inl ⟨rfl, rfl⟩⟩
  let q := (p (K.src e)).append (.cons a (.nil _))
  have hr : root (K.component (K.src e)) = root (K.component (K.dst e)) :=
    congrArg root (K.component_src_eq_dst e)
  have he := K.parity_eq_of_closedBalanced α hα (q.copy K hr rfl) (p (K.dst e))
  simp only [EdgeWalk.parity_copy, q, EdgeWalk.parity_append, EdgeWalk.parity_cons,
    EdgeWalk.parity_nil, add_zero] at he
  change u (K.src e) + α e = u (K.dst e) at he
  change u (K.dst e) - u (K.src e) = α e
  rw [← he]
  abel

theorem closedBalanced_iff_primitive (α : E → Bit) :
    K.ClosedBalanced α ↔ ∃ u : V → Bit, K.coboundary u = α := by
  constructor
  · exact K.exists_primitive_of_closedBalanced α
  · rintro ⟨u, rfl⟩
    exact K.closedBalanced_coboundary u

theorem absolute_class_zero_iff_closedBalanced (α : E → Bit) :
    K.classOf ∅ α = 0 ↔ K.ClosedBalanced α :=
  (K.absolute_class_zero_iff α).trans (K.closedBalanced_iff_primitive α).symm

end FactorGraphDebate.Graph
