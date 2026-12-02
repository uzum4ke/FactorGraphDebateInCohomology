module

public import FactorGraphDebateInCohomology.PathSupportEquivalence

/-! # The relative preference class on the actual pin-path support -/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E : Type*} (K : Graph V E)

namespace EdgeWalk

variable {K} {u v : V}

theorem parity_zero (p : K.EdgeWalk u v) : p.parity 0 = 0 := by
  induction p with
  | nil => rfl
  | cons e p ih => simp only [parity_cons, Pi.zero_apply, ih, zero_add]

def forgetEdges (P : E → Prop) : {u v : V} → (K.restrictEdges P).EdgeWalk u v → K.EdgeWalk u v
  | _, _, .nil a => .nil a
  | _, _, .cons e p => .cons ⟨e.edge.val, e.ends⟩ (forgetEdges P p)

theorem support_forgetEdges (P : E → Prop) (p : (K.restrictEdges P).EdgeWalk u v) :
    (forgetEdges P p).support = p.support := by
  induction p with
  | nil => rfl
  | cons e p ih => simp only [forgetEdges, support, ih]

theorem parity_forgetEdges (P : E → Prop) (p : (K.restrictEdges P).EdgeWalk u v) (α : E → Bit) :
    (forgetEdges P p).parity α = p.parity (fun e => α e.val) := by
  induction p with
  | nil => rfl
  | cons e p ih => simp only [forgetEdges, parity_cons, ih]

theorem parity_liftEdges (p : K.EdgeWalk u v) (P : E → Prop)
    (hP : ∀ e ∈ p.edges, P e) (α : E → Bit) :
    (p.liftEdges P hP).parity (fun e => α e.val) = p.parity α := by
  induction p with
  | nil => rfl
  | cons e p ih => simp only [liftEdges, parity_cons, ih]

end EdgeWalk

theorem exists_edgePath_of_component_eq (g t : V) (hc : K.component g = K.component t) :
    ∃ p : K.EdgeWalk g t, p.IsPath := by
  have hz : K.CycleBalanced (0 : E → Bit) := by
    intro u v e p _
    rw [Pi.zero_apply, p.parity_zero, zero_add]
  obtain ⟨p⟩ := K.nonempty_edgeWalk_iff.mpr hc
  obtain ⟨q, hq, _⟩ := K.exists_path_same_parity 0 hz p
  exact ⟨q, hq⟩

theorem edgePathSupport_connected (g t : V) (hc : K.component g = K.component t) :
    (K.edgePathSupport g t).component g = (K.edgePathSupport g t).component t := by
  obtain ⟨p, hp⟩ := K.exists_edgePath_of_component_eq g t hc
  exact (p.liftEdges (K.OnEdgePath g t) (fun e he => ⟨p, hp, he⟩)).component_eq

/-- The manuscript's path-parity / relative-lift equivalence, with inactive
branches removed and all original edge identifiers retained. -/
theorem preferenceClass_iff_path_parity (α : E → Bit) (g t : V) (hgt : g ≠ t)
    (hc : K.component g = K.component t) (i : Bit) :
    (K.edgePathSupport g t).classOf ((K.edgePathSupport g t).twoBoundary g t)
        (fun e => α e.val) =
      (K.edgePathSupport g t).boundaryClass _ ((K.edgePathSupport g t).boundaryBit g t i) ↔
        ∀ p : K.EdgeWalk g t, p.IsPath → p.parity α = i := by
  let P := K.edgePathSupport g t
  constructor
  · intro h p hp
    let q := p.liftEdges (K.OnEdgePath g t) (fun e he => ⟨p, hp, he⟩)
    have he := q.parity_of_primitive (fun e => α e.val) g t hgt i h
    exact (EdgeWalk.parity_liftEdges p _ _ α).symm.trans he
  · intro h
    apply (P.common_path_parity_iff_relative (fun e => α e.val) g t hgt
      (K.edgePathSupport_allEdges g t)
      (P.nonempty_edgeWalk_iff.mpr (K.edgePathSupport_connected g t hc)) i).mp
    intro q hq
    let p := EdgeWalk.forgetEdges (K.OnEdgePath g t) q
    have hp : p.IsPath := by
      have he : p.support = q.support := EdgeWalk.support_forgetEdges _ q
      change p.support.Nodup
      rw [he]
      exact hq
    exact (EdgeWalk.parity_forgetEdges _ q α).symm.trans (h p hp)

theorem preferenceClass_lifts_distinct (g t : V) (hgt : g ≠ t)
    (hc : K.component g = K.component t) :
    (K.edgePathSupport g t).preferenceLambda g t ≠ 0 :=
  (K.edgePathSupport g t).preferenceLambda_ne_zero g t hgt (K.edgePathSupport_connected g t hc)

end FactorGraphDebate.Graph
