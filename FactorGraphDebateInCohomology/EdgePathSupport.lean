module

public import FactorGraphDebateInCohomology.PathCycleBalance

/-! # The union of simple edge-labelled pin paths -/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E : Type*} (K : Graph V E)

def OnEdgePath (g t : V) (e : E) : Prop :=
  ∃ p : K.EdgeWalk g t, p.IsPath ∧ e ∈ p.edges

def edgePathSupport (g t : V) : Graph V {e // K.OnEdgePath g t e} :=
  K.restrictEdges (K.OnEdgePath g t)

namespace EdgeWalk

variable {K} {u v : V}

def liftEdges : {u v : V} → (p : K.EdgeWalk u v) → (P : E → Prop) →
    (∀ e ∈ p.edges, P e) → (K.restrictEdges P).EdgeWalk u v
  | _, _, .nil a, _, _ => .nil a
  | _, _, .cons e p, P, hP =>
      .cons ⟨⟨e.edge, hP _ List.mem_cons_self⟩, e.ends⟩
        (liftEdges p P (fun f hf => hP f (List.mem_cons_of_mem _ hf)))

theorem support_liftEdges (p : K.EdgeWalk u v) (P : E → Prop) (hP : ∀ e ∈ p.edges, P e) :
    (p.liftEdges P hP).support = p.support := by
  induction p with
  | nil => rfl
  | cons e p ih => simp only [liftEdges, support, ih]

theorem edges_liftEdges (p : K.EdgeWalk u v) (P : E → Prop) (hP : ∀ e ∈ p.edges, P e) :
    ((p.liftEdges P hP).edges.map Subtype.val) = p.edges := by
  induction p with
  | nil => rfl
  | cons e p ih => simp only [liftEdges, edges, List.map_cons, ih]

end EdgeWalk

theorem edgePathSupport_allEdges (g t : V) : (K.edgePathSupport g t).AllEdgesOnPaths g t := by
  intro e
  obtain ⟨p, hp, he⟩ := e.property
  let q := p.liftEdges (K.OnEdgePath g t) (fun f hf => ⟨p, hp, hf⟩)
  have hq : q.IsPath := by
    change q.support.Nodup
    have hs : q.support = p.support := EdgeWalk.support_liftEdges p _ _
    rw [hs]
    exact hp
  refine ⟨q, hq, ?_⟩
  have hm : e.val ∈ q.edges.map Subtype.val := by
    have hs : q.edges.map Subtype.val = p.edges := EdgeWalk.edges_liftEdges p _ _
    rw [hs]
    exact he
  obtain ⟨f, hf, heq⟩ := List.mem_map.mp hm
  have hfe : f = e := Subtype.ext heq
  exact hfe ▸ hf

end FactorGraphDebate.Graph
