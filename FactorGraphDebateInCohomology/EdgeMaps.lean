module

public import FactorGraphDebateInCohomology.PreferenceClass

/-! # Vertex-preserving maps of edge-labelled paths -/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E F : Type*} {K : Graph V E} {L : Graph V F}

namespace EdgeWalk

def mapEdges (f : E → F) (hs : ∀ e, L.src (f e) = K.src e)
    (hd : ∀ e, L.dst (f e) = K.dst e) :
    {u v : V} → K.EdgeWalk u v → L.EdgeWalk u v
  | _, _, .nil a => .nil a
  | _, _, .cons e p => .cons
      ⟨f e.edge, by simpa only [hs, hd] using e.ends⟩ (mapEdges f hs hd p)

theorem support_mapEdges (f : E → F) (hs : ∀ e, L.src (f e) = K.src e)
    (hd : ∀ e, L.dst (f e) = K.dst e) {u v : V} (p : K.EdgeWalk u v) :
    (p.mapEdges f hs hd).support = p.support := by
  induction p with
  | nil => rfl
  | cons e p ih => simp only [mapEdges, support, ih]

theorem edges_mapEdges (f : E → F) (hs : ∀ e, L.src (f e) = K.src e)
    (hd : ∀ e, L.dst (f e) = K.dst e) {u v : V} (p : K.EdgeWalk u v) :
    (p.mapEdges f hs hd).edges = p.edges.map f := by
  induction p with
  | nil => rfl
  | cons e p ih => simp only [mapEdges, edges, List.map_cons, ih]

end EdgeWalk

theorem onPinPath_map (f : E → F) (hs : ∀ e, L.src (f e) = K.src e)
    (hd : ∀ e, L.dst (f e) = K.dst e) {g t : V} {e : E} (he : K.OnPinPath g t e) :
    L.OnPinPath g t (f e) := by
  obtain ⟨p, hp, hep⟩ := (K.onEdgePath_iff_onPinPath g t e).mpr he
  apply (L.onEdgePath_iff_onPinPath g t (f e)).mp
  refine ⟨p.mapEdges f hs hd, ?_, ?_⟩
  · change (p.mapEdges f hs hd).support.Nodup
    rw [EdgeWalk.support_mapEdges]
    exact hp
  · rw [EdgeWalk.edges_mapEdges]
    exact List.mem_map.mpr ⟨e, hep, rfl⟩

end FactorGraphDebate.Graph
