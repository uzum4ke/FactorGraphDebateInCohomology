module

public import FactorGraphDebateInCohomology.ActiveTaggedBalance
public import FactorGraphDebateInCohomology.EdgeMaps

/-! # New path edges in the reduced graph and in the original presentation -/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E C : Type*} [Fintype V] [Fintype E] (K : Graph V E)

def NewActivePath (z : E → ℝ) (tag : E → Finset C) (g t : V) (S T : Finset C) : Prop :=
  ∃ p : K.EdgeWalk g t, p.IsPath ∧
    (∀ e ∈ p.edges, z e ≠ 1 ∧ tag e ⊆ T) ∧ ∃ e ∈ p.edges, ¬tag e ⊆ S

theorem newActivePath_iff_reduced (z : E → ℝ) (tag : E → Finset C)
    (g t : V) (S T : Finset C) :
    K.NewActivePath z tag g t S T ↔
      ∃ e : {e : K.ActivePathEdge z g t // K.activePathTag z g t tag e ⊆ T},
        ((K.activePathGraph z g t).revealedGraph (K.activePathTag z g t tag) T).OnPinPath g t e ∧
          ¬K.activePathTag z g t tag e.val ⊆ S := by
  classical
  let A := K.activeGraphFor z
  let P := K.activePathGraph z g t
  let R := P.revealedGraph (K.activePathTag z g t tag) T
  constructor
  · rintro ⟨p, hp, hactive, e, he, hnew⟩
    let pA := p.liftEdges (fun f => z f ≠ 1) (fun f hf => (hactive f hf).1)
    have hsA : pA.support = p.support := EdgeWalk.support_liftEdges p _ _
    have heA : pA.edges.map Subtype.val = p.edges := EdgeWalk.edges_liftEdges p _ _
    have hpA : pA.IsPath := by change pA.support.Nodup; rw [hsA]; exact hp
    have hP (f : {f : E // z f ≠ 1}) (hf : f ∈ pA.edges) : A.OnPinPath g t f :=
      (A.onEdgePath_iff_onPinPath g t f).mp ⟨pA, hpA, hf⟩
    let pP := pA.liftEdges (A.OnPinPath g t) hP
    have hsP : pP.support = pA.support := EdgeWalk.support_liftEdges pA _ _
    have heP : pP.edges.map Subtype.val = pA.edges := EdgeWalk.edges_liftEdges pA _ _
    have hT (f : K.ActivePathEdge z g t) (hf : f ∈ pP.edges) :
        K.activePathTag z g t tag f ⊆ T := by
      have hfA : f.val ∈ pA.edges := heP ▸ List.mem_map.mpr ⟨f, hf, rfl⟩
      have hfE : f.val.val ∈ p.edges := heA ▸ List.mem_map.mpr ⟨f.val, hfA, rfl⟩
      exact (hactive _ hfE).2
    let pR := pP.liftEdges (fun f => K.activePathTag z g t tag f ⊆ T) hT
    have hsR : pR.support = pP.support := EdgeWalk.support_liftEdges pP _ _
    have heR : pR.edges.map Subtype.val = pP.edges := EdgeWalk.edges_liftEdges pP _ _
    have hpR : pR.IsPath := by
      change pR.support.Nodup
      rw [hsR, hsP, hsA]
      exact hp
    obtain ⟨eA, heA', hvalA⟩ := List.mem_map.mp (heA.symm ▸ he)
    obtain ⟨eP, heP', hvalP⟩ := List.mem_map.mp (heP.symm ▸ heA')
    obtain ⟨eR, heR', hvalR⟩ := List.mem_map.mp (heR.symm ▸ heP')
    refine ⟨eR, (R.onEdgePath_iff_onPinPath g t eR).mp ⟨pR, hpR, heR'⟩, ?_⟩
    intro h
    apply hnew
    change tag eR.val.val.val ⊆ S at h
    simpa only [hvalR, hvalP, hvalA] using h
  · rintro ⟨e, he, hnew⟩
    obtain ⟨p, hp, hep⟩ := (R.onEdgePath_iff_onPinPath g t e).mpr he
    let f : {f : K.ActivePathEdge z g t // K.activePathTag z g t tag f ⊆ T} → E :=
      fun f => f.val.val.val
    let q := p.mapEdges f (fun _ => rfl) (fun _ => rfl)
    have hs : q.support = p.support := EdgeWalk.support_mapEdges f _ _ p
    have hes : q.edges = p.edges.map f := EdgeWalk.edges_mapEdges f _ _ p
    refine ⟨q, ?_, ?_, f e, ?_, hnew⟩
    · change q.support.Nodup
      rw [hs]
      exact hp
    · intro a ha
      rw [hes] at ha
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
      exact ⟨b.val.val.property, b.property⟩
    · rw [hes]
      exact List.mem_map.mpr ⟨e, hep, rfl⟩

end FactorGraphDebate.Graph
