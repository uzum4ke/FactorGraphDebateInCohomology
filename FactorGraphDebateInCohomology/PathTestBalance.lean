module

public import FactorGraphDebateInCohomology.ActiveTaggedBalance
public import FactorGraphDebateInCohomology.PreferredPathSigns

/-! # A vanishing opposite-path certificate supplies the active relative lift -/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E : Type*} [Fintype V] [Fintype E] (K : Graph V E)

namespace EdgeWalk

variable {K} {g t : V}

theorem edges_forgetEdges (P : E → Prop) (p : (K.restrictEdges P).EdgeWalk g t) :
    (forgetEdges P p).edges = p.edges.map Subtype.val := by
  induction p with
  | nil => rfl
  | cons e p ih => simp only [forgetEdges, edges, List.map_cons, ih]

end EdgeWalk

theorem active_lift_of_no_opposite_path (z : E → ℝ) (hz : ∀ e, 0 < z e)
    (g t : V) (hgt : g ≠ t) (i : Bit)
    (hb : K.pathSignCertificate (fun e => Path.edgeBias (z e)) g t (-spin i) = 0) :
    K.HasActiveLift z g t i := by
  classical
  let A := K.activeGraphFor z
  let P := K.activePathGraph z g t
  have hall := (K.pathSignCertificate_zero_iff _ g t (-spin i)).mp hb
  by_cases hc : P.component g = P.component t
  · apply (P.common_path_parity_iff_relative (K.activePreference z g t) g t hgt
      (A.pinPathSupport_allEdges g t) (P.nonempty_edgeWalk_iff.mpr hc) i).mp
    intro q hq
    let pA := EdgeWalk.forgetEdges (A.OnPinPath g t) q
    let p := EdgeWalk.forgetEdges (fun e => z e ≠ 1) pA
    have hsA : pA.support = q.support := EdgeWalk.support_forgetEdges _ q
    have hs : p.support = pA.support := EdgeWalk.support_forgetEdges _ pA
    have hp : p.IsPath := by
      change p.support.Nodup
      rw [hs, hsA]
      exact hq
    have ha (e : E) (he : e ∈ p.edges) : z e ≠ 1 := by
      have he' : e ∈ pA.edges.map Subtype.val := by
        rwa [show p.edges = pA.edges.map Subtype.val from EdgeWalk.edges_forgetEdges _ pA] at he
      obtain ⟨f, _, rfl⟩ := List.mem_map.mp he'
      exact f.property
    have hnz : spin i * (∏ e ∈ p.edges.toFinset, Path.edgeBias (z e)) ≠ 0 :=
      mul_ne_zero (spin_ne_zero i) (Finset.prod_ne_zero_iff.mpr
        (fun e he => (edgeBias_ne_zero_iff _ (hz e)).mpr (ha e (List.mem_toFinset.mp he))))
    have hsign := hall p hp
    have hpos : 0 < spin i * (∏ e ∈ p.edges.toFinset, Path.edgeBias (z e)) := by
      have hnonneg : 0 ≤ spin i * (∏ e ∈ p.edges.toFinset, Path.edgeBias (z e)) := by
        nlinarith only [hsign]
      exact lt_of_le_of_ne hnonneg hnz.symm
    have hpar := (p.path_product_sign_iff hp z hz ha i).mp hpos
    have h₁ := EdgeWalk.parity_forgetEdges (fun e => z e ≠ 1) pA (fun e => preferredBit (z e))
    have h₂ := EdgeWalk.parity_forgetEdges (A.OnPinPath g t) q
      (fun e => preferredBit (z e.val))
    exact h₂.symm.trans (h₁.symm.trans hpar)
  · letI : IsEmpty (K.ActivePathEdge z g t) := ⟨fun e => by
      obtain ⟨p, _, _⟩ := A.pinPathSupport_allEdges g t e
      exact hc p.component_eq⟩
    apply (P.relative_preference_iff g t hgt (K.activePreference z g t) i).mpr
    let u : V → Bit := fun v => if v = t then i else 0
    refine ⟨u, ite_eq_right hgt, ite_eq_left rfl, ?_⟩
    funext e
    exact isEmptyElim e

end FactorGraphDebate.Graph
