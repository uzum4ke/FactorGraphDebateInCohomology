module

public import FactorGraphDebateInCohomology.PreferenceClass
public import FactorGraphDebateInCohomology.PreferredRevelation

/-! # One active pin-path support suffices for every transcript -/

@[expose] public section

namespace FactorGraphDebate.Graph

theorem pinOdds_congr_fintype {V E : Type*} [Fintype V] (K : Graph V E)
    (F G : Fintype E) (z w : E → ℝ) (h : z = w) (g t : V) :
    @pinOdds V E inferInstance F K z g t = @pinOdds V E inferInstance G K w g t := by
  cases Subsingleton.elim F G
  subst w
  rfl

variable {V E C : Type*} [Fintype V] [Fintype E] (K : Graph V E)

noncomputable def activeGraphFor (z : E → ℝ) : Graph V {e // z e ≠ 1} :=
  K.restrictEdges (fun e => z e ≠ 1)

noncomputable def activePathGraph (z : E → ℝ) (g t : V) :
    Graph V {e : {e : E // z e ≠ 1} // (K.activeGraphFor z).OnPinPath g t e} :=
  (K.activeGraphFor z).pinPathSupport g t

theorem pinPathSupport_allEdges (g t : V) : (K.pinPathSupport g t).AllEdgesOnPaths g t := by
  intro e
  obtain ⟨p, hp, he⟩ := (K.onEdgePath_iff_onPinPath g t e.val).mpr e.property
  have hP (f : E) (hf : f ∈ p.edges) : K.OnPinPath g t f :=
    (K.onEdgePath_iff_onPinPath g t f).mp ⟨p, hp, hf⟩
  let q := p.liftEdges (K.OnPinPath g t) hP
  have hq : q.IsPath := by
    have hs : q.support = p.support := EdgeWalk.support_liftEdges p _ _
    change q.support.Nodup
    rw [hs]
    exact hp
  refine ⟨q, hq, ?_⟩
  have hs : q.edges.map Subtype.val = p.edges := EdgeWalk.edges_liftEdges p _ _
  have hm : e.val ∈ q.edges.map Subtype.val := hs.symm ▸ he
  obtain ⟨f, hf, heq⟩ := List.mem_map.mp hm
  exact (Subtype.ext heq : f = e) ▸ hf

theorem pinPathSupport_connected (g t : V) (hc : K.component g = K.component t) :
    (K.pinPathSupport g t).component g = (K.pinPathSupport g t).component t := by
  obtain ⟨p, hp⟩ := K.exists_edgePath_of_component_eq g t hc
  have hP (f : E) (hf : f ∈ p.edges) : K.OnPinPath g t f :=
    (K.onEdgePath_iff_onPinPath g t f).mp ⟨p, hp, hf⟩
  exact (p.liftEdges (K.OnPinPath g t) hP).component_eq

open Classical in
/-- Delete the globally unit comparisons and all branches outside the full
active path support. The equality holds simultaneously for every transcript. -/
theorem masked_pinOdds_eq_activePath (z : E → ℝ) (hz : ∀ e, 0 < z e)
    (tag : E → Finset C) (S : Finset C) (g t : V) (hgt : g ≠ t) :
    K.pinOdds (neutralize (fun e => tag e ⊆ S) z) g t =
      (K.activePathGraph z g t).pinOdds
        (neutralize (fun e => tag e.val.val ⊆ S) (fun e => z e.val.val)) g t := by
  classical
  let w := neutralize (fun e => tag e ⊆ S) z
  have hw : neutralize (fun e => z e ≠ 1) w = w := by
    funext e
    by_cases he : z e = 1
    · simp only [neutralize, ite_eq_right (not_not.mpr he)]
      dsimp only [w, neutralize]
      split_ifs <;> simp only [he]
    · exact ite_eq_left he
  have hdel := K.pinOdds_neutralize (fun e => z e ≠ 1) w g t
  rw [hw] at hdel
  have hpath := (K.activeGraphFor z).pinOdds_eq_pathSupport (fun e => w e.val)
    (fun e => neutralize_pos _ z hz e.val) g t hgt
  apply hdel.trans
  convert hpath using 1
  · dsimp only [activeGraphFor]
    exact pinOdds_congr_fintype _ _ _ _ _ rfl _ _
  · dsimp only [activePathGraph, activeGraphFor]
    apply pinOdds_congr_fintype
    funext e
    rfl

end FactorGraphDebate.Graph
