module

public import FactorGraphDebateInCohomology.PathBoundary
public import FactorGraphDebateInCohomology.DiscardedComponents
public import FactorGraphDebateInCohomology.DisconnectedPins
public import FactorGraphDebateInCohomology.GraphConnectivity

/-!
# Only simple pin-to-pin paths affect the odds
-/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E : Type*} [Fintype V] [Fintype E] (K : Graph V E)

open Classical in
/-- The cancellation half of the paper's path-support theorem. -/
theorem pinOdds_eq_pathSupport (z : E → ℝ) (hz : ∀ e, 0 < z e)
    (g t : V) (hgt : g ≠ t) :
    K.pinOdds z g t = (K.pinPathSupport g t).pinOdds (fun e => z e.val) g t := by
  classical
  by_cases hc : K.component g = K.component t
  · obtain ⟨q⟩ := K.reachable_of_component_eq hc
    have hg : g ∈ K.pathBoundary g t :=
      (K.mem_pathBoundary g t g).2 ⟨q.bypass, q.bypass_isPath, q.bypass.start_mem_support⟩
    have ht : t ∈ K.pathBoundary g t :=
      (K.mem_pathBoundary g t t).2 ⟨q.bypass, q.bypass_isPath, q.bypass.end_mem_support⟩
    exact K.pinOdds_delete (K.pathBoundary g t) (K.OnPinPath g t)
      (fun _ he => K.pathBoundary_src he) (fun _ he => K.pathBoundary_dst he)
      (K.outsideGraph_boundary_injective g t) z hz g t hgt hg ht
  · have hn : ∀ e, ¬ K.OnPinPath g t e := by
      rintro e ⟨p, _, _⟩
      exact hc (K.component_eq_of_reachable p.reachable)
    let : IsEmpty {e : E // K.OnPinPath g t e} := ⟨fun e => hn e.val e.property⟩
    have hc' : (K.pinPathSupport g t).component g ≠ (K.pinPathSupport g t).component t := by
      intro he
      exact hgt ((K.pinPathSupport g t).eq_of_component_eq id (fun e => isEmptyElim e) he)
    rw [K.pinOdds_eq_one_of_disconnected z hz g t hc,
      (K.pinPathSupport g t).pinOdds_eq_one_of_disconnected _ (fun e => hz e.val) g t hc']

end FactorGraphDebate.Graph
