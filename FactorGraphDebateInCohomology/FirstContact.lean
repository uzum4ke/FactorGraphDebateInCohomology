module

public import FactorGraphDebateInCohomology.PathLinks
public import Lean.Elab.Tactic.Omega

/-!
# First contact of a simple path with a vertex set
-/

@[expose] public section

namespace FactorGraphDebate.SimplePath

variable {V : Type*} {G : SimpleGraph V} {u v : V}

theorem first_contact (q : G.Walk u v) (hq : q.IsPath) (P : V → Prop) (hv : P v) :
    ∃ w, P w ∧ ∃ r : G.Walk u w, r.IsPath ∧ r.support ⊆ q.support ∧
      ∀ x ∈ r.support, x ≠ w → ¬ P x := by
  classical
  have hex : ∃ n : ℕ, n ≤ q.length ∧ P (q.getVert n) :=
    ⟨q.length, le_refl _, by simpa using hv⟩
  let n := Nat.find hex
  have hn : n ≤ q.length ∧ P (q.getVert n) := Nat.find_spec hex
  refine ⟨q.getVert n, hn.2, q.take n, hq.take n, ?_, ?_⟩
  · intro x hx
    rw [SimpleGraph.Walk.support_take] at hx
    exact List.mem_of_mem_take hx
  · intro x hx hne hPx
    obtain ⟨k, hkx, hk⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
    have hkn : k ≤ n := by
      simpa only [SimpleGraph.Walk.take_length, Nat.min_eq_left hn.1] using hk
    have he : q.getVert k = x := by
      simpa only [SimpleGraph.Walk.take_getVert, Nat.min_eq_right hkn] using hkx
    have hlt : k < n := by
      have hne' : k ≠ n := by intro h; exact hne (h ▸ he.symm)
      omega
    have hnk : n ≤ k := Nat.find_min' hex ⟨hkn.trans hn.1, he ▸ hPx⟩
    omega

end FactorGraphDebate.SimplePath
