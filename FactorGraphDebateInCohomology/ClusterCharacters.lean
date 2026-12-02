module

public import FactorGraphDebateInCohomology.RandomCluster
public import FactorGraphDebateInCohomology.Characters

/-!
# The pin character on a cluster: connection or cancellation
-/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E : Type*} [Fintype V] [Fintype E] (K : Graph V E)

open Classical in
theorem cluster_character_sum (A : Finset E) (g t : V) :
    (∑ s : K.clusterSpace A, spin (s.val g + s.val t)) =
      K.clusterMultiplicity A * K.clusterConnection A g t := by
  classical
  let F := K.restrictEdges (fun e => e ∈ A)
  by_cases hc : F.component g = F.component t
  · have he (s : K.clusterSpace A) : s.val g = s.val t :=
      F.eq_of_component_eq s.val (fun e => s.property e.val e.property) hc
    have hterm (s : K.clusterSpace A) : spin (s.val g + s.val t) = 1 := by
      rw [he, bit_add_self, spin_zero]
    have hconn : K.clusterConnection A g t = 1 := by
      change (if F.component g = F.component t then (1 : ℝ) else 0) = 1
      exact ite_eq_left hc
    rw [hconn, mul_one]
    simpa only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using
      (K.clusterMultiplicity_eq_card A).symm
  · let c : V → Bit := fun v => if F.component v = F.component t then 1 else 0
    have hg : c g = 0 := ite_eq_right hc
    have ht : c t = 1 := ite_eq_left rfl
    have hflat : c ∈ K.clusterSpace A := by
      intro e he
      change (if F.component (K.src e) = F.component t then _ else _) =
        (if F.component (K.dst e) = F.component t then _ else _)
      rw [show F.component (K.src e) = F.component (K.dst e) from F.component_src_eq_dst ⟨e, he⟩]
    let u : K.clusterSpace A := ⟨c, hflat⟩
    have hsign (s : K.clusterSpace A) :
        spin (((Equiv.addRight u) s).val g + ((Equiv.addRight u) s).val t) =
          -spin (s.val g + s.val t) := by
      have happly : ((Equiv.addRight u) s).val = s.val + c := rfl
      rw [happly]
      simp only [Pi.add_apply, hg, ht, add_zero, ← add_assoc, spin_add, spin_one, mul_neg_one]
    have hs : (∑ s : K.clusterSpace A, spin (s.val g + s.val t)) =
        -(∑ s : K.clusterSpace A, spin (s.val g + s.val t)) := by
      calc
        _ = ∑ s : K.clusterSpace A,
            spin (((Equiv.addRight u) s).val g + ((Equiv.addRight u) s).val t) :=
          (Equiv.sum_comp (Equiv.addRight u) _).symm
        _ = _ := by simp only [hsign, Finset.sum_neg_distrib]
    have hz : (∑ s : K.clusterSpace A, spin (s.val g + s.val t)) = 0 := by linarith
    have hconn : K.clusterConnection A g t = 0 := by
      change (if F.component g = F.component t then (1 : ℝ) else 0) = 0
      exact ite_eq_right hc
    rw [hz, hconn, mul_zero]

end FactorGraphDebate.Graph
