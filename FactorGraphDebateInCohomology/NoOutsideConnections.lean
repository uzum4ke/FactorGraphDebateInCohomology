module

public import FactorGraphDebateInCohomology.OutsideBranches
public import FactorGraphDebateInCohomology.GraphPaths

/-!
# Deleting every pin-path edge separates the support vertices
-/

@[expose] public section

namespace FactorGraphDebate.SimplePath

variable {V : Type*} {G H : SimpleGraph V} {g t u v : V}

theorem eq_of_outside_reachable (hle : H ≤ G)
    (hno : ∀ {a b}, H.Adj a b →
      ¬ ∃ p : G.Walk g t, p.IsPath ∧ s(a, b) ∈ p.edges)
    (hu : vertexSupport G g t u) (hv : vertexSupport G g t v)
    (hreach : H.Reachable u v) : u = v := by
  classical
  apply hreach.elim_path
  rintro ⟨p, hp⟩
  cases p with
  | nil => rfl
  | @cons _ b _ hab q =>
      have hpG : ((SimpleGraph.Walk.cons hab q).mapLe hle).IsPath := hp.mapLe hle
      let qG := q.mapLe hle
      have hqG : qG.IsPath := hp.of_cons.mapLe hle
      have hunot : u ∉ qG.support := by
        have hn := hpG.support_nodup
        simp only [SimpleGraph.Walk.mapLe, SimpleGraph.Walk.map_cons,
          SimpleGraph.Walk.support_cons, List.nodup_cons] at hn
        exact hn.1
      obtain ⟨w, hw, r, hr, hsub, hav⟩ :=
        first_contact qG hqG (vertexSupport G g t) hv
      have huw : u ≠ w := by
        intro he
        exact hunot (he.symm ▸ hsub r.end_mem_support)
      let l := (hle hab).toWalk
      have hl : l.IsPath := by
        simp [l, SimpleGraph.Adj.toWalk, SimpleGraph.Walk.isPath_def, (hle hab).ne]
      have hlr : (l.append r).IsPath := by
        apply append_of_single_intersection l r hl hr
        intro x hx hxr
        have hx' : x = u ∨ x = b := by simpa [l, SimpleGraph.Adj.toWalk] using hx
        rcases hx' with he | he
        · subst x
          exact (hunot (hsub hxr)).elim
        · exact he
      have havoid : ∀ x ∈ (l.append r).support,
          vertexSupport G g t x → x = u ∨ x = w := by
        intro x hx hP
        rcases (SimpleGraph.Walk.mem_support_append_iff l r).mp hx with hx | hx
        · have hx' : x = u ∨ x = b := by simpa [l, SimpleGraph.Adj.toWalk] using hx
          rcases hx' with he | he
          · exact Or.inl he
          · by_cases hxw : x = w
            · exact Or.inr hxw
            · exact (hav x (he.symm ▸ r.start_mem_support) hxw hP).elim
        · by_cases hxw : x = w
          · exact Or.inr hxw
          · exact (hav x hx hxw hP).elim
      obtain ⟨p, hp, he⟩ := outside_path_relevant (l.append r) hlr hu hw huw havoid
      exact (hno hab ⟨p, hp, he (by simp [l, SimpleGraph.Adj.toWalk])⟩).elim

end FactorGraphDebate.SimplePath
