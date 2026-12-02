module

public import FactorGraphDebateInCohomology.EdgePathSupport

/-! # Edge-labelled paths agree with the earlier simple-graph path support -/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E : Type*} (K : Graph V E)

namespace EdgeWalk

variable {K} {u v : V}

def toSimple : {u v : V} → (p : K.EdgeWalk u v) → p.IsPath → K.simpleGraph.Walk u v
  | _, _, .nil a, _ => .nil
  | a, b, .cons e p, hp =>
      .cons ⟨(fun he => (List.nodup_cons.mp hp).1 (he ▸ p.start_mem_support)), e.edge, e.ends⟩
        (toSimple p (List.nodup_cons.mp hp).2)

theorem support_toSimple (p : K.EdgeWalk u v) (hp : p.IsPath) :
    (p.toSimple hp).support = p.support := by
  induction p with
  | nil => rfl
  | @cons a b c e p ih =>
      change a :: (p.toSimple _).support = a :: p.support
      exact congrArg (List.cons a) (ih _)

theorem isPath_toSimple (p : K.EdgeWalk u v) (hp : p.IsPath) : (p.toSimple hp).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, p.support_toSimple hp]
  exact hp

theorem mem_edges_toSimple (p : K.EdgeWalk u v) (hp : p.IsPath) (e : E) (he : e ∈ p.edges) :
    s(K.src e, K.dst e) ∈ (p.toSimple hp).edges := by
  induction p with
  | nil => simp [edges] at he
  | @cons a b c f p ih =>
      change s(K.src e, K.dst e) ∈ s(a, b) :: (p.toSimple _).edges
      rcases List.mem_cons.mp he with he | he
      · subst e
        simp only [List.mem_cons]
        left
        rcases f.ends with hf | hf <;> simp only [hf.1, hf.2, Sym2.eq_swap]
      · exact List.mem_cons_of_mem _ (ih _ he)

end EdgeWalk

theorem simpleWalk_lift {u v : V} (p : K.simpleGraph.Walk u v) :
    ∃ q : K.EdgeWalk u v, q.support = p.support := by
  induction p with
  | nil => exact ⟨.nil _, rfl⟩
  | cons hab p ih =>
      obtain ⟨q, hq⟩ := ih
      obtain ⟨e, he⟩ := hab.2
      exact ⟨.cons ⟨e, he⟩ q, by simp only [EdgeWalk.support, SimpleGraph.Walk.support_cons, hq]⟩

theorem simpleWalk_lift_edge {u v : V} (p : K.simpleGraph.Walk u v) (e : E)
    (he : s(K.src e, K.dst e) ∈ p.edges) :
    ∃ q : K.EdgeWalk u v, q.support = p.support ∧ e ∈ q.edges := by
  induction p with
  | nil => simp at he
  | @cons a b c hab p ih =>
      rcases List.mem_cons.mp he with he | he
      · obtain ⟨q, hq⟩ := K.simpleWalk_lift p
        have hends : (K.src e = a ∧ K.dst e = b) ∨ (K.src e = b ∧ K.dst e = a) :=
          Sym2.eq_iff.mp he
        exact ⟨.cons ⟨e, hends⟩ q,
          by simp only [EdgeWalk.support, SimpleGraph.Walk.support_cons, hq], List.mem_cons_self⟩
      · obtain ⟨q, hq, heq⟩ := ih he
        obtain ⟨f, hf⟩ := hab.2
        exact ⟨.cons ⟨f, hf⟩ q,
          by simp only [EdgeWalk.support, SimpleGraph.Walk.support_cons, hq],
          List.mem_cons_of_mem _ heq⟩

theorem onEdgePath_iff_onPinPath (g t : V) (e : E) : K.OnEdgePath g t e ↔ K.OnPinPath g t e := by
  constructor
  · rintro ⟨p, hp, he⟩
    exact ⟨p.toSimple hp, p.isPath_toSimple hp, p.mem_edges_toSimple hp e he⟩
  · rintro ⟨p, hp, he⟩
    obtain ⟨q, hq, heq⟩ := K.simpleWalk_lift_edge p e he
    exact ⟨q, by simpa only [EdgeWalk.IsPath, hq] using hp.support_nodup, heq⟩

end FactorGraphDebate.Graph
