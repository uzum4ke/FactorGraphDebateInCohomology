module

public import FactorGraphDebateInCohomology.EdgeWalkCuts

/-! # Simple subpaths and concatenation for edge-labelled walks -/

@[expose] public section

namespace FactorGraphDebate.Graph.EdgeWalk

variable {V E : Type*} {K : Graph V E} {u v w x : V}

theorem support_sublist_append_left (p : K.EdgeWalk u v) (q : K.EdgeWalk v w) :
    p.support.Sublist (p.append q).support := by
  induction p with
  | nil => exact List.singleton_sublist.mpr q.start_mem_support
  | cons e p ih => exact List.Sublist.cons_cons _ (ih q)

theorem support_sublist_append_right (p : K.EdgeWalk u v) (q : K.EdgeWalk v w) :
    q.support.Sublist (p.append q).support := by
  induction p with
  | nil => exact List.Sublist.refl _
  | cons e p ih => exact List.Sublist.cons _ (ih q)

theorem IsPath.of_append_left {p : K.EdgeWalk u v} {q : K.EdgeWalk v w}
    (hp : (p.append q).IsPath) : p.IsPath :=
  List.Nodup.sublist (support_sublist_append_left p q) hp

theorem IsPath.of_append_right {p : K.EdgeWalk u v} {q : K.EdgeWalk v w}
    (hp : (p.append q).IsPath) : q.IsPath :=
  List.Nodup.sublist (support_sublist_append_right p q) hp

theorem split_at_vertex (p : K.EdgeWalk u v) (x : V) (hx : x ∈ p.support) :
    ∃ (l : K.EdgeWalk u x) (r : K.EdgeWalk x v), p = l.append r := by
  induction p with
  | nil a =>
      have he : x = a := List.mem_singleton.mp hx
      subst x
      exact ⟨.nil _, .nil _, rfl⟩
  | @cons a b c e p ih =>
      rcases List.mem_cons.mp hx with h | hx
      · subst x
        exact ⟨.nil _, .cons e p, rfl⟩
      · obtain ⟨l, r, he⟩ := ih hx
        exact ⟨.cons e l, r, by rw [he]; rfl⟩

theorem IsPath.eq_nil {p : K.EdgeWalk u u} (hp : p.IsPath) : p = .nil u := by
  cases p with
  | nil => rfl
  | cons e p => exact ((List.nodup_cons.mp hp).1 p.end_mem_support).elim

theorem IsPath.append {p : K.EdgeWalk u v} {q : K.EdgeWalk v w}
    (hp : p.IsPath) (hq : q.IsPath)
    (hinter : ∀ x ∈ p.support, x ∈ q.support → x = v) : (p.append q).IsPath := by
  induction p with
  | nil => exact hq
  | @cons a b c e p ih =>
      obtain ⟨ha, hp'⟩ := List.nodup_cons.mp hp
      have haq : a ∉ q.support := by
        intro h
        have hac := hinter a (by simp [support]) h
        exact ha (hac ▸ p.end_mem_support)
      apply List.nodup_cons.mpr
      constructor
      · intro h
        rcases (mem_support_append p q a).mp h with h | h
        · exact ha h
        · exact haq h
      · exact ih hp' hq (fun x hx hq => hinter x (List.mem_cons_of_mem _ hx) hq)

end FactorGraphDebate.Graph.EdgeWalk
