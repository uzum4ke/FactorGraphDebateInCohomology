module

public import FactorGraphDebateInCohomology.FirstContact

/-!
# Extending disjoint links through a first-contact path
-/

@[expose] public section

namespace FactorGraphDebate.SimplePath

variable {V : Type*} {G : SimpleGraph V} {g t u v w : V}

theorem append_of_single_intersection (a : G.Walk g u) (b : G.Walk u t)
    (ha : a.IsPath) (hb : b.IsPath)
    (hi : ∀ x ∈ a.support, x ∈ b.support → x = u) : (a.append b).IsPath := by
  rw [SimpleGraph.Walk.isPath_append]
  refine ⟨ha, ?_, ?_⟩
  · exact hb.tail
  · intro x hx hx'
    have hxB : x ∈ b.support := List.mem_of_mem_tail hx'
    have he := hi x hx hxB
    subst x
    have hnodup := hb.support_nodup
    rw [← b.cons_tail_support, List.nodup_cons] at hnodup
    exact hnodup.1 hx'

structure LinkPair (P : V → Prop) (g t u v : V) where
  left : G.Walk g u
  right : G.Walk v t
  left_path : left.IsPath
  right_path : right.IsPath
  disjoint : left.support.Disjoint right.support
  left_within : ∀ x ∈ left.support, P x
  right_within : ∀ x ∈ right.support, P x

def LinkPair.toOuterLinks {P : V → Prop} (h : LinkPair (G := G) P g t u v) :
    OuterLinks (G := G) g t u v :=
  Or.inl ⟨h.left, h.right, h.left_path, h.right_path, h.disjoint⟩

def LinkPair.reverse {P : V → Prop} (h : LinkPair (G := G) P g t u v) :
    LinkPair (G := G) P t g v u where
  left := h.right.reverse
  right := h.left.reverse
  left_path := h.right_path.reverse
  right_path := h.left_path.reverse
  disjoint := by simpa only [SimpleGraph.Walk.support_reverse, List.disjoint_reverse_left,
    List.disjoint_reverse_right] using h.disjoint.symm
  left_within x hx := h.right_within x (by simpa using hx)
  right_within x hx := h.left_within x (by simpa using hx)

def LinkPair.extend_right {P : V → Prop} (h : LinkPair (G := G) P g t u w)
    (r : G.Walk v w) (hr : r.IsPath)
    (havoid : ∀ x ∈ r.support, x ≠ w → ¬ P x) :
    LinkPair (G := G) (fun x => P x ∨ x ∈ r.support) g t u v where
  left := h.left
  right := r.append h.right
  left_path := h.left_path
  right_path := append_of_single_intersection r h.right hr h.right_path (by
    intro x hx hxr
    by_contra hne
    exact havoid x hx hne (h.right_within x hxr))
  disjoint := by
    intro x hx hxr
    rcases (SimpleGraph.Walk.mem_support_append_iff r h.right).mp hxr with hrx | hright
    · have he : x = w := by
        by_contra hne
        exact havoid x hrx hne (h.left_within x hx)
      subst x
      exact h.disjoint hx h.right.start_mem_support
    · exact h.disjoint hx hright
  left_within x hx := Or.inl (h.left_within x hx)
  right_within x hx := by
    rcases (SimpleGraph.Walk.mem_support_append_iff r h.right).mp hx with hx | hx
    · exact Or.inr hx
    · exact Or.inl (h.right_within x hx)

end FactorGraphDebate.SimplePath
