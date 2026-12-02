module

public import FactorGraphDebateInCohomology.AnyTwoLinks

/-!
# The outer links can be chosen inside the pin-path support
-/

@[expose] public section

namespace FactorGraphDebate.SimplePath

variable {V : Type*} {G : SimpleGraph V} {g t u v w : V}

def LinkPair.mapPredicate {P Q : V → Prop} (h : LinkPair (G := G) P g t u v)
    (hPQ : ∀ x, P x → Q x) : LinkPair (G := G) Q g t u v where
  left := h.left
  right := h.right
  left_path := h.left_path
  right_path := h.right_path
  disjoint := h.disjoint
  left_within x hx := hPQ x (h.left_within x hx)
  right_within x hx := hPQ x (h.right_within x hx)

def LinksWithin (P : V → Prop) (g t u v : V) : Prop :=
  Nonempty (LinkPair (G := G) P g t u v) ∨ Nonempty (LinkPair (G := G) P g t v u)

theorem linksWithin_contact (p : G.Walk g t) (hp : p.IsPath)
    (hu : u ∈ p.support) (hw : w ∈ p.support) (huw : u ≠ w)
    (r : G.Walk v w) (hr : r.IsPath)
    (havoid : ∀ x ∈ r.support, x ≠ w → x ∉ p.support) :
    LinksWithin (G := G) (fun x => x ∈ p.support ∨ x ∈ r.support) g t u v := by
  rcases linkPair_on_one_path p hp hu hw huw with h | h
  · obtain ⟨h⟩ := h
    exact Or.inl ⟨h.extend_right r hr havoid⟩
  · obtain ⟨h⟩ := h
    exact Or.inr ⟨(h.reverse.extend_right r hr havoid).reverse⟩

theorem linksWithin_two_paths (p q : G.Walk g t) (hp : p.IsPath) (hq : q.IsPath)
    (hu : u ∈ p.support) (hv : v ∈ q.support) (huv : u ≠ v) :
    LinksWithin (G := G) (fun x => x ∈ p.support ∨ x ∈ q.support) g t u v := by
  classical
  by_cases hvp : v ∈ p.support
  · rcases linkPair_on_one_path p hp hu hvp huv with h | h
    · obtain ⟨h⟩ := h
      exact Or.inl ⟨h.mapPredicate (fun _ hx => Or.inl hx)⟩
    · obtain ⟨h⟩ := h
      exact Or.inr ⟨h.mapPredicate (fun _ hx => Or.inl hx)⟩
  obtain ⟨a, b, ha, hb, heq⟩ := hq.mem_support_iff_exists_append.mp hv
  subst q
  obtain ⟨w₁, hw₁, r₁, hr₁, hs₁, hav₁⟩ :=
    first_contact a.reverse ha.reverse (fun x => x ∈ p.support) p.start_mem_support
  obtain ⟨w₂, hw₂, r₂, hr₂, hs₂, hav₂⟩ :=
    first_contact b hb (fun x => x ∈ p.support) p.end_mem_support
  have hsub₁ : r₁.support ⊆ (a.append b).support := by
    intro x hx
    apply SimpleGraph.Walk.support_subset_support_append_left a b
    simpa using hs₁ hx
  have hsub₂ : r₂.support ⊆ (a.append b).support :=
    fun _ hx => SimpleGraph.Walk.support_subset_support_append_right a b (hs₂ hx)
  have h12 : w₁ ≠ w₂ := by
    intro he
    have hwA : w₁ ∈ a.support := by simpa using hs₁ r₁.end_mem_support
    have hwB : w₁ ∈ b.support := he.symm ▸ hs₂ r₂.end_mem_support
    have hne : w₁ ≠ v := by intro h; exact hvp (h ▸ hw₁)
    exact hq.ne_of_mem_support_of_append hne hwA hwB rfl
  have hmap {w : V} {r : G.Walk v w} (hsub : r.support ⊆ (a.append b).support)
      (h : LinksWithin (G := G) (fun x => x ∈ p.support ∨ x ∈ r.support) g t u v) :
      LinksWithin (G := G) (fun x => x ∈ p.support ∨ x ∈ (a.append b).support) g t u v := by
    rcases h with h | h
    · obtain ⟨h⟩ := h
      exact Or.inl ⟨h.mapPredicate (fun _ hx => hx.imp_right (fun hmem => hsub hmem))⟩
    · obtain ⟨h⟩ := h
      exact Or.inr ⟨h.mapPredicate (fun _ hx => hx.imp_right (fun hmem => hsub hmem))⟩
  by_cases huw : u = w₁
  · have huw₂ : u ≠ w₂ := by simpa only [huw] using h12
    exact hmap hsub₂ (linksWithin_contact p hp hu hw₂ huw₂ r₂ hr₂ hav₂)
  · exact hmap hsub₁ (linksWithin_contact p hp hu hw₁ huw r₁ hr₁ hav₁)

end FactorGraphDebate.SimplePath
