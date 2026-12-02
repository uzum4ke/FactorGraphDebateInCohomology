module

public import FactorGraphDebateInCohomology.TwoLinks

/-!
# Two disjoint outer links for any two vertices of the pin-path support
-/

@[expose] public section

namespace FactorGraphDebate.SimplePath

variable {V : Type*} {G : SimpleGraph V} {g t u v w : V}

theorem outerLinks_of_contact (p : G.Walk g t) (hp : p.IsPath)
    (hu : u ∈ p.support) (hw : w ∈ p.support) (huw : u ≠ w)
    (r : G.Walk v w) (hr : r.IsPath)
    (havoid : ∀ x ∈ r.support, x ≠ w → x ∉ p.support) :
    OuterLinks (G := G) g t u v := by
  rcases linkPair_on_one_path p hp hu hw huw with h | h
  · obtain ⟨h⟩ := h
    exact (h.extend_right r hr havoid).toOuterLinks
  · obtain ⟨h⟩ := h
    let h' := (h.reverse.extend_right r hr havoid).reverse
    exact Or.inr ⟨h'.left, h'.right, h'.left_path, h'.right_path, h'.disjoint⟩

/-- The two-outer-links lemma used to identify the irrelevant branches. -/
theorem outerLinks_of_two_paths (p q : G.Walk g t) (hp : p.IsPath) (hq : q.IsPath)
    (hu : u ∈ p.support) (hv : v ∈ q.support) (huv : u ≠ v) :
    OuterLinks (G := G) g t u v := by
  classical
  by_cases hvp : v ∈ p.support
  · exact outerLinks_of_one_path p hp hu hvp huv
  obtain ⟨a, b, ha, hb, heq⟩ := hq.mem_support_iff_exists_append.mp hv
  subst q
  obtain ⟨w₁, hw₁, r₁, hr₁, hs₁, hav₁⟩ :=
    first_contact a.reverse ha.reverse (fun x => x ∈ p.support) p.start_mem_support
  obtain ⟨w₂, hw₂, r₂, hr₂, hs₂, hav₂⟩ :=
    first_contact b hb (fun x => x ∈ p.support) p.end_mem_support
  have h12 : w₁ ≠ w₂ := by
    intro he
    have hwA : w₁ ∈ a.support := by simpa using hs₁ r₁.end_mem_support
    have hwB : w₁ ∈ b.support := he.symm ▸ hs₂ r₂.end_mem_support
    have hne : w₁ ≠ v := by intro h; exact hvp (h ▸ hw₁)
    exact hq.ne_of_mem_support_of_append hne hwA hwB rfl
  by_cases huw : u = w₁
  · have huw₂ : u ≠ w₂ := by simpa only [huw] using h12
    exact outerLinks_of_contact p hp hu hw₂ huw₂ r₂ hr₂ hav₂
  · exact outerLinks_of_contact p hp hu hw₁ huw r₁ hr₁ hav₁

end FactorGraphDebate.SimplePath
