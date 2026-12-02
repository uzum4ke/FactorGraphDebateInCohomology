module

public import FactorGraphDebateInCohomology.CycleArcs
public import FactorGraphDebateInCohomology.CycleBalance

/-! # Common pin-path parity forces cycle balance on the pin-path support -/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E : Type*} (K : Graph V E)

def AllEdgesOnPaths (g t : V) : Prop :=
  ∀ e, ∃ p : K.EdgeWalk g t, p.IsPath ∧ e ∈ p.edges

namespace EdgeWalk

variable {K} {g a b t : V}

theorem join_outer_arc (C : V → Prop) (l : K.EdgeWalk g a) (r : K.EdgeWalk b t)
    (hl : l.IsPath) (hr : r.IsPath) (hdis : l.support.Disjoint r.support)
    (hleft : ∀ x ∈ l.support, x ≠ a → ¬C x)
    (hright : ∀ x ∈ r.support, x ≠ b → ¬C x)
    (A : K.EdgeWalk a b) (hA : A.IsPath) (hAC : ∀ x ∈ A.support, C x) :
    (l.append (A.append r)).IsPath := by
  have hAr := hA.append hr (by
    intro x hx hxr
    by_contra hxb
    exact hright x hxr hxb (hAC x hx))
  apply hl.append hAr
  intro x hx hxr
  rcases (mem_support_append A r x).mp hxr with hxa | hxr
  · by_contra hxa'
    exact hleft x hx hxa' (hAC x hxa)
  · exact (hdis hx hxr).elim

end EdgeWalk

theorem cycleBalanced_of_common_path_parity (α : E → Bit) (g t : V)
    (hcore : K.AllEdgesOnPaths g t) (i : Bit)
    (hpar : ∀ p : K.EdgeWalk g t, p.IsPath → p.parity α = i) : K.CycleBalanced α := by
  classical
  intro u v e q hq
  obtain ⟨p, hp, he⟩ := hcore e.edge
  obtain ⟨a₀, b₀, l₀, f, r₀, hf, hpdef⟩ := p.split_at_edge he
  subst p
  have hl₀ := hp.of_append_left
  have hr₀ : r₀.IsPath := (List.nodup_cons.mp hp.of_append_right).2
  have hdis₀ := EdgeWalk.disjoint_outer l₀ f r₀ hp
  have hends : K.src e.edge ∈ q.support ∧ K.dst e.edge ∈ q.support := by
    rcases e.ends with h | h
    · exact ⟨by simpa only [h.1] using q.end_mem_support,
        by simpa only [h.2] using q.start_mem_support⟩
    · exact ⟨by simpa only [h.1] using q.start_mem_support,
        by simpa only [h.2] using q.end_mem_support⟩
  have hab : a₀ ∈ q.support ∧ b₀ ∈ q.support := by
    rcases f.ends with h | h
    · exact ⟨by simpa only [← hf, h.1] using hends.1,
        by simpa only [← hf, h.2] using hends.2⟩
    · exact ⟨by simpa only [← hf, h.2] using hends.2,
        by simpa only [← hf, h.1] using hends.1⟩
  obtain ⟨a, l, ltail, ha, hl, havl⟩ := l₀.first_contact (fun x => x ∈ q.support) hab.1
  obtain ⟨b, rrev, rtail, hb, hr, havr⟩ :=
    r₀.reverse.first_contact (fun x => x ∈ q.support) hab.2
  have hlpath : l.IsPath := by rw [hl] at hl₀; exact hl₀.of_append_left
  have hrpath : rrev.reverse.IsPath := by
    have hh := hr₀.reverse
    rw [hr] at hh
    exact hh.of_append_left.reverse
  have hlin (x : V) (hx : x ∈ l.support) : x ∈ l₀.support := by
    rw [hl]
    exact (EdgeWalk.mem_support_append l ltail x).mpr (Or.inl hx)
  have hrin (x : V) (hx : x ∈ rrev.reverse.support) : x ∈ r₀.support := by
    apply (EdgeWalk.mem_support_reverse r₀ x).mp
    rw [hr]
    exact (EdgeWalk.mem_support_append rrev rtail x).mpr
      (Or.inl ((EdgeWalk.mem_support_reverse rrev x).mp hx))
  have hdis : l.support.Disjoint rrev.reverse.support := fun x hx hx' => hdis₀ (hlin x hx) (hrin x hx')
  have habne : a ≠ b := by
    intro he
    exact hdis l.end_mem_support (he ▸ rrev.reverse.start_mem_support)
  obtain ⟨A, B, hA, hB, hAC, hBC, harcs⟩ := EdgeWalk.cycle_two_arcs α e q hq ha hb habne
  have hright (x : V) (hx : x ∈ rrev.reverse.support) (hxb : x ≠ b) : x ∉ q.support :=
    havr x ((EdgeWalk.mem_support_reverse rrev x).mp hx) hxb
  have hAp := EdgeWalk.join_outer_arc (fun x => x ∈ q.support) l rrev.reverse
    hlpath hrpath hdis havl hright A hA hAC
  have hBp := EdgeWalk.join_outer_arc (fun x => x ∈ q.support) l rrev.reverse
    hlpath hrpath hdis havl hright B hB hBC
  have h₁ := hpar (l.append (A.append rrev.reverse)) hAp
  have h₂ := hpar (l.append (B.append rrev.reverse)) hBp
  simp only [EdgeWalk.parity_append] at h₁ h₂
  have heq : A.parity α = B.parity α := add_right_cancel (add_left_cancel (h₁.trans h₂.symm))
  rw [heq, bit_add_self] at harcs
  exact harcs.symm

/-- On a union of simple pin paths, common preferred parity is exactly the
corresponding relative boundary class. -/
theorem common_path_parity_iff_relative (α : E → Bit) (g t : V) (hgt : g ≠ t)
    (hcore : K.AllEdgesOnPaths g t) (hpath : Nonempty (K.EdgeWalk g t)) (i : Bit) :
    (∀ p : K.EdgeWalk g t, p.IsPath → p.parity α = i) ↔
      K.classOf (K.twoBoundary g t) α = K.boundaryClass _ (K.boundaryBit g t i) := by
  classical
  constructor
  · intro h
    have hc := K.cycleBalanced_of_common_path_parity α g t hcore i h
    obtain ⟨u, hu⟩ := (K.absolute_class_zero_iff α).mp
      ((K.cycleBalanced_iff_absolute_zero α).mp hc)
    obtain ⟨p⟩ := hpath
    obtain ⟨q, hq, _⟩ := K.exists_path_same_parity α hc p
    have ht := h q hq
    rw [← hu, q.parity_coboundary] at ht
    let s : V → Bit := fun v => u v - u g
    apply (K.relative_preference_iff g t hgt α i).mpr
    refine ⟨s, sub_self _, ht, ?_⟩
    rw [← hu]
    ext e
    simp only [coboundary_apply, s]
    abel
  · intro h p _
    exact p.parity_of_primitive α g t hgt i h

end FactorGraphDebate.Graph
