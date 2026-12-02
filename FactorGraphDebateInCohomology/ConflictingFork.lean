module

public import FactorGraphDebateInCohomology.SeparatedCycleArcs
public import FactorGraphDebateInCohomology.PathCycleBalance

/-! # Two conflicting pin paths with common exterior segments -/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E : Type*} (K : Graph V E)

structure ConflictingFork (α : E → Bit) (g t : V) where
  a : V
  b : V
  distinct : a ≠ b
  left : K.EdgeWalk g a
  right : K.EdgeWalk b t
  zeroArc : K.EdgeWalk a b
  oneArc : K.EdgeWalk a b
  left_path : left.IsPath
  right_path : right.IsPath
  zero_path : zeroArc.IsPath
  one_path : oneArc.IsPath
  outer_disjoint : left.support.Disjoint right.support
  left_zero : ∀ x ∈ left.support, x ∈ zeroArc.support → x = a
  left_one : ∀ x ∈ left.support, x ∈ oneArc.support → x = a
  right_zero : ∀ x ∈ right.support, x ∈ zeroArc.support → x = b
  right_one : ∀ x ∈ right.support, x ∈ oneArc.support → x = b
  arcs_intersect : ∀ x ∈ zeroArc.support, x ∈ oneArc.support → x = a ∨ x = b
  parity_zero : (left.append (zeroArc.append right)).parity α = 0
  parity_one : (left.append (oneArc.append right)).parity α = 1

theorem exists_conflictingFork (α : E → Bit) (g t : V) (hcore : K.AllEdgesOnPaths g t)
    (hunbal : K.classOf ∅ α ≠ 0) : Nonempty (K.ConflictingFork α g t) := by
  classical
  have hnot : ¬K.CycleBalanced α := fun h => hunbal ((K.cycleBalanced_iff_absolute_zero α).mp h)
  unfold CycleBalanced at hnot
  push_neg at hnot
  obtain ⟨u, v, e, q, hq, hodd⟩ := hnot
  have hodd1 : α e.edge + q.parity α = 1 := by
    rcases bit_eq_zero_or_one (α e.edge + q.parity α) with h | h
    · exact (hodd h).elim
    · exact h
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
  obtain ⟨A, B, hA, hB, hAC, hBC, harcs, hsep⟩ := EdgeWalk.separated_cycle_arcs α e q hq ha hb habne
  have hleft (p : K.EdgeWalk a b) (hC : ∀ x ∈ p.support, x ∈ q.support) :
      ∀ x ∈ l.support, x ∈ p.support → x = a := by
    intro x hx hxp
    by_contra hxa
    exact havl x hx hxa (hC x hxp)
  have hright (p : K.EdgeWalk a b) (hC : ∀ x ∈ p.support, x ∈ q.support) :
      ∀ x ∈ rrev.reverse.support, x ∈ p.support → x = b := by
    intro x hx hxp
    by_contra hxb
    exact havr x ((EdgeWalk.mem_support_reverse rrev x).mp hx) hxb (hC x hxp)
  have hsum : (l.append (A.append rrev.reverse)).parity α +
      (l.append (B.append rrev.reverse)).parity α = 1 := by
    simp only [EdgeWalk.parity_append]
    calc
      _ = (l.parity α + l.parity α) +
          (rrev.reverse.parity α + rrev.reverse.parity α) + (A.parity α + B.parity α) := by abel
      _ = _ := by rw [bit_add_self, bit_add_self, zero_add, zero_add, harcs, hodd1]
  rcases bit_eq_zero_or_one ((l.append (A.append rrev.reverse)).parity α) with h0 | h1
  · have h1 : (l.append (B.append rrev.reverse)).parity α = 1 := by
      simpa only [h0, zero_add] using hsum
    exact ⟨{
      a := a, b := b, distinct := habne, left := l, right := rrev.reverse
      zeroArc := A, oneArc := B, left_path := hlpath, right_path := hrpath
      zero_path := hA, one_path := hB, outer_disjoint := hdis
      left_zero := hleft A hAC, left_one := hleft B hBC
      right_zero := hright A hAC, right_one := hright B hBC
      arcs_intersect := hsep, parity_zero := h0, parity_one := h1 }⟩
  · have h0 : (l.append (B.append rrev.reverse)).parity α = 0 := by
      rcases bit_eq_zero_or_one ((l.append (B.append rrev.reverse)).parity α) with h0 | h'
      · exact h0
      · rw [h1, h', bit_add_self] at hsum
        exact (zero_ne_one hsum).elim
    exact ⟨{
      a := a, b := b, distinct := habne, left := l, right := rrev.reverse
      zeroArc := B, oneArc := A, left_path := hlpath, right_path := hrpath
      zero_path := hB, one_path := hA, outer_disjoint := hdis
      left_zero := hleft B hBC, left_one := hleft A hAC
      right_zero := hright B hBC, right_one := hright A hAC
      arcs_intersect := (fun x hx hx' => hsep x hx' hx)
      parity_zero := h0, parity_one := h1 }⟩

end FactorGraphDebate.Graph
