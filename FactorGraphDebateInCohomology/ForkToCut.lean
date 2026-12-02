module

public import FactorGraphDebateInCohomology.TwoCutWitness

/-! # Producing the two-cut face from an unbalanced path support -/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E : Type*} {K : Graph V E} {α : E → Bit} {g t : V}

namespace EdgeWalk

@[simp] theorem edges_reverse {a b : V} (p : K.EdgeWalk a b) :
    p.reverse.edges = p.edges.reverse := by
  induction p with
  | nil => rfl
  | cons e p ih => simp [reverse, edges, ih, Step.symm]

end EdgeWalk

theorem ConflictingFork.exists_twoCutWitness (F : K.ConflictingFork α g t) :
    Nonempty (K.TwoCutWitness α g t) := by
  classical
  obtain ⟨u, e, p, hA⟩ := F.zeroArc.exists_cons F.distinct
  obtain ⟨v, f, q, hB⟩ := F.oneArc.exists_cons F.distinct
  have hAp := F.zero_path
  have hBp := F.one_path
  rw [hA] at hAp
  rw [hB] at hBp
  obtain ⟨hanp, hp⟩ := List.nodup_cons.mp hAp
  obtain ⟨hanq, hq⟩ := List.nodup_cons.mp hBp
  have hinA (x : V) (hx : x ∈ p.support) : x ∈ F.zeroArc.support := by
    rw [hA]
    exact List.mem_cons_of_mem _ hx
  have hinB (x : V) (hx : x ∈ q.support) : x ∈ F.oneArc.support := by
    rw [hB]
    exact List.mem_cons_of_mem _ hx
  have hlp : F.left.support.Disjoint p.support := by
    intro x hx hx'
    have heq := F.left_zero x hx (hinA x hx')
    exact hanp (heq ▸ hx')
  have hlq : F.left.support.Disjoint q.support := by
    intro x hx hx'
    have heq := F.left_one x hx (hinB x hx')
    exact hanq (heq ▸ hx')
  have hpq (x : V) (hx : x ∈ p.support) (hx' : x ∈ q.support) : x = F.b := by
    rcases F.arcs_intersect x (hinA x hx) (hinB x hx') with h | h
    · exact (hanp (h ▸ hx)).elim
    · exact h
  have hpr (x : V) (hx : x ∈ p.support) (hx' : x ∈ F.right.support) : x = F.b :=
    F.right_zero x hx' (hinA x hx)
  have hqr (x : V) (hx : x ∈ q.support) (hx' : x ∈ F.right.support) : x = F.b :=
    F.right_one x hx' (hinB x hx)
  obtain ⟨s, hsg, hst, hsl, hsp', hsq', hsr⟩ :=
    EdgeWalk.exists_branch_labeling α F.left p.reverse q.reverse F.right
      F.left_path (EdgeWalk.IsPath.reverse hp) (EdgeWalk.IsPath.reverse hq) F.right_path
      (by simpa only [EdgeWalk.mem_support_reverse] using hpq)
      (by simpa only [EdgeWalk.mem_support_reverse] using hpr)
      (by simpa only [EdgeWalk.mem_support_reverse] using hqr)
      (by intro x hx hx'; exact hlp hx ((EdgeWalk.mem_support_reverse p x).mp hx'))
      (by intro x hx hx'; exact hlq hx ((EdgeWalk.mem_support_reverse q x).mp hx'))
      F.outer_disjoint
  have hsp : ∀ h ∈ p.edges, K.coboundary s h = α h := by
    simpa only [EdgeWalk.edges_reverse, List.mem_reverse] using hsp'
  have hsq : ∀ h ∈ q.edges, K.coboundary s h = α h := by
    simpa only [EdgeWalk.edges_reverse, List.mem_reverse] using hsq'
  let Z := (F.left.edges ++ p.edges ++ q.edges ++ F.right.edges).toFinset
  have hZ (h : E) : h ∈ Z ↔ h ∈ F.left.edges ∨ h ∈ p.edges ∨
      h ∈ q.edges ∨ h ∈ F.right.edges := by simp [Z, or_assoc]
  let χ : V → Bit := fun x => if x ∈ F.left.support then 0 else 1
  have hχl (x : V) (hx : x ∈ F.left.support) : χ x = 0 := ite_eq_left hx
  have hχp (x : V) (hx : x ∈ p.support) : χ x = 1 :=
    ite_eq_right (fun h => hlp h hx)
  have hχq (x : V) (hx : x ∈ q.support) : χ x = 1 :=
    ite_eq_right (fun h => hlq h hx)
  have hχr (x : V) (hx : x ∈ F.right.support) : χ x = 1 :=
    ite_eq_right (fun h => F.outer_disjoint h hx)
  have hflat (h : E) (hh : h ∈ Z) : K.coboundary s h = α h := by
    rcases (hZ h).mp hh with hh | hh | hh | hh
    · exact hsl h hh
    · exact hsp h hh
    · exact hsq h hh
    · exact hsr h hh
  have hχflat (h : E) (hh : h ∈ Z) : K.coboundary χ h = 0 := by
    rcases (hZ h).mp hh with hh | hh | hh | hh
    · obtain ⟨hs, hd⟩ := F.left.endpoints_mem_support hh
      rw [coboundary_apply, hχl _ hs, hχl _ hd, sub_self]
    · obtain ⟨hs, hd⟩ := p.endpoints_mem_support hh
      rw [coboundary_apply, hχp _ hs, hχp _ hd, sub_self]
    · obtain ⟨hs, hd⟩ := q.endpoints_mem_support hh
      rw [coboundary_apply, hχq _ hs, hχq _ hd, sub_self]
    · obtain ⟨hs, hd⟩ := F.right.endpoints_mem_support hh
      rw [coboundary_apply, hχr _ hs, hχr _ hd, sub_self]
  have hχe : K.coboundary χ e.edge = 1 := by
    rw [EdgeWalk.step_coboundary, hχl _ F.left.end_mem_support,
      hχp _ p.start_mem_support, sub_zero]
  have hχf : K.coboundary χ f.edge = 1 := by
    rw [EdgeWalk.step_coboundary, hχl _ F.left.end_mem_support,
      hχq _ q.start_mem_support, sub_zero]
  have heZ : e.edge ∉ Z := fun h => zero_ne_one ((hχflat _ h).symm.trans hχe)
  have hfZ : f.edge ∉ Z := fun h => zero_ne_one ((hχflat _ h).symm.trans hχf)
  have hcut (w : V → Bit) (i : Bit) (hwg : w g = 0) (hwt : w t = i)
      (hwf : ∀ h ∈ Z, K.coboundary w h = α h) :
      K.coboundary w e.edge + α e.edge = i ∧
      K.coboundary w f.edge + α f.edge = i + 1 := by
    have hwl : ∀ h ∈ F.left.edges, K.coboundary w h = α h :=
      fun h hh => hwf h ((hZ h).mpr (Or.inl hh))
    have hwp : ∀ h ∈ (p.append F.right).edges, K.coboundary w h = α h := by
      intro h hh
      rw [EdgeWalk.edges_append] at hh
      rcases List.mem_append.mp hh with hh | hh
      · exact hwf h ((hZ h).mpr (Or.inr (Or.inl hh)))
      · exact hwf h ((hZ h).mpr (Or.inr (Or.inr (Or.inr hh))))
    have hwq : ∀ h ∈ (q.append F.right).edges, K.coboundary w h = α h := by
      intro h hh
      rw [EdgeWalk.edges_append] at hh
      rcases List.mem_append.mp hh with hh | hh
      · exact hwf h ((hZ h).mpr (Or.inr (Or.inr (Or.inl hh))))
      · exact hwf h ((hZ h).mpr (Or.inr (Or.inr (Or.inr hh))))
    have hz := EdgeWalk.cut_violation α F.left e (p.append F.right) w i hwg hwt hwl hwp
    have ho := EdgeWalk.cut_violation α F.left f (q.append F.right) w i hwg hwt hwl hwq
    have hzero := F.parity_zero
    have hone := F.parity_one
    rw [hA] at hzero
    rw [hB] at hone
    simp only [EdgeWalk.parity_append, EdgeWalk.parity_cons, add_assoc] at hzero hone hz ho
    exact ⟨by simpa only [hzero, add_zero] using hz,
      by simpa only [hone] using ho⟩
  have hef : e.edge ≠ f.edge := by
    intro he
    obtain ⟨he0, hf1⟩ := hcut s 0 hsg hst hflat
    rw [he] at he0
    rw [he0] at hf1
    exact (zero_ne_one : (0 : Bit) ≠ 1) (by simpa only [zero_add] using hf1)
  exact ⟨{
    zeroEdges := Z, e := e.edge, f := f.edge, distinct := hef, e_not := heZ, f_not := hfZ
    base := s, flip := χ, base_g := hsg, base_t := hst
    flip_g := hχl _ F.left.start_mem_support, flip_t := hχr _ F.right.end_mem_support
    base_flat := hflat, flip_flat := hχflat, cut := hcut }⟩

end FactorGraphDebate.Graph
