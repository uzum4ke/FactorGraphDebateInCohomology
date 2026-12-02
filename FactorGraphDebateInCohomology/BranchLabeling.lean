module

public import FactorGraphDebateInCohomology.LabelingGlue

/-! # A primitive on three branches and a disjoint exterior path -/

@[expose] public section

namespace FactorGraphDebate.Graph.EdgeWalk

variable {V E : Type*} {K : Graph V E} {g a b t u v : V}

theorem exists_branch_labeling (α : E → Bit)
    (l : K.EdgeWalk g a) (p : K.EdgeWalk b u) (q : K.EdgeWalk b v)
    (r : K.EdgeWalk b t) (hl : l.IsPath) (hp : p.IsPath) (hq : q.IsPath)
    (hr : r.IsPath)
    (hpq : ∀ x ∈ p.support, x ∈ q.support → x = b)
    (hpr : ∀ x ∈ p.support, x ∈ r.support → x = b)
    (hqr : ∀ x ∈ q.support, x ∈ r.support → x = b)
    (hlp : l.support.Disjoint p.support) (hlq : l.support.Disjoint q.support)
    (hlr : l.support.Disjoint r.support) :
    ∃ s : V → Bit, s g = 0 ∧ s t = 0 ∧
      (∀ e ∈ l.edges, K.coboundary s e = α e) ∧
      (∀ e ∈ p.edges, K.coboundary s e = α e) ∧
      (∀ e ∈ q.edges, K.coboundary s e = α e) ∧
      (∀ e ∈ r.edges, K.coboundary s e = α e) := by
  classical
  let c := r.parity α
  obtain ⟨sl, hlg, _, hlf⟩ := l.exists_labeling hl α
  obtain ⟨sp, hpb, _, hpf⟩ := p.exists_labeling_from hp α c
  obtain ⟨sq, hqb, _, hqf⟩ := q.exists_labeling_from hq α c
  obtain ⟨sr, hrb, hrt, hrf⟩ := r.exists_labeling_from hr α c
  obtain ⟨spq, hap, haq⟩ := exists_glued_labeling
    {x | x ∈ p.support} {x | x ∈ q.support} sp sq (by
      intro x hx hx'
      rw [hpq x hx hx', hpb, hqb])
  obtain ⟨spqr, hapq, har⟩ := exists_glued_labeling
    {x | x ∈ p.support ∨ x ∈ q.support} {x | x ∈ r.support} spq sr (by
      intro x hx hxr
      rcases hx with hxp | hxq
      · rw [hap x hxp, hpr x hxp hxr, hpb, hrb]
      · rw [haq x hxq, hqr x hxq hxr, hqb, hrb])
  have hap' (x : V) (hx : x ∈ p.support) : spqr x = sp x :=
    (hapq x (Or.inl hx)).trans (hap x hx)
  have haq' (x : V) (hx : x ∈ q.support) : spqr x = sq x :=
    (hapq x (Or.inr hx)).trans (haq x hx)
  obtain ⟨s, hal, hab⟩ := exists_glued_labeling {x | x ∈ l.support}
    {x | x ∈ p.support ∨ x ∈ q.support ∨ x ∈ r.support} sl spqr (by
      intro x hxl hx
      rcases hx with hxp | hxq | hxr
      · exact (hlp hxl hxp).elim
      · exact (hlq hxl hxq).elim
      · exact (hlr hxl hxr).elim)
  have hsp (x : V) (hx : x ∈ p.support) : s x = sp x :=
    (hab x (Or.inl hx)).trans (hap' x hx)
  have hsq (x : V) (hx : x ∈ q.support) : s x = sq x :=
    (hab x (Or.inr (Or.inl hx))).trans (haq' x hx)
  have hsr (x : V) (hx : x ∈ r.support) : s x = sr x :=
    (hab x (Or.inr (Or.inr hx))).trans (har x hx)
  refine ⟨s, (hal g l.start_mem_support).trans hlg, ?_,
    l.flat_of_agree α s sl hal hlf, p.flat_of_agree α s sp hsp hpf,
    q.flat_of_agree α s sq hsq hqf, r.flat_of_agree α s sr hsr hrf⟩
  rw [hsr t r.end_mem_support, hrt]
  exact bit_add_self c

end FactorGraphDebate.Graph.EdgeWalk
