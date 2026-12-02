module

public import FactorGraphDebateInCohomology.OutsidePaths

/-!
# A binary separator supplied by disjoint outer links
-/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E : Type*} (K : Graph V E)

theorem eq_on_monochromatic_walk {u v : V} (c s : V → Bit)
    (hs : ∀ e, c (K.src e) = c (K.dst e) → s (K.src e) = s (K.dst e))
    (p : K.simpleGraph.Walk u v) (b : Bit) (hmono : ∀ x ∈ p.support, c x = b) :
    s u = s v := by
  revert hmono
  induction p with
  | nil => intro _; rfl
  | @cons u v w hadj p ih =>
      intro hmono
      have hcu := hmono u (by simp)
      have hcv := hmono v (by simp)
      have huv : s u = s v := by
        obtain ⟨_, e, he | he⟩ := hadj
        · have hc : c (K.src e) = c (K.dst e) := by simpa only [he.1, he.2] using hcu.trans hcv.symm
          simpa only [he.1, he.2] using hs e hc
        · have hc : c (K.src e) = c (K.dst e) := by simpa only [he.1, he.2] using hcv.trans hcu.symm
          simpa only [he.1, he.2] using (hs e hc).symm
      exact huv.trans (ih (fun x hx => hmono x (by simp [hx])))

structure PinSeparator (g t u v : V) where
  color : V → Bit
  ground_zero : color g = 0
  target_one : color t = 1
  left_zero : color u = 0
  right_one : color v = 1
  control : ∀ (s : V → Bit),
    (∀ e, color (K.src e) = color (K.dst e) → s (K.src e) = s (K.dst e)) →
      s g = s u ∧ s v = s t

open Classical in
noncomputable def separatorOfLinks {g t u v : V} {P : V → Prop}
    (h : SimplePath.LinkPair (G := K.simpleGraph) P g t u v) : K.PinSeparator g t u v := by
  let c : V → Bit := fun x => if x ∈ h.right.support then 1 else 0
  have hleft (x : V) (hx : x ∈ h.left.support) : c x = 0 := by
    have hn : x ∉ h.right.support := fun hx' => h.disjoint hx hx'
    simp only [c, ite_eq_right hn]
  have hright (x : V) (hx : x ∈ h.right.support) : c x = 1 := by
    simp only [c, ite_eq_left hx]
  refine ⟨c, hleft g h.left.start_mem_support, hright t h.right.end_mem_support,
    hleft u h.left.end_mem_support, hright v h.right.start_mem_support, ?_⟩
  intro s hs
  exact ⟨K.eq_on_monochromatic_walk c s hs h.left 0 hleft,
    K.eq_on_monochromatic_walk c s hs h.right 1 hright⟩

end FactorGraphDebate.Graph
