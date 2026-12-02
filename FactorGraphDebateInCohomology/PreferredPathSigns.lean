module

public import FactorGraphDebateInCohomology.PathCertificates
public import FactorGraphDebateInCohomology.PreferredSigning
public import FactorGraphDebateInCohomology.PathBias
public import FactorGraphDebateInCohomology.BoundaryOperator

/-! # Strict path-product signs are preferred parities on the active graph -/

@[expose] public section

namespace FactorGraphDebate

theorem edgeBias_preferred_sign (z : ℝ) (hz : 0 < z) :
    Path.edgeBias z = spin (preferredBit z) * |Path.edgeBias z| := by
  by_cases h : 1 < z
  · have hx : Path.edgeBias z < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
    rw [preferredBit, ite_eq_left h, spin_one, abs_of_neg hx]
    ring
  · have hx : 0 ≤ Path.edgeBias z := div_nonneg (by linarith) (by linarith)
    rw [preferredBit, ite_eq_right h, spin_zero, one_mul, abs_of_nonneg hx]

theorem edgeBias_ne_zero_iff (z : ℝ) (hz : 0 < z) : Path.edgeBias z ≠ 0 ↔ z ≠ 1 := by
  unfold Path.edgeBias
  rw [div_ne_zero_iff]
  constructor
  · rintro ⟨hn, _⟩ he
    exact hn (by rw [he]; ring)
  · intro h
    exact ⟨fun he => h (by linarith), by linarith⟩

namespace Graph.EdgeWalk

variable {V E : Type*} {K : Graph V E} {g t : V}

theorem IsPath.edges_nodup {p : K.EdgeWalk g t} (hp : p.IsPath) : p.edges.Nodup := by
  induction p with
  | nil => simp [edges]
  | cons e p ih =>
      obtain ⟨hnot, hp'⟩ := List.nodup_cons.mp hp
      apply List.nodup_cons.mpr
      refine ⟨?_, ih hp'⟩
      intro he
      obtain ⟨hs, hd⟩ := p.endpoints_mem_support he
      rcases e.ends with h | h
      · exact hnot (h.1 ▸ hs)
      · exact hnot (h.2 ▸ hd)

open Classical in
theorem path_product_sign (p : K.EdgeWalk g t) (hp : p.IsPath) (z : E → ℝ)
    (hz : ∀ e, 0 < z e) :
    (∏ e ∈ p.edges.toFinset, Path.edgeBias (z e)) =
      spin (p.parity (fun e => preferredBit (z e))) *
        ∏ e ∈ p.edges.toFinset, |Path.edgeBias (z e)| := by
  classical
  calc
    _ = ∏ e ∈ p.edges.toFinset,
        (spin (preferredBit (z e)) * |Path.edgeBias (z e)|) :=
      Finset.prod_congr rfl (fun e _ => edgeBias_preferred_sign _ (hz e))
    _ = _ := by
      rw [Finset.prod_mul_distrib, ← spin_sum,
        List.sum_toFinset (fun e => preferredBit (z e)) hp.edges_nodup]
      rfl

open Classical in
theorem path_product_sign_iff (p : K.EdgeWalk g t) (hp : p.IsPath) (z : E → ℝ)
    (hz : ∀ e, 0 < z e) (ha : ∀ e ∈ p.edges, z e ≠ 1) (i : Bit) :
    0 < spin i * (∏ e ∈ p.edges.toFinset, Path.edgeBias (z e)) ↔
      p.parity (fun e => preferredBit (z e)) = i := by
  classical
  rw [p.path_product_sign hp z hz]
  have hpos : 0 < ∏ e ∈ p.edges.toFinset, |Path.edgeBias (z e)| := by
    apply Finset.prod_pos
    intro e he
    exact abs_pos.mpr ((edgeBias_ne_zero_iff _ (hz e)).mpr (ha e (List.mem_toFinset.mp he)))
  rcases bit_eq_zero_or_one i with rfl | rfl <;>
    rcases bit_eq_zero_or_one (p.parity (fun e => preferredBit (z e))) with h | h <;>
      simp only [h, spin_zero, spin_one, one_mul, neg_one_mul, neg_neg] <;>
      simp [hpos, not_lt_of_ge hpos.le]

end Graph.EdgeWalk
end FactorGraphDebate
