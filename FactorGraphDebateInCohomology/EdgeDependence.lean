module

public import FactorGraphDebateInCohomology.SeparatorWeights
public import FactorGraphDebateInCohomology.ContinuityWitness
public import FactorGraphDebateInCohomology.PathCancellation

/-!
# Exactly the pin-path edges can affect the odds
-/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E : Type*} [Fintype V] [Fintype E] (K : Graph V E)

def EdgeDepends (g t : V) (e : E) : Prop := by
  classical
  exact ∃ z : E → ℝ, (∀ f, 0 < z f) ∧ ∃ a : ℝ, 0 < a ∧
    K.pinOdds (Function.update z e a) g t ≠ K.pinOdds z g t

theorem edgeDepends_of_separator {g t u v : V} (h : K.PinSeparator g t u v) (e : E)
    (he : (K.src e = u ∧ K.dst e = v) ∨ (K.src e = v ∧ K.dst e = u)) :
    K.EdgeDepends g t e := by
  classical
  have hcross : ¬ K.monochrome h e := by
    rcases he with he | he <;>
      simp [monochrome, he.1, he.2, h.left_zero, h.right_one]
  let f : ℝ → ℝ := fun ε => K.pinOdds (K.separatorWeights h e (1 / 2) ε) g t
  let b : ℝ → ℝ := fun ε => K.pinOdds (K.separatorWeights h e 2 ε) g t
  have hf : ContinuousAt f 0 := K.continuousAt_separatorOdds_zero h e he _ (by norm_num)
  have hb : ContinuousAt b 0 := K.continuousAt_separatorOdds_zero h e he _ (by norm_num)
  have hfb : b 0 < f 0 := by
    dsimp [b, f]
    rw [K.separator_odds_zero h e he, K.separator_odds_zero h e he]
    norm_num
  obtain ⟨ε, hε, hlt⟩ := positive_parameter_of_separated_zero f b hf hb hfb
  have hupdate : Function.update (K.separatorWeights h e (1 / 2) ε) e 2 =
      K.separatorWeights h e 2 ε := by
    funext d
    by_cases hd : d = e
    · subst d
      simp [separatorWeights, neutralize, hcross]
    · simp [Function.update_of_ne hd, separatorWeights, hd]
  refine ⟨K.separatorWeights h e (1 / 2) ε,
    K.separatorWeights_pos h e _ ε (by norm_num) hε, 2, by norm_num, ?_⟩
  rw [hupdate]
  exact ne_of_lt hlt

theorem not_edgeDepends_of_not_onPinPath (zGround zTarget : V) (hgt : zGround ≠ zTarget)
    (e : E) (he : ¬ K.OnPinPath zGround zTarget e) : ¬ K.EdgeDepends zGround zTarget e := by
  classical
  rintro ⟨z, hz, a, ha, hne⟩
  have hza : ∀ f, 0 < Function.update z e a f := by
    intro f
    by_cases hf : f = e
    · subst f; simpa using ha
    · simpa [Function.update_of_ne hf] using hz f
  apply hne
  rw [K.pinOdds_eq_pathSupport _ hza zGround zTarget hgt,
    K.pinOdds_eq_pathSupport z hz zGround zTarget hgt]
  have hw : (fun f : {f : E // K.OnPinPath zGround zTarget f} =>
      Function.update z e a f.val) = (fun f => z f.val) := by
    funext f
    have hfe : f.val ≠ e := by intro h; exact he (h ▸ f.property)
    exact Function.update_of_ne hfe _ _
  rw [hw]

/-- The dependence half of the path-support theorem, retaining parallel edge identities. -/
theorem edgeDepends_iff_onPinPath (g t : V) (hgt : g ≠ t) (e : E) :
    K.EdgeDepends g t e ↔ K.OnPinPath g t e := by
  constructor
  · intro hd
    by_contra he
    exact K.not_edgeDepends_of_not_onPinPath g t hgt e he hd
  · intro he
    have hs := (K.mem_pathBoundary g t _).mp (K.pathBoundary_src he)
    have ht := (K.mem_pathBoundary g t _).mp (K.pathBoundary_dst he)
    rcases SimplePath.support_links hs ht he.ne with h | h
    · obtain ⟨h⟩ := h
      exact K.edgeDepends_of_separator (K.separatorOfLinks h) e (Or.inl ⟨rfl, rfl⟩)
    · obtain ⟨h⟩ := h
      exact K.edgeDepends_of_separator (K.separatorOfLinks h) e (Or.inr ⟨rfl, rfl⟩)

end FactorGraphDebate.Graph
