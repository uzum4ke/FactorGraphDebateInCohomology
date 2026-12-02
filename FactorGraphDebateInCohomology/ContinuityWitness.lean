module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.DenselyOrdered

/-!
# Strict separation at zero survives at a positive parameter
-/

@[expose] public section

namespace FactorGraphDebate

open Filter Topology in
theorem positive_parameter_of_separated_zero (f g : ℝ → ℝ)
    (hf : ContinuousAt f 0) (hg : ContinuousAt g 0) (hfg : g 0 < f 0) :
    ∃ ε : ℝ, 0 < ε ∧ g ε < f ε := by
  have hnear : ∀ᶠ ε in 𝓝 (0 : ℝ), g ε < f ε := hg.eventually_lt hf hfg
  have hnear' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), g ε < f ε :=
    hnear.filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  exact (hpos.and hnear').exists

end FactorGraphDebate
