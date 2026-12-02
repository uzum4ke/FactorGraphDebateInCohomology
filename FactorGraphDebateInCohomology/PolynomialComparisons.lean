module

public import FactorGraphDebateInCohomology.IntervalPrograms

/-! # Uniform semidecision of strict comparisons between positive partition ratios -/

@[expose] public section

namespace FactorGraphDebate.Effective

open Filter Topology

abbrev PayoffCode := PositivePolynomial × PositivePolynomial

noncomputable def payoffValue (θ : ℕ → ℝ) (c : PayoffCode) : ℝ := c.1.eval θ / c.2.eval θ

def comparisonObservation (p : Baire) (c d : PayoffCode) (n : ℕ) : Bool :=
  decide (((polynomialBound p true n d.1).mul (polynomialBound p true n c.2)).lt
    ((polynomialBound p false n c.1).mul (polynomialBound p false n d.2)))

theorem polynomialBound_nonneg (p : Baire) (upper : Bool) (n : ℕ) (P : PositivePolynomial) :
    0 ≤ (polynomialBound p upper n P).real := by
  rw [polynomialBound_real]
  exact P.eval_nonneg _ (fun i => entryBound_nonneg p upper i n)

theorem comparisonObservation_sound {p : Baire} {θ : ℕ → ℝ} (hp : TableNames p θ)
    (hθ : ∀ i, 0 ≤ θ i) (c d : PayoffCode) (n : ℕ)
    (hc : 0 < c.2.eval θ) (hd : 0 < d.2.eval θ)
    (hn : comparisonObservation p c d n = true) : payoffValue θ d < payoffValue θ c := by
  have hcn := polynomialBound_sound hp hθ c.1 n
  have hcd := polynomialBound_sound hp hθ c.2 n
  have hdn := polynomialBound_sound hp hθ d.1 n
  have hdd := polynomialBound_sound hp hθ d.2 n
  have hlo : (polynomialBound p false n c.1).real *
      (polynomialBound p false n d.2).real ≤ c.1.eval θ * d.2.eval θ :=
    mul_le_mul hcn.1 hdd.1 (polynomialBound_nonneg _ _ _ _) (c.1.eval_nonneg θ hθ)
  have hup : d.1.eval θ * c.2.eval θ ≤ (polynomialBound p true n d.1).real *
      (polynomialBound p true n c.2).real :=
    mul_le_mul hdn.2 hcd.2 hc.le (polynomialBound_nonneg _ _ _ _)
  simp only [comparisonObservation, decide_eq_true_eq, RawQ.lt_iff, RawQ.real_mul] at hn
  exact (div_lt_div_iff₀ hd hc).mpr (lt_of_le_of_lt hup (lt_of_lt_of_le hn hlo))

theorem comparisonObservation_complete {p : Baire} {θ : ℕ → ℝ} (hp : TableNames p θ)
    (hθ : ∀ i, 0 ≤ θ i) (c d : PayoffCode)
    (hc : 0 < c.2.eval θ) (hd : 0 < d.2.eval θ)
    (h : payoffValue θ d < payoffValue θ c) : ∃ n, comparisonObservation p c d n = true := by
  have hcross : 0 < c.1.eval θ * d.2.eval θ - d.1.eval θ * c.2.eval θ :=
    sub_pos.mpr ((div_lt_div_iff₀ hd hc).mp h)
  have hlim := ((polynomialBound_tendsto hp hθ c.1 false).mul
    (polynomialBound_tendsto hp hθ d.2 false)).sub
      ((polynomialBound_tendsto hp hθ d.1 true).mul
        (polynomialBound_tendsto hp hθ c.2 true))
  have he : ∀ᶠ n in atTop,
      0 < (polynomialBound p false n c.1).real * (polynomialBound p false n d.2).real -
        (polynomialBound p true n d.1).real * (polynomialBound p true n c.2).real :=
    hlim (Ioi_mem_nhds hcross)
  obtain ⟨n, hn⟩ := he.exists
  refine ⟨n, ?_⟩
  simp only [comparisonObservation, decide_eq_true_eq, RawQ.lt_iff, RawQ.real_mul]
  exact sub_pos.mp hn

theorem comparisonObservation_zero_iff {p : Baire} {θ : ℕ → ℝ} (hp : TableNames p θ)
    (hθ : ∀ i, 0 ≤ θ i) (c d : PayoffCode)
    (hc : 0 < c.2.eval θ) (hd : 0 < d.2.eval θ) :
    (∀ n, comparisonObservation p c d n = false) ↔ payoffValue θ c ≤ payoffValue θ d := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨n, hh⟩ := comparisonObservation_complete hp hθ c d hc hd (lt_of_not_ge hn)
    rw [h n] at hh
    exact Bool.false_ne_true hh
  · intro h n
    cases hn : comparisonObservation p c d n
    · rfl
    · exact (not_lt_of_ge h (comparisonObservation_sound hp hθ c d n hc hd hn)).elim

theorem comparisonObservation_computable : OracleComputable
    (fun p (a : (PayoffCode × PayoffCode) × ℕ) =>
      comparisonObservation p a.1.1 a.1.2 a.2) := by
  have hcn : OracleComputable (fun p (a : (PayoffCode × PayoffCode) × ℕ) =>
      polynomialBound p false a.2 a.1.1.1) :=
    polynomialBound_computable.precomp
      (g := fun a : (PayoffCode × PayoffCode) × ℕ => ((false, a.2), a.1.1.1))
      (show Primrec (fun a : (PayoffCode × PayoffCode) × ℕ => ((false, a.2), a.1.1.1))
        from by fun_prop).to_comp
  have hcd : OracleComputable (fun p (a : (PayoffCode × PayoffCode) × ℕ) =>
      polynomialBound p true a.2 a.1.1.2) :=
    polynomialBound_computable.precomp
      (g := fun a : (PayoffCode × PayoffCode) × ℕ => ((true, a.2), a.1.1.2))
      (show Primrec (fun a : (PayoffCode × PayoffCode) × ℕ => ((true, a.2), a.1.1.2))
        from by fun_prop).to_comp
  have hdn : OracleComputable (fun p (a : (PayoffCode × PayoffCode) × ℕ) =>
      polynomialBound p true a.2 a.1.2.1) :=
    polynomialBound_computable.precomp
      (g := fun a : (PayoffCode × PayoffCode) × ℕ => ((true, a.2), a.1.2.1))
      (show Primrec (fun a : (PayoffCode × PayoffCode) × ℕ => ((true, a.2), a.1.2.1))
        from by fun_prop).to_comp
  have hdd : OracleComputable (fun p (a : (PayoffCode × PayoffCode) × ℕ) =>
      polynomialBound p false a.2 a.1.2.2) :=
    polynomialBound_computable.precomp
      (g := fun a : (PayoffCode × PayoffCode) × ℕ => ((false, a.2), a.1.2.2))
      (show Primrec (fun a : (PayoffCode × PayoffCode) × ℕ => ((false, a.2), a.1.2.2))
        from by fun_prop).to_comp
  exact (((hdn.pair hcd).map RawQ.primrec_mul.to_comp).pair
    ((hcn.pair hdd).map RawQ.primrec_mul.to_comp)).map RawQ.primrec_lt.decide.to_comp

end FactorGraphDebate.Effective
