module

public import FactorGraphDebateInCohomology.EffectivePrimitives
public import Mathlib.Analysis.SpecificLimits.Normed

/-! # Fast Cauchy names and certified finite sign observations -/

@[expose] public section

namespace FactorGraphDebate.Effective

open Filter Topology

noncomputable def epsilon (n : ℕ) : ℝ := ((2 : ℝ) ^ n)⁻¹

theorem epsilon_pos (n : ℕ) : 0 < epsilon n := by unfold epsilon; positivity

theorem epsilon_tendsto : Tendsto epsilon atTop (𝓝 0) := by
  change Tendsto (fun n => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0)
  have hh := tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    (by norm_num : ‖(2 : ℝ)⁻¹‖ < 1)
  simpa only [inv_pow] using hh

def Names (q : ℕ → RawQ) (x : ℝ) : Prop :=
  ∀ n, |(q n).real - x| ≤ epsilon n

theorem Names.tendsto {q : ℕ → RawQ} {x : ℝ} (hq : Names q x) :
    Tendsto (fun n => (q n).real) atTop (𝓝 x) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun n => dist_nonneg) (by simpa only [Real.dist_eq, Names] using hq)
    epsilon_tendsto

def readRational (p : Baire) (i n : ℕ) : RawQ :=
  (Encodable.decode (p (Nat.pair i n + 1))).getD (RawQ.nat 0)

def TableNames (p : Baire) (θ : ℕ → ℝ) : Prop :=
  ∀ i, Names (readRational p i) (θ i)

theorem readRational_computable : OracleComputable
    (fun p (a : ℕ × ℕ) => readRational p a.1 a.2) := by
  have hindex : Primrec (fun a : ℕ × ℕ => Nat.pair a.1 a.2 + 1) :=
    Primrec.succ.comp Primrec₂.natPair
  have hread := OracleComputable.query.precomp hindex.to_comp
  exact hread.map (Primrec.option_getD.comp Primrec.decode
    (Primrec.const (RawQ.nat 0))).to_comp

def positiveObservation (q : RawQ) (n : ℕ) : Bool :=
  decide ((RawQ.nat 0).lt (q.sub (RawQ.dyadic n)))

def negativeObservation (q : RawQ) (n : ℕ) : Bool := positiveObservation q.neg n

theorem positiveObservation_iff (q : RawQ) (n : ℕ) :
    positiveObservation q n = true ↔ epsilon n < q.real := by
  simp only [positiveObservation, decide_eq_true_eq, RawQ.lt_iff, RawQ.real_nat,
    Nat.cast_zero, RawQ.real_sub, RawQ.real_dyadic, epsilon]
  constructor <;> intro h <;> linarith

theorem negativeObservation_iff (q : RawQ) (n : ℕ) :
    negativeObservation q n = true ↔ q.real < -epsilon n := by
  rw [negativeObservation, positiveObservation_iff, RawQ.real_neg]
  constructor <;> intro h <;> linarith

theorem Names.positive_observation_sound {q : ℕ → RawQ} {x : ℝ} (hq : Names q x)
    (n : ℕ) (hn : positiveObservation (q n) n = true) : 0 < x := by
  have hh := (positiveObservation_iff (q n) n).mp hn
  have he := (abs_le.mp (hq n)).2
  linarith

theorem Names.negative_observation_sound {q : ℕ → RawQ} {x : ℝ} (hq : Names q x)
    (n : ℕ) (hn : negativeObservation (q n) n = true) : x < 0 := by
  have hh := (negativeObservation_iff (q n) n).mp hn
  have he := (abs_le.mp (hq n)).1
  linarith

theorem Names.exists_positive_observation {q : ℕ → RawQ} {x : ℝ} (hq : Names q x)
    (hx : 0 < x) : ∃ n, positiveObservation (q n) n = true := by
  have hlim : Tendsto (fun n => (q n).real - epsilon n) atTop (𝓝 x) := by
    simpa only [sub_zero] using hq.tendsto.sub epsilon_tendsto
  have he : ∀ᶠ n in atTop, 0 < (q n).real - epsilon n := hlim (Ioi_mem_nhds hx)
  obtain ⟨n, hn⟩ := he.exists
  exact ⟨n, (positiveObservation_iff _ _).mpr (by exact sub_pos.mp hn)⟩

theorem Names.exists_negative_observation {q : ℕ → RawQ} {x : ℝ} (hq : Names q x)
    (hx : x < 0) : ∃ n, negativeObservation (q n) n = true := by
  have hn : Names (fun n => (q n).neg) (-x) := by
    intro n
    simpa only [RawQ.real_neg, neg_sub_neg, abs_sub_comm] using hq n
  exact hn.exists_positive_observation (by linarith)

theorem Names.no_positive_iff {q : ℕ → RawQ} {x : ℝ} (hq : Names q x) :
    (∀ n, positiveObservation (q n) n = false) ↔ x ≤ 0 := by
  constructor
  · intro h
    by_contra hx
    obtain ⟨n, hn⟩ := hq.exists_positive_observation (lt_of_not_ge hx)
    rw [h n] at hn
    exact Bool.false_ne_true hn
  · intro hx n
    cases hn : positiveObservation (q n) n
    · rfl
    · exact (not_lt_of_ge hx (hq.positive_observation_sound n hn)).elim

theorem Names.no_negative_iff {q : ℕ → RawQ} {x : ℝ} (hq : Names q x) :
    (∀ n, negativeObservation (q n) n = false) ↔ 0 ≤ x := by
  constructor
  · intro h
    by_contra hx
    obtain ⟨n, hn⟩ := hq.exists_negative_observation (lt_of_not_ge hx)
    rw [h n] at hn
    exact Bool.false_ne_true hn
  · intro hx n
    cases hn : negativeObservation (q n) n
    · rfl
    · exact (not_lt_of_ge hx (hq.negative_observation_sound n hn)).elim

theorem Names.zero_iff {q : ℕ → RawQ} {x : ℝ} (hq : Names q x) :
    x = 0 ↔ ∀ n, positiveObservation (q n) n = false ∧
      negativeObservation (q n) n = false := by
  rw [le_antisymm_iff, ← hq.no_positive_iff, ← hq.no_negative_iff]
  exact forall_and.symm

end FactorGraphDebate.Effective
