module

public import FactorGraphDebateInCohomology.PolynomialMoveProblem
public import FactorGraphDebateInCohomology.RawRationalInverse
public import FactorGraphDebateInCohomology.LatticeCircuits

/-! # Convergent rational enclosures for positive odds and min/max game values -/

@[expose] public section

namespace FactorGraphDebate.Effective

open Filter Topology

def payoffBound (p : Baire) (upper : Bool) (n : ℕ) (c : PayoffCode) : RawQ :=
  (polynomialBound p upper n c.1).div (polynomialBound p (!upper) n c.2)

def denominatorsSafe (p : Baire) (G : PolynomialGameCode) (n : ℕ) : Bool :=
  G.1.all (fun c => decide ((RawQ.nat 0).lt (polynomialBound p false n c.2)))

def valueBound (p : Baire) (G : PolynomialGameCode) (P : RankProgram)
    (upper : Bool) (n : ℕ) : RawQ :=
  circuitEval (fun i => payoffBound p upper n (leafCode G i)) RawQ.max RawQ.min P

theorem payoffBound_sound {p : Baire} {θ : ℕ → ℝ} (hp : TableNames p θ)
    (hθ : ∀ i, 0 ≤ θ i) (c : PayoffCode) (n : ℕ)
    (hs : 0 < (polynomialBound p false n c.2).real) :
    (payoffBound p false n c).real ≤ payoffValue θ c ∧
      payoffValue θ c ≤ (payoffBound p true n c).real := by
  have hN := polynomialBound_sound hp hθ c.1 n
  have hD := polynomialBound_sound hp hθ c.2 n
  have hDp : 0 < c.2.eval θ := hs.trans_le hD.1
  have hDu : 0 < (polynomialBound p true n c.2).real := hDp.trans_le hD.2
  simp only [payoffBound, Bool.not_false, Bool.not_true, RawQ.real_div, payoffValue]
  constructor
  · exact div_le_div₀ (PositivePolynomial.eval_nonneg _ _ hθ) hN.1 hDp hD.2
  · exact div_le_div₀ (polynomialBound_nonneg p true n c.1) hN.2 hs hD.1

theorem payoffBound_tendsto {p : Baire} {θ : ℕ → ℝ} (hp : TableNames p θ)
    (hθ : ∀ i, 0 ≤ θ i) (c : PayoffCode) (hc : 0 < c.2.eval θ) (upper : Bool) :
    Tendsto (fun n => (payoffBound p upper n c).real) atTop (𝓝 (payoffValue θ c)) := by
  have hh :=
    (polynomialBound_tendsto hp hθ c.1 upper).div
      (polynomialBound_tendsto hp hθ c.2 (!upper)) hc.ne'
  refine Tendsto.congr ?_ hh
  intro n
  simp only [Pi.div_apply, payoffBound, RawQ.real_div]

theorem denominatorsSafe_eventually {p : Baire} {θ : ℕ → ℝ} (hp : TableNames p θ)
    (hθ : ∀ i, 0 < θ i) (G : PolynomialGameCode) (hG : ValidPolynomialGame G) :
    ∀ᶠ n in atTop, denominatorsSafe p G n = true := by
  have hh : ∀ᶠ n in atTop, ∀ c ∈ G.1.toFinset,
      0 < (polynomialBound p false n c.2).real := by
    apply (Filter.eventually_all_finset G.1.toFinset).mpr
    intro c hc
    have hc' : c ∈ G.1 := by simpa using hc
    exact (polynomialBound_tendsto hp (fun i => (hθ i).le) c.2 false)
      (Ioi_mem_nhds (PositivePolynomial.eval_pos _ θ (hG.2.2 c hc').2 hθ))
  filter_upwards [hh] with n hn
  simpa only [denominatorsSafe, List.all_eq_true, decide_eq_true_eq, RawQ.lt_iff,
    RawQ.real_nat, Nat.cast_zero, List.mem_toFinset] using hn

theorem valueBound_sound {p : Baire} {θ : ℕ → ℝ} (hp : TableNames p θ)
    (hθ : ∀ i, 0 < θ i) (G : PolynomialGameCode) (hG : ValidPolynomialGame G)
    (P : RankProgram) (n : ℕ) (hs : denominatorsSafe p G n = true) :
    (valueBound p G P false n).real ≤ programValue (leafValue G θ) P ∧
      programValue (leafValue G θ) P ≤ (valueBound p G P true n).real := by
  have hb (i : ℕ) : (payoffBound p false n (leafCode G i)).real ≤ leafValue G θ i ∧
      leafValue G θ i ≤ (payoffBound p true n (leafCode G i)).real := by
    apply payoffBound_sound hp (fun i => (hθ i).le)
    have hh := (List.all_eq_true.mp hs) (leafCode G i) (leafCode_mem G hG i)
    simpa only [decide_eq_true_eq, RawQ.lt_iff, RawQ.real_nat, Nat.cast_zero] using hh
  simp only [valueBound, circuitEval_raw_real, ← circuitEval_eq_programValue]
  exact ⟨circuitEval_mono (fun i => (hb i).1) P, circuitEval_mono (fun i => (hb i).2) P⟩

theorem valueBound_tendsto {p : Baire} {θ : ℕ → ℝ} (hp : TableNames p θ)
    (hθ : ∀ i, 0 < θ i) (G : PolynomialGameCode) (hG : ValidPolynomialGame G)
    (P : RankProgram) (upper : Bool) :
    Tendsto (fun n => (valueBound p G P upper n).real) atTop
      (𝓝 (programValue (leafValue G θ) P)) := by
  simp only [valueBound, circuitEval_raw_real, ← circuitEval_eq_programValue]
  exact circuitEval_tendsto (fun i => payoffBound_tendsto hp (fun i => (hθ i).le)
    (leafCode G i) (leafCode_denominator_pos G hG θ hθ i) upper) P

def approximationReady (p : Baire) (G : PolynomialGameCode) (P : RankProgram)
    (precision stage : ℕ) : Bool :=
  denominatorsSafe p G stage && decide
    (((valueBound p G P true stage).sub (valueBound p G P false stage)).lt
      (RawQ.dyadic precision))

def valueApproximation (p : Baire) (a : (PolynomialGameCode × RankProgram) × ℕ) : Part RawQ :=
  (Nat.rfind (fun n => Part.some (approximationReady p a.1.1 a.1.2 a.2 n))).map
    (fun n => valueBound p a.1.1 a.1.2 false n)

theorem approximationReady_eventually {p : Baire} {θ : ℕ → ℝ} (hp : TableNames p θ)
    (hθ : ∀ i, 0 < θ i) (G : PolynomialGameCode) (hG : ValidPolynomialGame G)
    (P : RankProgram) (m : ℕ) : ∀ᶠ n in atTop, approximationReady p G P m n = true := by
  have ht := (valueBound_tendsto hp hθ G hG P true).sub
    (valueBound_tendsto hp hθ G hG P false)
  have hw : ∀ᶠ n in atTop,
      (valueBound p G P true n).real - (valueBound p G P false n).real < epsilon m := by
    exact ht (by simpa only [sub_self] using Iio_mem_nhds (epsilon_pos m))
  filter_upwards [denominatorsSafe_eventually hp hθ G hG, hw] with n hn hw
  simpa only [approximationReady, hn, Bool.true_and, decide_eq_true_eq,
    RawQ.lt_iff, RawQ.real_sub, RawQ.real_dyadic, epsilon] using hw

theorem valueApproximation_total {p : Baire} {θ : ℕ → ℝ} (hp : TableNames p θ)
    (hθ : ∀ i, 0 < θ i) (G : PolynomialGameCode) (hG : ValidPolynomialGame G)
    (P : RankProgram) (m : ℕ) : (valueApproximation p ((G, P), m)).Dom := by
  obtain ⟨n, hn⟩ := (approximationReady_eventually hp hθ G hG P m).exists
  change (Nat.rfind (fun n => Part.some (approximationReady p G P m n))).Dom
  apply Nat.rfind_dom'.mpr
  exact ⟨n, by simpa using hn, fun {_} _ => trivial⟩

theorem valueApproximation_error {p : Baire} {θ : ℕ → ℝ} (hp : TableNames p θ)
    (hθ : ∀ i, 0 < θ i) (G : PolynomialGameCode) (hG : ValidPolynomialGame G)
    (P : RankProgram) (m : ℕ) (q : RawQ)
    (hq : q ∈ valueApproximation p ((G, P), m)) :
    |q.real - programValue (leafValue G θ) P| ≤ epsilon m := by
  obtain ⟨n, hn, rfl⟩ := (Part.mem_map_iff _).mp hq
  have hr : approximationReady p G P m n = true := by
    simpa using Nat.rfind_spec hn
  obtain ⟨hs, hw⟩ := Bool.and_eq_true_iff.mp hr
  have hb := valueBound_sound hp hθ G hG P n hs
  have hw' : (valueBound p G P true n).real - (valueBound p G P false n).real < epsilon m := by
    simpa only [decide_eq_true_eq, RawQ.lt_iff, RawQ.real_sub, RawQ.real_dyadic, epsilon] using hw
  rw [abs_of_nonpos (by linarith : (valueBound p G P false n).real -
    programValue (leafValue G θ) P ≤ 0)]
  linarith

end FactorGraphDebate.Effective
