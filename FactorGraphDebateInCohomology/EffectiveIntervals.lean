module

public import FactorGraphDebateInCohomology.CauchyNames

/-! # Effective enclosing bounds for positive polynomial partition functions -/

@[expose] public section

namespace FactorGraphDebate.Effective

open Filter Topology

abbrev PositivePolynomial := List (List ℕ)

def rationalBound (upper : Bool) (q : RawQ) (n : ℕ) : RawQ :=
  (RawQ.nat 0).max (bif upper then q.add (RawQ.dyadic n) else q.sub (RawQ.dyadic n))

def entryBound (p : Baire) (upper : Bool) (i n : ℕ) : RawQ :=
  rationalBound upper (readRational p i n) n

def monomialBound (p : Baire) (upper : Bool) (n : ℕ) (m : List ℕ) : RawQ :=
  m.foldl (fun a i => a.mul (entryBound p upper i n)) (RawQ.nat 1)

def polynomialBound (p : Baire) (upper : Bool) (n : ℕ) (P : PositivePolynomial) : RawQ :=
  P.foldl (fun a m => a.add (monomialBound p upper n m)) (RawQ.nat 0)

noncomputable def PositivePolynomial.eval (P : PositivePolynomial) (θ : ℕ → ℝ) : ℝ :=
  (P.map (fun m => (m.map θ).prod)).sum

theorem rationalBound_real (upper : Bool) (q : RawQ) (n : ℕ) :
    (rationalBound upper q n).real =
      Max.max 0 (bif upper then q.real + epsilon n else q.real - epsilon n) := by
  cases upper <;> simp [rationalBound, epsilon]

theorem entryBound_nonneg (p : Baire) (upper : Bool) (i n : ℕ) :
    0 ≤ (entryBound p upper i n).real := by
  rw [entryBound, rationalBound_real]
  exact le_max_left _ _

theorem entryBound_sound {p : Baire} {θ : ℕ → ℝ} (hp : TableNames p θ)
    (hθ : ∀ i, 0 ≤ θ i) (i n : ℕ) :
    (entryBound p false i n).real ≤ θ i ∧ θ i ≤ (entryBound p true i n).real := by
  have hh := abs_le.mp (hp i n)
  simp only [entryBound, rationalBound_real, Bool.cond_false, Bool.cond_true]
  exact ⟨max_le (hθ i) (by linarith), le_trans (by linarith) (le_max_right _ _)⟩

theorem entryBound_tendsto {p : Baire} {θ : ℕ → ℝ} (hp : TableNames p θ)
    (hθ : ∀ i, 0 ≤ θ i) (upper : Bool) (i : ℕ) :
    Tendsto (fun n => (entryBound p upper i n).real) atTop (𝓝 (θ i)) := by
  have hq := (hp i).tendsto
  cases upper
  · have hh := (tendsto_const_nhds (x := (0 : ℝ))).max (hq.sub epsilon_tendsto)
    simpa only [entryBound, rationalBound_real, Bool.cond_false, sub_zero,
      max_eq_right (hθ i)] using hh
  · have hh := (tendsto_const_nhds (x := (0 : ℝ))).max (hq.add epsilon_tendsto)
    simpa only [entryBound, rationalBound_real, Bool.cond_true, add_zero,
      max_eq_right (hθ i)] using hh

theorem monomialBound_real (p : Baire) (upper : Bool) (n : ℕ) (m : List ℕ) :
    (monomialBound p upper n m).real = (m.map (fun i => (entryBound p upper i n).real)).prod := by
  have hh (l : List ℕ) (a : RawQ) :
      (l.foldl (fun b i => b.mul (entryBound p upper i n)) a).real =
        a.real * (l.map (fun i => (entryBound p upper i n).real)).prod := by
    induction l generalizing a with
    | nil => simp
    | cons i l ih => simp only [List.foldl_cons, ih, RawQ.real_mul, List.map_cons,
        List.prod_cons, mul_assoc]
  simpa only [monomialBound, RawQ.real_nat, Nat.cast_one, one_mul] using hh m (RawQ.nat 1)

theorem polynomialBound_real (p : Baire) (upper : Bool) (n : ℕ) (P : PositivePolynomial) :
    (polynomialBound p upper n P).real =
      P.eval (fun i => (entryBound p upper i n).real) := by
  have hh (l : PositivePolynomial) (a : RawQ) :
      (l.foldl (fun b m => b.add (monomialBound p upper n m)) a).real =
        a.real + l.eval (fun i => (entryBound p upper i n).real) := by
    induction l generalizing a with
    | nil => simp [PositivePolynomial.eval]
    | cons m l ih =>
      simp only [List.foldl_cons, ih, RawQ.real_add, monomialBound_real,
        PositivePolynomial.eval, List.map_cons, List.sum_cons, add_assoc]
  simpa only [polynomialBound, RawQ.real_nat, Nat.cast_zero, zero_add] using hh P (RawQ.nat 0)

theorem PositivePolynomial.eval_nonneg (P : PositivePolynomial) (θ : ℕ → ℝ)
    (hθ : ∀ i, 0 ≤ θ i) : 0 ≤ P.eval θ := by
  unfold eval
  apply List.sum_nonneg
  intro x hx
  obtain ⟨m, _, rfl⟩ := List.mem_map.mp hx
  apply List.prod_nonneg
  intro y hy
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
  exact hθ i

theorem PositivePolynomial.eval_mono (P : PositivePolynomial) (θ ψ : ℕ → ℝ)
    (hθ : ∀ i, 0 ≤ θ i) (h : ∀ i, θ i ≤ ψ i) : P.eval θ ≤ P.eval ψ := by
  have hm (m : List ℕ) : (m.map θ).prod ≤ (m.map ψ).prod := by
    induction m with
    | nil => rfl
    | cons i m ih =>
      simp only [List.map_cons, List.prod_cons]
      exact mul_le_mul (h i) ih (List.prod_nonneg (by
        intro x hx; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx; exact hθ j))
        ((hθ i).trans (h i))
  induction P with
  | nil => rfl
  | cons m P ih =>
      simp only [eval, List.map_cons, List.sum_cons] at ih ⊢
      exact add_le_add (hm m) ih

theorem PositivePolynomial.eval_tendsto (P : PositivePolynomial)
    (θ : ℕ → ℕ → ℝ) (ψ : ℕ → ℝ)
    (h : ∀ i, Tendsto (fun n => θ n i) atTop (𝓝 (ψ i))) :
    Tendsto (fun n => P.eval (θ n)) atTop (𝓝 (P.eval ψ)) := by
  have hm (m : List ℕ) : Tendsto (fun n => (m.map (θ n)).prod) atTop
      (𝓝 (m.map ψ).prod) := by
    induction m with
    | nil => exact tendsto_const_nhds
    | cons i m ih => simpa only [List.map_cons, List.prod_cons] using (h i).mul ih
  induction P with
  | nil => exact tendsto_const_nhds
  | cons m P ih => simpa only [eval, List.map_cons, List.sum_cons] using (hm m).add ih

theorem polynomialBound_sound {p : Baire} {θ : ℕ → ℝ} (hp : TableNames p θ)
    (hθ : ∀ i, 0 ≤ θ i) (P : PositivePolynomial) (n : ℕ) :
    (polynomialBound p false n P).real ≤ P.eval θ ∧
      P.eval θ ≤ (polynomialBound p true n P).real := by
  simp only [polynomialBound_real]
  exact ⟨P.eval_mono _ θ (fun i => entryBound_nonneg _ _ _ _)
    (fun i => (entryBound_sound hp hθ i n).1),
    P.eval_mono θ _ hθ (fun i => (entryBound_sound hp hθ i n).2)⟩

theorem polynomialBound_tendsto {p : Baire} {θ : ℕ → ℝ} (hp : TableNames p θ)
    (hθ : ∀ i, 0 ≤ θ i) (P : PositivePolynomial) (upper : Bool) :
    Tendsto (fun n => (polynomialBound p upper n P).real) atTop (𝓝 (P.eval θ)) := by
  simp only [polynomialBound_real]
  exact P.eval_tendsto _ θ (fun i => entryBound_tendsto hp hθ upper i)

end FactorGraphDebate.Effective
