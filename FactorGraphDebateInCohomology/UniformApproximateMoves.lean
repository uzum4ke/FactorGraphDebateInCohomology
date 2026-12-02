module

public import FactorGraphDebateInCohomology.ValuePrograms
public import FactorGraphDebateInCohomology.FiniteChoice

/-! # One uniform effective procedure for approximate moves

All children are enclosed at a common stage. A rational tournament then
chooses a move with local loss at most twice the requested dyadic error.
This closes the effective composition of value approximation and finite choice.
-/

@[expose] public section

namespace FactorGraphDebate.Effective

open Filter Topology

def moveSamples (p : Baire) (a : PolynomialGameCode × ℕ) : List RawQ :=
  a.1.2.2.map (fun P => valueBound p a.1 P false a.2)

def sampleChoice (a : Bool × List RawQ) : ℕ :=
  pickIndex (rationalComparison (fun i => a.2[i]?.getD (RawQ.nat 0))) a.1 (List.range a.2.length)

def movesReady (p : Baire) (a : (PolynomialGameCode × ℕ) × ℕ) : Bool :=
  a.1.1.2.2.all (fun P => approximationReady p a.1.1 P a.1.2 a.2)

def approximateMove (p : Baire) (a : PolynomialGameCode × ℕ) : Part ℕ :=
  (Nat.rfind (fun n => Part.some (movesReady p (a, n)))).map
    (fun n => sampleChoice (a.1.2.1, moveSamples p (a.1, n)))

theorem moveSamples_computable : OracleComputable moveSamples := by
  have hf : OracleComputable (fun p (a : (PolynomialGameCode × ℕ) × RankProgram) =>
      valueBound p a.1.1 a.2 false a.1.2) :=
    valueBound_computable.precomp
      (g := fun a : (PolynomialGameCode × ℕ) × RankProgram => (((a.1.1, a.2), false), a.1.2))
      (show Primrec (fun a : (PolynomialGameCode × ℕ) × RankProgram =>
        (((a.1.1, a.2), false), a.1.2)) from by fun_prop).to_comp
  exact hf.listMap.precomp (g := fun a : PolynomialGameCode × ℕ => (a, a.1.2.2))
    (show Primrec (fun a : PolynomialGameCode × ℕ => (a, a.1.2.2)) from by fun_prop).to_comp

theorem sampleChoice_primrec : Primrec sampleChoice := by
  have hh : Primrec (fun a : Bool × List RawQ => ((a.2, a.1), List.range a.2.length)) := by
    fun_prop
  exact Primrec.comp (g := fun a : Bool × List RawQ => ((a.2, a.1), List.range a.2.length))
    rationalPick_primrec hh

theorem movesReady_computable : OracleComputable movesReady := by
  have hf : OracleComputable
      (fun p (a : ((PolynomialGameCode × ℕ) × ℕ) × RankProgram) =>
        approximationReady p a.1.1.1 a.2 a.1.1.2 a.1.2) :=
    approximationReady_computable.precomp
      (g := fun a : ((PolynomialGameCode × ℕ) × ℕ) × RankProgram =>
        (((a.1.1.1, a.2), a.1.1.2), a.1.2))
      (show Primrec (fun a : ((PolynomialGameCode × ℕ) × ℕ) × RankProgram =>
        (((a.1.1.1, a.2), a.1.1.2), a.1.2)) from by fun_prop).to_comp
  have hm : OracleComputable (fun p (a : (PolynomialGameCode × ℕ) × ℕ) =>
      a.1.1.2.2.map (fun P => approximationReady p a.1.1 P a.1.2 a.2)) :=
    hf.listMap.precomp
      (g := fun a : (PolynomialGameCode × ℕ) × ℕ => (a, a.1.1.2.2))
      (show Primrec (fun a : (PolynomialGameCode × ℕ) × ℕ => (a, a.1.1.2.2))
        from by fun_prop).to_comp
  have ha : Primrec (fun l : List Bool => l.all id) :=
    Primrec.list_all Primrec.id Primrec.snd
  apply (hm.map (g := fun l : List Bool => l.all id) ha.to_comp).congr
  intro p a
  simp only [movesReady, List.all_map]
  congr 1

theorem approximateMove_partrec : OraclePartrec approximateMove := by
  have hs : OraclePartrec (fun p (a : PolynomialGameCode × ℕ) =>
      Nat.rfind (fun n => Part.some (movesReady p (a, n)))) := OraclePartrec.search movesReady_computable
  have hm : OracleComputable (fun p (a : (PolynomialGameCode × ℕ) × ℕ) =>
      moveSamples p (a.1.1, a.2)) :=
    moveSamples_computable.precomp (g := fun a : (PolynomialGameCode × ℕ) × ℕ => (a.1.1, a.2))
      (show Primrec (fun a : (PolynomialGameCode × ℕ) × ℕ => (a.1.1, a.2)) from by fun_prop).to_comp
  have hp : OracleComputable (fun p (a : (PolynomialGameCode × ℕ) × ℕ) =>
      (a.1.1.2.1, moveSamples p (a.1.1, a.2))) :=
    (OracleComputable.prim (show Primrec (fun a : (PolynomialGameCode × ℕ) × ℕ => a.1.1.2.1)
      from by fun_prop)).pair hm
  have hc := hp.map (g := sampleChoice) sampleChoice_primrec.to_comp
  apply (OraclePartrec.bind hs hc).congr
  intro p a
  simp only [approximateMove, Part.bind_some_eq_map]

theorem movesReady_eventually {p : Baire} {θ : ℕ → ℝ} (hp : TableNames p θ)
    (hθ : ∀ i, 0 < θ i) (G : PolynomialGameCode) (hG : ValidPolynomialGame G) (m : ℕ) :
    ∀ᶠ n in atTop, movesReady p ((G, m), n) = true := by
  have hh : ∀ᶠ n in atTop, ∀ P ∈ G.2.2.toFinset, approximationReady p G P m n = true := by
    apply (Filter.eventually_all_finset G.2.2.toFinset).mpr
    intro P hP
    exact approximationReady_eventually hp hθ G hG P m
  filter_upwards [hh] with n hn
  simpa only [movesReady, List.all_eq_true, List.mem_toFinset] using hn

theorem approximateMove_total {p : Baire} {θ : ℕ → ℝ} (hp : TableNames p θ)
    (hθ : ∀ i, 0 < θ i) (G : PolynomialGameCode) (hG : ValidPolynomialGame G) (m : ℕ) :
    (approximateMove p (G, m)).Dom := by
  obtain ⟨n, hn⟩ := (movesReady_eventually hp hθ G hG m).exists
  change (Nat.rfind (fun n => Part.some (movesReady p ((G, m), n)))).Dom
  exact Nat.rfind_dom'.mpr ⟨n, by simpa using hn, fun {_} _ => trivial⟩

theorem approximationReady_error {p : Baire} {θ : ℕ → ℝ} (hp : TableNames p θ)
    (hθ : ∀ i, 0 < θ i) (G : PolynomialGameCode) (hG : ValidPolynomialGame G)
    (P : RankProgram) (m n : ℕ) (hr : approximationReady p G P m n = true) :
    |(valueBound p G P false n).real - programValue (leafValue G θ) P| ≤ epsilon m := by
  obtain ⟨hs, hw⟩ := Bool.and_eq_true_iff.mp hr
  have hb := valueBound_sound hp hθ G hG P n hs
  have hw' : (valueBound p G P true n).real - (valueBound p G P false n).real < epsilon m := by
    simpa only [decide_eq_true_eq, RawQ.lt_iff, RawQ.real_sub, RawQ.real_dyadic, epsilon] using hw
  rw [abs_of_nonpos (by linarith : (valueBound p G P false n).real -
    programValue (leafValue G θ) P ≤ 0)]
  linarith

def ApproximateMoveSpec (G : PolynomialGameCode) (θ : ℕ → ℝ) (m k : ℕ) : Prop :=
  let v := fun j => programValue (leafValue G θ) (G.2.2[j]?.getD [])
  k < G.2.2.length ∧ ∀ j < G.2.2.length,
    if G.2.1 then v j ≤ v k + 2 * epsilon m else v k ≤ v j + 2 * epsilon m

theorem approximateMove_correct {p : Baire} {θ : ℕ → ℝ} (hp : TableNames p θ)
    (hθ : ∀ i, 0 < θ i) (G : PolynomialGameCode) (hG : ValidPolynomialGame G) (m k : ℕ)
    (hk : k ∈ approximateMove p (G, m)) : ApproximateMoveSpec G θ m k := by
  obtain ⟨n, hn, rfl⟩ := (Part.mem_map_iff _).mp hk
  have hr : movesReady p ((G, m), n) = true := by simpa using Nat.rfind_spec hn
  let qs := moveSamples p (G, n)
  let q : ℕ → RawQ := fun j => qs[j]?.getD (RawQ.nat 0)
  let v : ℕ → ℝ := fun j => programValue (leafValue G θ) (G.2.2[j]?.getD [])
  have hlen : qs.length = G.2.2.length := by simp [qs, moveSamples]
  have herr (j : ℕ) (hj : j ∈ List.range qs.length) : |(q j).real - v j| ≤ epsilon m := by
    have hj' : j < G.2.2.length := by simpa only [List.mem_range, hlen] using hj
    have hP : G.2.2[j]?.getD [] ∈ G.2.2 := by
      rw [List.getElem?_eq_getElem hj', Option.getD_some]
      exact List.getElem_mem _
    have hrP := List.all_eq_true.mp hr _ hP
    have he := approximationReady_error hp hθ G hG _ m n hrP
    have hget := getD_map_at (fun P => valueBound p G P false n) G.2.2 j hj' [] (RawQ.nat 0)
    change |((G.2.2.map (fun P => valueBound p G P false n))[j]?.getD
      (RawQ.nat 0)).real - v j| ≤ epsilon m
    rw [← hget]
    exact he
  have hl : List.range qs.length ≠ [] := by
    have hp : 0 < qs.length := by rw [hlen]; exact List.length_pos_iff.mpr hG.2.1
    simpa using hp.ne'
  have hh := approximate_choice q v (epsilon m) G.2.1 (List.range qs.length) hl herr
  simpa only [ApproximateMoveSpec, sampleChoice, List.mem_range, q, v, qs, moveSamples,
    List.length_map] using hh

/-- One partial oracle program chooses certified approximate moves at every finite size. -/
theorem uniform_approximate_move_realizer :
    OraclePartrec approximateMove ∧
    ∀ (p : Baire) (θ : ℕ → ℝ), TableNames p θ → (∀ i, 0 < θ i) →
      ∀ G, ValidPolynomialGame G → ∀ m,
        (approximateMove p (G, m)).Dom ∧
          ∀ k ∈ approximateMove p (G, m), ApproximateMoveSpec G θ m k := by
  refine ⟨approximateMove_partrec, ?_⟩
  intro p θ hp hθ G hG m
  exact ⟨approximateMove_total hp hθ G hG m,
    fun k hk => approximateMove_correct hp hθ G hG m k hk⟩

end FactorGraphDebate.Effective
