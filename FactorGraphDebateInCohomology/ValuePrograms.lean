module

public import FactorGraphDebateInCohomology.QuotientEnclosures
public import FactorGraphDebateInCohomology.FiniteRankAlgorithms

/-! # Uniform programs producing fast Cauchy names of game values -/

@[expose] public section

namespace FactorGraphDebate.Effective

namespace OracleComputable

theorem listMap {A B C : Type} [Primcodable A] [Primcodable B] [Primcodable C]
    {f : Baire → A × B → C} (hf : OracleComputable f) :
    OracleComputable (fun p (a : A × List B) => a.2.map (fun b => f p (a.1, b))) := by
  have he : OracleComputable (fun p (a : (A × B) × List C) => f p a.1) :=
    hf.precomp (g := fun a : (A × B) × List C => a.1) Primrec.fst.to_comp
  have hs : OracleComputable (fun p (a : (A × B) × List C) =>
      a.2 ++ [f p a.1]) := by
    have hp : OracleComputable (fun p (a : (A × B) × List C) => (a.2, f p a.1)) :=
      (OracleComputable.prim Primrec.snd).pair he
    exact hp.map (g := fun a : List C × C => a.1 ++ [a.2])
      (show Primrec (fun a : List C × C => a.1 ++ [a.2]) from by fun_prop).to_comp
  have hh := OracleComputable.listRec (OracleComputable.prim (Primrec.const ([] : List C))) hs
  apply hh.congr
  intro p a
  have hfold (l : List B) (s : List C) :
      l.foldl (fun s b => s ++ [f p (a.1, b)]) s = s ++ l.map (fun b => f p (a.1, b)) := by
    induction l generalizing s with
    | nil => simp
    | cons b l ih => simp only [List.foldl_cons, ih, List.map_cons, List.append_assoc,
        List.cons_append, List.nil_append]
  exact (hfold a.2 []).trans (List.nil_append _)

end OracleComputable

section RawRules
variable {A : Type} [Primcodable A]
@[fun_prop] theorem primrec_qmax {f g : A → RawQ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => (f a).max (g a)) := RawQ.primrec_max.comp hf hg
@[fun_prop] theorem primrec_qmin {f g : A → RawQ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => (f a).min (g a)) := RawQ.primrec_min.comp hf hg
end RawRules

theorem payoffBound_computable : OracleComputable
    (fun p (a : (Bool × ℕ) × PayoffCode) => payoffBound p a.1.1 a.1.2 a.2) := by
  have hn : OracleComputable (fun p (a : (Bool × ℕ) × PayoffCode) =>
      polynomialBound p a.1.1 a.1.2 a.2.1) :=
    polynomialBound_computable.precomp
      (g := fun a : (Bool × ℕ) × PayoffCode => (a.1, a.2.1))
      (show Primrec (fun a : (Bool × ℕ) × PayoffCode => (a.1, a.2.1)) from by fun_prop).to_comp
  have hd : OracleComputable (fun p (a : (Bool × ℕ) × PayoffCode) =>
      polynomialBound p (!a.1.1) a.1.2 a.2.2) :=
    polynomialBound_computable.precomp
      (g := fun a : (Bool × ℕ) × PayoffCode => ((!a.1.1, a.1.2), a.2.2))
      (show Primrec (fun a : (Bool × ℕ) × PayoffCode => ((!a.1.1, a.1.2), a.2.2))
        from by fun_prop).to_comp
  exact (hn.pair hd).map (g := fun a : RawQ × RawQ => a.1.div a.2) RawQ.primrec_div.to_comp

theorem denominatorsSafe_computable : OracleComputable
    (fun p (a : PolynomialGameCode × ℕ) => denominatorsSafe p a.1 a.2) := by
  have hb : OracleComputable (fun p (a : ℕ × PayoffCode) =>
      polynomialBound p false a.1 a.2.2) :=
    polynomialBound_computable.precomp
      (g := fun a : ℕ × PayoffCode => ((false, a.1), a.2.2))
      (show Primrec (fun a : ℕ × PayoffCode => ((false, a.1), a.2.2)) from by fun_prop).to_comp
  have hm : OracleComputable (fun p (a : PolynomialGameCode × ℕ) =>
      a.1.1.map (fun c => polynomialBound p false a.2 c.2)) :=
    hb.listMap.precomp (g := fun a : PolynomialGameCode × ℕ => (a.2, a.1.1))
      (show Primrec (fun a : PolynomialGameCode × ℕ => (a.2, a.1.1)) from by fun_prop).to_comp
  have ha : Primrec (fun l : List RawQ => l.all (fun q => decide ((RawQ.nat 0).lt q))) := by
    apply Primrec.list_all Primrec.id
    exact RawQ.primrec_lt.decide.comp (Primrec.const (RawQ.nat 0)) Primrec.snd
  apply (hm.map (g := fun l : List RawQ => l.all (fun q => decide ((RawQ.nat 0).lt q)))
    ha.to_comp).congr
  intro p a
  simp only [denominatorsSafe, List.all_map, Function.comp_apply]
  congr 1

def rawCircuit (values : List RawQ) (P : RankProgram) : RawQ :=
  circuitEval (fun i => values[i % values.length]?.getD (RawQ.nat 1)) RawQ.max RawQ.min P

theorem rawCircuit_primrec : Primrec (fun a : List RawQ × RankProgram => rawCircuit a.1 a.2) := by
  unfold rawCircuit circuitEval
  apply primrec_list_headD
  · apply Primrec.list_foldl
      (h := fun (a : List RawQ × RankProgram) (b : List RawQ × (ℕ × ℕ)) =>
        evalStep (fun i => a.1[i % a.1.length]?.getD (RawQ.nat 1)) RawQ.max RawQ.min b.1 b.2)
      Primrec.snd (Primrec.const [])
    apply Primrec₂.mk
    unfold evalStep
    fun_prop
  · fun_prop

theorem payoffBound_default (p : Baire) (upper : Bool) (n : ℕ) :
    payoffBound p upper n defaultPayoff = RawQ.nat 1 := by
  cases upper <;> rfl

theorem valueBound_eq_rawCircuit (p : Baire) (G : PolynomialGameCode) (P : RankProgram)
    (upper : Bool) (n : ℕ) :
    valueBound p G P upper n = rawCircuit (G.1.map (payoffBound p upper n)) P := by
  unfold valueBound rawCircuit
  congr 1
  funext i
  unfold leafCode
  by_cases h : G.1 = []
  · simp [h, payoffBound_default]
  · have hi : i % G.1.length < G.1.length := Nat.mod_lt _ (List.length_pos_iff.mpr h)
    rw [List.length_map, List.getElem?_map, List.getElem?_eq_getElem hi]
    rfl

abbrev BoundRequest := ((PolynomialGameCode × RankProgram) × Bool) × ℕ

theorem valueBound_computable : OracleComputable (fun p (a : BoundRequest) =>
    valueBound p a.1.1.1 a.1.1.2 a.1.2 a.2) := by
  have he : OracleComputable (fun p (a : BoundRequest × PayoffCode) =>
      payoffBound p a.1.1.2 a.1.2 a.2) :=
    payoffBound_computable.precomp
      (g := fun a : BoundRequest × PayoffCode => ((a.1.1.2, a.1.2), a.2))
      (show Primrec (fun a : BoundRequest × PayoffCode => ((a.1.1.2, a.1.2), a.2))
        from by fun_prop).to_comp
  have hm : OracleComputable (fun p (a : BoundRequest) =>
      a.1.1.1.1.map (payoffBound p a.1.2 a.2)) :=
    he.listMap.precomp (g := fun a : BoundRequest => (a, a.1.1.1.1))
      (show Primrec (fun a : BoundRequest => (a, a.1.1.1.1)) from by fun_prop).to_comp
  have hp : OracleComputable (fun p (a : BoundRequest) =>
      (a.1.1.1.1.map (payoffBound p a.1.2 a.2), a.1.1.2)) :=
    hm.pair (OracleComputable.prim (show Primrec (fun a : BoundRequest => a.1.1.2) from by fun_prop))
  exact (hp.map (g := fun a : List RawQ × RankProgram => rawCircuit a.1 a.2)
    rawCircuit_primrec.to_comp).congr (by intro p a; exact (valueBound_eq_rawCircuit _ _ _ _ _).symm)

abbrev ApproximationRequest := (PolynomialGameCode × RankProgram) × ℕ

theorem approximationReady_computable : OracleComputable
    (fun p (a : ApproximationRequest × ℕ) =>
      approximationReady p a.1.1.1 a.1.1.2 a.1.2 a.2) := by
  have hs : OracleComputable (fun p (a : ApproximationRequest × ℕ) =>
      denominatorsSafe p a.1.1.1 a.2) :=
    denominatorsSafe_computable.precomp
      (g := fun a : ApproximationRequest × ℕ => (a.1.1.1, a.2))
      (show Primrec (fun a : ApproximationRequest × ℕ => (a.1.1.1, a.2)) from by fun_prop).to_comp
  have hu : OracleComputable (fun p (a : ApproximationRequest × ℕ) =>
      valueBound p a.1.1.1 a.1.1.2 true a.2) :=
    valueBound_computable.precomp (g := fun a : ApproximationRequest × ℕ => ((a.1.1, true), a.2))
      (show Primrec (fun a : ApproximationRequest × ℕ => ((a.1.1, true), a.2)) from by fun_prop).to_comp
  have hl : OracleComputable (fun p (a : ApproximationRequest × ℕ) =>
      valueBound p a.1.1.1 a.1.1.2 false a.2) :=
    valueBound_computable.precomp (g := fun a : ApproximationRequest × ℕ => ((a.1.1, false), a.2))
      (show Primrec (fun a : ApproximationRequest × ℕ => ((a.1.1, false), a.2)) from by fun_prop).to_comp
  have hp := hs.pair ((hu.pair hl).pair
    (OracleComputable.prim (show Primrec (fun a : ApproximationRequest × ℕ => a.1.2) from by fun_prop)))
  have hf : Primrec (fun a : Bool × (RawQ × RawQ) × ℕ =>
      a.1 && decide ((a.2.1.1.sub a.2.1.2).lt (RawQ.dyadic a.2.2))) := by
    apply Primrec.and.comp Primrec.fst
    apply RawQ.primrec_lt.decide.comp
    · exact RawQ.primrec_sub.comp (by fun_prop) (by fun_prop)
    · exact RawQ.primrec_dyadic.comp (by fun_prop)
  exact hp.map (g := fun a : Bool × (RawQ × RawQ) × ℕ =>
    a.1 && decide ((a.2.1.1.sub a.2.1.2).lt (RawQ.dyadic a.2.2))) hf.to_comp

theorem valueApproximation_partrec : OraclePartrec valueApproximation := by
  have hs : OraclePartrec (fun p (a : ApproximationRequest) =>
      Nat.rfind (fun n => Part.some (approximationReady p a.1.1 a.1.2 a.2 n))) :=
    OraclePartrec.search approximationReady_computable
  have hv : OracleComputable (fun p (a : ApproximationRequest × ℕ) =>
      valueBound p a.1.1.1 a.1.1.2 false a.2) :=
    valueBound_computable.precomp (g := fun a : ApproximationRequest × ℕ => ((a.1.1, false), a.2))
      (show Primrec (fun a : ApproximationRequest × ℕ => ((a.1.1, false), a.2)) from by fun_prop).to_comp
  apply (OraclePartrec.bind hs hv).congr
  intro p a
  simp only [valueApproximation, Part.bind_some_eq_map]

end FactorGraphDebate.Effective
