module

public import FactorGraphDebateInCohomology.EffectiveIntervals

/-! # Uniform programs for the polynomial enclosure algorithms -/

@[expose] public section

namespace FactorGraphDebate.Effective

theorem rationalBound_primrec : Primrec
    (fun a : Bool × RawQ × ℕ => rationalBound a.1 a.2.1 a.2.2) := by
  unfold rationalBound
  apply RawQ.primrec_max.comp (Primrec.const (RawQ.nat 0))
  apply Primrec.cond Primrec.fst
  · exact RawQ.primrec_add.comp (Primrec.fst.comp Primrec.snd)
      (RawQ.primrec_dyadic.comp (Primrec.snd.comp Primrec.snd))
  · exact RawQ.primrec_sub.comp (Primrec.fst.comp Primrec.snd)
      (RawQ.primrec_dyadic.comp (Primrec.snd.comp Primrec.snd))

theorem entryBound_computable : OracleComputable
    (fun p (a : Bool × ℕ × ℕ) => entryBound p a.1 a.2.1 a.2.2) := by
  have hr : OracleComputable (fun p (a : Bool × ℕ × ℕ) =>
      readRational p a.2.1 a.2.2) :=
    readRational_computable.precomp Primrec.snd.to_comp
  exact ((OracleComputable.prim Primrec.fst).pair
    (hr.pair (OracleComputable.prim (Primrec.snd.comp Primrec.snd)))).map
      rationalBound_primrec.to_comp

theorem monomialBound_computable : OracleComputable
    (fun p (a : (Bool × ℕ) × List ℕ) => monomialBound p a.1.1 a.1.2 a.2) := by
  have he : OracleComputable
      (fun p (a : ((Bool × ℕ) × ℕ) × RawQ) => entryBound p a.1.1.1 a.1.2 a.1.1.2) := by
    exact entryBound_computable.precomp
      (show Primrec (fun a : ((Bool × ℕ) × ℕ) × RawQ =>
        (a.1.1.1, a.1.2, a.1.1.2)) from by fun_prop).to_comp
  have hs : OracleComputable
      (fun p (a : ((Bool × ℕ) × ℕ) × RawQ) =>
        a.2.mul (entryBound p a.1.1.1 a.1.2 a.1.1.2)) :=
    ((OracleComputable.prim Primrec.snd).pair he).map RawQ.primrec_mul.to_comp
  exact OracleComputable.listRec (OracleComputable.prim (Primrec.const (RawQ.nat 1))) hs

theorem polynomialBound_computable : OracleComputable
    (fun p (a : (Bool × ℕ) × PositivePolynomial) => polynomialBound p a.1.1 a.1.2 a.2) := by
  have he : OracleComputable
      (fun p (a : ((Bool × ℕ) × List ℕ) × RawQ) =>
        monomialBound p a.1.1.1 a.1.1.2 a.1.2) :=
    monomialBound_computable.precomp Primrec.fst.to_comp
  have hs : OracleComputable
      (fun p (a : ((Bool × ℕ) × List ℕ) × RawQ) =>
        a.2.add (monomialBound p a.1.1.1 a.1.1.2 a.1.2)) :=
    ((OracleComputable.prim Primrec.snd).pair he).map RawQ.primrec_add.to_comp
  exact OracleComputable.listRec (OracleComputable.prim (Primrec.const (RawQ.nat 0))) hs

end FactorGraphDebate.Effective
