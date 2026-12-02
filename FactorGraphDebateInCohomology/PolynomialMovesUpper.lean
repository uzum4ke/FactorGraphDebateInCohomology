module

public import FactorGraphDebateInCohomology.PolynomialMoveProblem
public import FactorGraphDebateInCohomology.FiniteRankAlgorithms

/-! # The computable upper reduction to one finite parallel batch of LPO -/

@[expose] public section

namespace FactorGraphDebate.Effective

@[fun_prop] theorem leafCode_primrec : Primrec
    (fun a : PolynomialGameCode × ℕ => leafCode a.1 a.2) := by
  unfold leafCode
  fun_prop

theorem decodeGame_primrec : Primrec
    (fun n : ℕ => (Encodable.decode (α := PolynomialGameCode) n).getD ([], false, [])) :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const ([], false, []))

theorem gameCode_computable : OracleComputable (fun p (_ : Unit) => gameCode p) := by
  exact (OracleComputable.query.precomp (g := fun _ : Unit => 0)
    (Primrec.const 0).to_comp).map decodeGame_primrec.to_comp

theorem comparisonBatch_computable : OracleComputable comparisonBatch := by
  have hsize : OracleComputable (fun p (_ : Unit) =>
      (gameCode p).1.length * (gameCode p).1.length) :=
    gameCode_computable.map
      (g := fun G : PolynomialGameCode => G.1.length * G.1.length)
      (show Primrec (fun G : PolynomialGameCode => G.1.length * G.1.length)
        from by fun_prop).to_comp
  have hg : OracleComputable (fun p (_ : ℕ × ℕ) => gameCode p) :=
    gameCode_computable.precomp (g := fun _ : ℕ × ℕ => ()) (Primrec.const ()).to_comp
  have hargs : Primrec (fun a : PolynomialGameCode × (ℕ × ℕ) =>
      ((leafCode a.1 (a.2.1 / a.1.1.length), leafCode a.1 (a.2.1 % a.1.1.length)), a.2.2)) := by
    fun_prop
  have hp : OracleComputable (fun p (a : ℕ × ℕ) => (gameCode p, a)) :=
    OracleComputable.pair hg (OracleComputable.prim (f := fun a : ℕ × ℕ => a) Primrec.id)
  have hcall : OracleComputable (fun p (a : ℕ × ℕ) =>
      ((leafCode (gameCode p) (a.1 / (gameCode p).1.length),
        leafCode (gameCode p) (a.1 % (gameCode p).1.length)), a.2)) :=
    OracleComputable.map hp
      (g := fun a : PolynomialGameCode × (ℕ × ℕ) =>
        ((leafCode a.1 (a.2.1 / a.1.1.length), leafCode a.1 (a.2.1 % a.1.1.length)), a.2.2))
      hargs.to_comp
  have hc : OracleComputable (fun p (a : ℕ × ℕ) => comparisonObservation p
      (leafCode (gameCode p) (a.1 / (gameCode p).1.length))
      (leafCode (gameCode p) (a.1 % (gameCode p).1.length)) a.2) :=
    OracleComputable.comp
      (f := fun p (a : (PayoffCode × PayoffCode) × ℕ) =>
        comparisonObservation p a.1.1 a.1.2 a.2)
      (g := fun p (a : ℕ × ℕ) =>
        ((leafCode (gameCode p) (a.1 / (gameCode p).1.length),
          leafCode (gameCode p) (a.1 % (gameCode p).1.length)), a.2))
      comparisonObservation_computable hcall
  have hb : Primrec bitNat := Primrec.dom_bool _
  exact packedInput_computable
    (header := fun p => (gameCode p).1.length * (gameCode p).1.length)
    (data := fun p (a : ℕ × ℕ) => bitNat (comparisonObservation p
      (leafCode (gameCode p) (a.1 / (gameCode p).1.length))
      (leafCode (gameCode p) (a.1 % (gameCode p).1.length)) a.2))
    hsize (hc.map (g := bitNat) hb.to_comp)

theorem moveListPost_primrec : Primrec
    (fun a : PolynomialGameCode × ℕ =>
      Encodable.encode (completeMoveList
        (finiteOrder a.1.1.length ((Encodable.decode (α := List Bool) a.2).getD []))
          a.1.2.1 a.1.2.2)) := by
  have ha : Primrec (fun a : PolynomialGameCode × ℕ =>
      ((a.1.1.length, (Encodable.decode (α := List Bool) a.2).getD []),
        (a.1.2.1, a.1.2.2))) := by
    apply Primrec.pair
    · apply Primrec.pair
      · fun_prop
      · exact Primrec.option_getD.comp (Primrec.decode.comp Primrec.snd) (Primrec.const [])
    · fun_prop
  have hh : Primrec (fun a : PolynomialGameCode × ℕ => completeMoveList
      (finiteOrder a.1.1.length ((Encodable.decode (α := List Bool) a.2).getD []))
        a.1.2.1 a.1.2.2) := Primrec.comp
      (f := fun b : (ℕ × List Bool) × (Bool × List RankProgram) =>
        completeMoveList (finiteOrder b.1.1 b.1.2) b.2.1 b.2.2)
      (g := fun a : PolynomialGameCode × ℕ =>
        ((a.1.1.length, (Encodable.decode (α := List Bool) a.2).getD []),
          (a.1.2.1, a.1.2.2))) completeMoveList_primrec ha
  exact Primrec.comp (Primrec.encode (α := List ℕ)) hh

theorem moveListPost_computable : OracleComputable moveListPost := by
  have hg : OracleComputable (fun p (_ : ℕ) => gameCode p) :=
    gameCode_computable.precomp (g := fun _ : ℕ => ()) (Primrec.const ()).to_comp
  have hp : OracleComputable (fun p (a : ℕ) => (gameCode p, a)) :=
    hg.pair (OracleComputable.prim (f := fun a : ℕ => a) Primrec.id)
  exact hp.map (g := fun a : PolynomialGameCode × ℕ =>
    Encodable.encode (completeMoveList
      (finiteOrder a.1.1.length ((Encodable.decode (α := List Bool) a.2).getD []))
        a.1.2.1 a.1.2.2)) moveListPost_primrec.to_comp

theorem polynomialMoveLists_le_LPOStar : WeihrauchLE PolynomialMoveLists LPOStar := by
  refine ⟨{
    pre := comparisonBatch, post := moveListPost
    pre_computable := comparisonBatch_computable
    post_computable := moveListPost_computable
    valid := fun p _ => (LPOStar.domain_iff _).mpr (comparisonBatch_binary p)
    correct := fun _ hp answer ha => moveListPost_correct hp answer ha }⟩

end FactorGraphDebate.Effective
