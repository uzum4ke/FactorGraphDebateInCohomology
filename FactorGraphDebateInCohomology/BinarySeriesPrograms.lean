module

public import FactorGraphDebateInCohomology.BinarySeries
public import FactorGraphDebateInCohomology.LPOStar

/-! # Uniform finite-query Cauchy names for the lower-bound encoding -/

@[expose] public section

namespace FactorGraphDebate.Effective

def batchBit (p : Baire) (i n : ℕ) : Bool := decide (p (Nat.pair i n + 1) ≠ 0)

noncomputable def encodedParameter (p : Baire) (i : ℕ) : ℝ :=
  1 + binaryReal (batchBit p i)

def encodedApproximation (p : Baire) (i n : ℕ) : RawQ :=
  (RawQ.nat 1).add (binaryApproximation (batchBit p i) n)

theorem encodedParameter_pos (p : Baire) (i : ℕ) : 0 < encodedParameter p i := by
  have h := binaryReal_nonneg (batchBit p i)
  unfold encodedParameter
  linarith

theorem encodedParameter_ge_one (p : Baire) (i : ℕ) : 1 ≤ encodedParameter p i := by
  exact le_add_of_nonneg_right (binaryReal_nonneg _)

theorem encodedParameter_eq_one_iff (p : Baire) (i : ℕ) :
    encodedParameter p i = 1 ↔ ∀ n, p (Nat.pair i n + 1) = 0 := by
  rw [encodedParameter, add_eq_left, binaryReal_zero_iff]
  simp only [batchBit, decide_eq_false_iff_not, not_not]

theorem encodedApproximation_names (p : Baire) (i : ℕ) :
    Names (encodedApproximation p i) (encodedParameter p i) := by
  intro n
  have h := binaryApproximation_names (batchBit p i) n
  simpa only [encodedApproximation, encodedParameter, RawQ.real_add, RawQ.real_nat,
    Nat.cast_one, add_sub_add_left_eq_sub] using h

theorem batchBit_computable : OracleComputable
    (fun p (a : ℕ × ℕ) => batchBit p a.1 a.2) := by
  have hi : Primrec (fun a : ℕ × ℕ => Nat.pair a.1 a.2 + 1) :=
    Primrec.succ.comp Primrec₂.natPair
  exact (OracleComputable.query.precomp (g := fun a : ℕ × ℕ => Nat.pair a.1 a.2 + 1)
    hi.to_comp).map (PrimrecPred.not (Primrec.eq.comp Primrec.id (Primrec.const 0))).decide.to_comp

theorem binaryApproximation_computable : OracleComputable
    (fun p (a : ℕ × ℕ) => binaryApproximation (batchBit p a.1) a.2) := by
  have hb : OracleComputable (fun p (a : (ℕ × ℕ) × RawQ) => batchBit p a.1.1 a.1.2) :=
    batchBit_computable.precomp (g := fun a : (ℕ × ℕ) × RawQ => a.1) Primrec.fst.to_comp
  have hq : OracleComputable (fun _ (a : (ℕ × ℕ) × RawQ) => (a.2, RawQ.dyadic (a.1.2 + 1))) :=
    OracleComputable.prim (Primrec.snd.pair
      (RawQ.primrec_dyadic.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))))
  have hstep : OracleComputable (fun p (a : (ℕ × ℕ) × RawQ) =>
      bif batchBit p a.1.1 a.1.2 then a.2.add (RawQ.dyadic (a.1.2 + 1)) else a.2) := by
    have hpure : Primrec (fun a : Bool × (RawQ × RawQ) =>
        bif a.1 then a.2.1.add a.2.2 else a.2.1) :=
      Primrec.cond Primrec.fst (RawQ.primrec_add.comp
        (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
        (Primrec.fst.comp Primrec.snd)
    exact (hb.pair hq).map hpure.to_comp
  have hfold := OracleComputable.listRec
    (OracleComputable.prim (Primrec.const (RawQ.nat 0))) hstep
  exact hfold.precomp (g := fun a : ℕ × ℕ => (a.1, List.range a.2))
    (Primrec.fst.pair (Primrec.list_range.comp Primrec.snd)).to_comp

theorem encodedApproximation_computable : OracleComputable
    (fun p (a : ℕ × ℕ) => encodedApproximation p a.1 a.2) :=
  binaryApproximation_computable.map
    (RawQ.primrec_add.comp (Primrec.const (RawQ.nat 1)) Primrec.id).to_comp

end FactorGraphDebate.Effective
