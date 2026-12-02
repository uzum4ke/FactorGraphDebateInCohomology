module

public import FactorGraphDebateInCohomology.LowerMoveEncoding
public import FactorGraphDebateInCohomology.FiniteRankAlgorithms

/-! # Uniform computable lower reduction from a finite batch of LPO tests -/

@[expose] public section

namespace FactorGraphDebate.Effective

theorem lowerGame_primrec : Primrec lowerGame := by
  have hp : Primrec (fun k : ℕ => (List.range k).map (fun j =>
      (([[j]], [[]]) : PayoffCode))) := by
    apply Primrec.list_map (g := fun (_k : ℕ) j => (([[j]], [[]]) : PayoffCode))
      Primrec.list_range
    apply Primrec₂.mk
    fun_prop
  have hg : Primrec (fun k : ℕ => (List.range (k + 1)).map (fun j => [(0, j)])) := by
    apply Primrec.list_map (g := fun (_k : ℕ) j => [(0, j)])
      (Primrec.list_range.comp Primrec.succ)
    apply Primrec₂.mk
    fun_prop
  exact (Primrec.list_cons.comp (Primrec.const defaultPayoff) hp).pair
    ((Primrec.const false).pair hg)

theorem lowerInstance_computable : OracleComputable lowerInstance := by
  have hh := (OracleComputable.query.precomp (g := fun _ : Unit => 0)
    (Primrec.const 0).to_comp).map (Primrec.encode.comp lowerGame_primrec).to_comp
  have hd := encodedApproximation_computable.map Primrec.encode.to_comp
  exact packedInput_computable hh hd

theorem bool_eq_of_true_iff (b c : Bool) (h : b = true ↔ c = true) : b = c := by
  cases b <;> cases c <;> simp_all

theorem listMem_primrec : Primrec (fun a : ℕ × List ℕ => decide (a.1 ∈ a.2)) := by
  have hh := Primrec.list_any (p := fun (a : ℕ × List ℕ) j => decide (a.1 = j))
    Primrec.snd (Primrec.eq.decide.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  exact hh.of_eq (fun a => by
    apply bool_eq_of_true_iff
    simp)

theorem lowerPost_primrec : Primrec (fun a : ℕ × ℕ =>
    Encodable.encode ((List.range a.1).map (fun j =>
      decide (j + 1 ∈ (Encodable.decode (α := List ℕ) a.2).getD [])))) := by
  apply Primrec.encode.comp
  apply Primrec.list_map
    (g := fun (a : ℕ × ℕ) j =>
      decide (j + 1 ∈ (Encodable.decode (α := List ℕ) a.2).getD []))
    (Primrec.list_range.comp Primrec.fst)
  apply Primrec₂.mk
  have ha : Primrec (fun p : (ℕ × ℕ) × ℕ =>
      (p.2 + 1, (Encodable.decode (α := List ℕ) p.1.2).getD [])) := by
    apply Primrec.pair
    · exact Primrec.succ.comp Primrec.snd
    · exact Primrec.option_getD.comp
        (Primrec.decode.comp (Primrec.snd.comp Primrec.fst)) (Primrec.const [])
  exact Primrec.comp listMem_primrec ha

theorem lowerPost_computable : OracleComputable lowerPost := by
  have hh : OracleComputable (fun p (_ : ℕ) => p 0) :=
    OracleComputable.query.precomp (g := fun _ : ℕ => 0) (Primrec.const 0).to_comp
  exact (hh.pair (OracleComputable.prim Primrec.id)).map lowerPost_primrec.to_comp

theorem LPOStar_le_polynomialMoveLists : WeihrauchLE LPOStar PolynomialMoveLists := by
  refine ⟨{
    pre := lowerInstance, post := lowerPost
    pre_computable := lowerInstance_computable
    post_computable := lowerPost_computable
    valid := fun p _ => lowerInstance_domain p
    correct := fun p hp answer ha => lowerPost_correct ((LPOStar.domain_iff p).mp hp) answer ha }⟩

end FactorGraphDebate.Effective
