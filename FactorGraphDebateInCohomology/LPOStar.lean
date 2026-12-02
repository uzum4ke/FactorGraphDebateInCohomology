module

public import FactorGraphDebateInCohomology.WeihrauchCore
public import FactorGraphDebateInCohomology.EffectiveData

/-! # Finite parallelization of LPO, with explicit discrete input and output coding -/

@[expose] public section

namespace FactorGraphDebate.Effective

def bitNat (b : Bool) : ℕ := bif b then 1 else 0

def packedInput (header : ℕ) (data : ℕ × ℕ → ℕ) (n : ℕ) : ℕ :=
  if n = 0 then header else data (Nat.unpair (n - 1))

@[simp] theorem packedInput_zero (header : ℕ) (data : ℕ × ℕ → ℕ) :
    packedInput header data 0 = header := by simp [packedInput]

@[simp] theorem packedInput_data (header : ℕ) (data : ℕ × ℕ → ℕ) (i n : ℕ) :
    packedInput header data (Nat.pair i n + 1) = data (i, n) := by simp [packedInput]

theorem packedInput_computable {header : Baire → ℕ} {data : Baire → ℕ × ℕ → ℕ}
    (hh : OracleComputable (fun p (_ : Unit) => header p)) (hd : OracleComputable data) :
    OracleComputable (fun p n => packedInput (header p) (data p) n) := by
  have hh' := hh.precomp (g := fun _ : ℕ => ()) (Primrec.const ()).to_comp
  have hd' := hd.precomp (g := fun n : ℕ => Nat.unpair (n - 1))
    ((Primrec.unpair.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 1))).to_comp)
  have hpure : Primrec (fun a : ℕ × ℕ × ℕ => if a.1 = 0 then a.2.1 else a.2.2) :=
    Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0))
      (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact ((OracleComputable.prim Primrec.id).pair (hh'.pair hd')).map hpure.to_comp

def BinaryBatch (p : Baire) : Prop := ∀ j < p 0, ∀ n, p (Nat.pair j n + 1) ≤ 1

def ZeroBatchAnswer (p : Baire) (answers : List Bool) : Prop :=
  answers.length = p 0 ∧ ∀ j < p 0,
    answers[j]?.getD false = true ↔ ∀ n, p (Nat.pair j n + 1) = 0

def LPOStar : DiscreteProblem := fun p r =>
  BinaryBatch p ∧ ∃ answers : List Bool,
    Encodable.decode r = some answers ∧ ZeroBatchAnswer p answers

theorem LPOStar.domain_iff (p : Baire) : LPOStar.domain p ↔ BinaryBatch p := by
  classical
  constructor
  · rintro ⟨r, h, _⟩
    exact h
  · intro hp
    let answers := (List.range (p 0)).map (fun j => decide (∀ n, p (Nat.pair j n + 1) = 0))
    refine ⟨Encodable.encode answers, hp, answers, Encodable.encodek _, ?_, ?_⟩
    · simp [answers]
    · intro j hj
      simp [answers, List.getElem?_range hj, hj]

theorem LPOStar.answer {p : Baire} {r : ℕ} (h : LPOStar p r) :
    ZeroBatchAnswer p ((Encodable.decode (α := List Bool) r).getD []) := by
  obtain ⟨_, answers, hdecode, hspec⟩ := h
  simpa only [hdecode, Option.getD_some] using hspec

theorem packedBatch_binary (k : ℕ) (a : ℕ × ℕ → Bool) :
    BinaryBatch (packedInput k (fun q => bitNat (a q))) := by
  intro j hj n
  rw [packedInput_data]
  cases a (j, n) <;> decide

end FactorGraphDebate.Effective
