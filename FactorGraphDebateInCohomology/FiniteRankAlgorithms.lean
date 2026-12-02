module

public import FactorGraphDebateInCohomology.FiniteRankPrograms
public import FactorGraphDebateInCohomology.EffectiveData

/-! # Primitive recursive evaluation and tie-inclusive selection from a finite order table -/

@[expose] public section

namespace FactorGraphDebate.Effective

attribute [fun_prop] finiteOrder_primrec

section Rules
variable {A B : Type} [Primcodable A] [Primcodable B]
@[fun_prop] theorem primrec_cond {c : A → Bool} {f g : A → B}
    (hc : Primrec c) (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => bif c a then f a else g a) := Primrec.cond hc hf hg
@[fun_prop] theorem primrec_ite_eq {x y : A → ℕ} {f g : A → B}
    (hx : Primrec x) (hy : Primrec y) (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => if x a = y a then f a else g a) :=
  Primrec.ite (Primrec.eq.comp hx hy) hf hg
@[fun_prop] theorem primrec_finiteOrder {n i j : A → ℕ} {table : A → List Bool}
    (hn : Primrec n) (ht : Primrec table) (hi : Primrec i) (hj : Primrec j) :
    Primrec (fun a => finiteOrder (n a) (table a) (i a) (j a)) :=
  finiteOrder_primrec.comp ((hn.pair ht).pair (hi.pair hj))
end Rules

theorem rankStep_primrec : Primrec
    (fun a : (ℕ × List Bool) × (List ℕ × (ℕ × ℕ)) =>
      rankStep (finiteOrder a.1.1 a.1.2) a.2.1 a.2.2) := by
  unfold rankStep
  fun_prop

theorem rankEval_primrec : Primrec
    (fun a : (ℕ × List Bool) × RankProgram => rankEval (finiteOrder a.1.1 a.1.2) a.2) := by
  unfold rankEval
  apply primrec_list_headD
  · apply Primrec.list_foldl
      (h := fun (a : (ℕ × List Bool) × RankProgram) (b : List ℕ × (ℕ × ℕ)) =>
        rankStep (finiteOrder a.1.1 a.1.2) b.1 b.2) Primrec.snd (Primrec.const [])
    apply Primrec₂.mk
    exact rankStep_primrec.comp (show Primrec
      (fun a : ((ℕ × List Bool) × RankProgram) × (List ℕ × (ℕ × ℕ)) =>
        (a.1.1, a.2)) from by fun_prop)
  · exact Primrec.const 0

def optimalRanks (n : ℕ) (table : List Bool) (turn : Bool) (ranks : List ℕ) : List ℕ :=
  (List.range ranks.length).filter (fun j =>
    ranks.all (fun r => bif turn then finiteOrder n table r (ranks[j]?.getD 0)
      else finiteOrder n table (ranks[j]?.getD 0) r))

theorem optimalRanks_primrec : Primrec
    (fun a : (ℕ × List Bool) × (Bool × List ℕ) =>
      optimalRanks a.1.1 a.1.2 a.2.1 a.2.2) := by
  unfold optimalRanks
  apply primrec_filter
  · fun_prop
  · apply Primrec₂.mk
    apply Primrec.list_all (show Primrec
      (fun a : ((ℕ × List Bool) × (Bool × List ℕ)) × ℕ => a.1.2.2) from by fun_prop)
    apply Primrec₂.mk
    fun_prop

theorem completeMoveList_primrec : Primrec
    (fun a : (ℕ × List Bool) × (Bool × List RankProgram) =>
      completeMoveList (finiteOrder a.1.1 a.1.2) a.2.1 a.2.2) := by
  have hr : Primrec
      (fun a : (ℕ × List Bool) × (Bool × List RankProgram) =>
        a.2.2.map (rankEval (finiteOrder a.1.1 a.1.2))) := by
    apply Primrec.list_map (show Primrec
      (fun a : (ℕ × List Bool) × (Bool × List RankProgram) => a.2.2) from by fun_prop)
    apply Primrec₂.mk
    exact rankEval_primrec.comp (show Primrec
      (fun a : ((ℕ × List Bool) × (Bool × List RankProgram)) × RankProgram =>
        (a.1.1, a.2)) from by fun_prop)
  exact optimalRanks_primrec.comp
    ((show Primrec (fun a : (ℕ × List Bool) × (Bool × List RankProgram) => a.1)
      from Primrec.fst).pair
        ((show Primrec (fun a : (ℕ × List Bool) × (Bool × List RankProgram) => a.2.1)
          from by fun_prop).pair hr))

end FactorGraphDebate.Effective
