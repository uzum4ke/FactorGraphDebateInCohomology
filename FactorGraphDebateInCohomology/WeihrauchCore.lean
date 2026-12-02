module

public import FactorGraphDebateInCohomology.OraclePrograms

/-! # Weihrauch reductions for problems with finite discrete answers

Inputs are names in Baire space. A reduction uses one oracle call,
with uniform computable preprocessing and postprocessing. Natural-number
outputs encode arbitrary finite lists, so this covers the move-list problem.
-/

@[expose] public section

namespace FactorGraphDebate.Effective

theorem OraclePartrec.substitute {A B} [Primcodable A] [Primcodable B]
    {τ : Baire → Baire} (hτ : OracleComputable τ) {f : Baire → A → Part B}
    (hf : OraclePartrec f) : OraclePartrec (fun p a => f (τ p) a) := by
  induction hf with
  | pure f hf => exact .pure f hf
  | query => exact hτ
  | compose _ _ ihf ihg => exact .compose ihf ihg
  | pair _ _ ihf ihg => exact .pair ihf ihg
  | bind _ _ ihf ihg => exact .bind ihf ihg
  | natRec _ _ ihf ihg => exact .natRec ihf ihg
  | listRec _ _ ihf ihg => exact .listRec ihf ihg
  | search _ ih => exact .search ih

theorem OracleComputable.substitute {A B} [Primcodable A] [Primcodable B]
    {τ : Baire → Baire} (hτ : OracleComputable τ) {f : Baire → A → B}
    (hf : OracleComputable f) : OracleComputable (fun p a => f (τ p) a) :=
  OraclePartrec.substitute hτ hf

abbrev DiscreteProblem := Baire → ℕ → Prop

def DiscreteProblem.domain (P : DiscreteProblem) (p : Baire) : Prop := ∃ a, P p a

structure WeihrauchReduction (P Q : DiscreteProblem) where
  pre : Baire → Baire
  post : Baire → ℕ → ℕ
  pre_computable : OracleComputable pre
  post_computable : OracleComputable post
  valid : ∀ p, P.domain p → Q.domain (pre p)
  correct : ∀ p, P.domain p → ∀ a, Q (pre p) a → P p (post p a)

def WeihrauchLE (P Q : DiscreteProblem) : Prop := Nonempty (WeihrauchReduction P Q)

def WeihrauchEquiv (P Q : DiscreteProblem) : Prop := WeihrauchLE P Q ∧ WeihrauchLE Q P

end FactorGraphDebate.Effective
