module

public import FactorGraphDebateInCohomology.RawRational
public import FactorGraphDebateInCohomology.OraclePrograms

/-! # Effective finite arithmetic and uniform oracle combinators -/

@[expose] public section

attribute [fun_prop] Primrec
attribute [fun_prop] Primrec.id Primrec.const Primrec.comp Primrec.pair
attribute [fun_prop] Primrec.fst Primrec.snd

namespace FactorGraphDebate.Effective

section PrimitiveRules

variable {A : Type} [Primcodable A]

@[fun_prop] theorem primrec_add {f g : A → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => f a + g a) := Primrec.nat_add.comp hf hg
@[fun_prop] theorem primrec_mul {f g : A → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => f a * g a) := Primrec.nat_mul.comp hf hg
@[fun_prop] theorem primrec_sub {f g : A → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => f a - g a) := Primrec.nat_sub.comp hf hg
@[fun_prop] theorem primrec_max {f g : A → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => Max.max (f a) (g a)) := Primrec.nat_max.comp hf hg
@[fun_prop] theorem primrec_min {f g : A → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => Min.min (f a) (g a)) := Primrec.nat_min.comp hf hg
@[fun_prop] theorem primrec_succ {f : A → ℕ} (hf : Primrec f) :
    Primrec (fun a => f a + 1) := Primrec.succ.comp hf

@[fun_prop] theorem primrec_two_pow : Primrec (fun n : ℕ => 2 ^ n) := by
  have h := Primrec.nat_rec₁ 1
    (show Primrec₂ (fun (_ : ℕ) (a : ℕ) => a * 2) from
      Primrec.nat_mul.comp Primrec.snd (Primrec.const 2))
  exact h.of_eq (by intro n; induction n <;> simp_all [pow_succ])

end PrimitiveRules

namespace RawQ

attribute [fun_prop] primrec_denominator primrec_nat primrec_neg

theorem primrec_mul : Primrec₂ mul := by
  change Primrec (fun p : RawQ × RawQ => p.1.mul p.2)
  unfold mul
  fun_prop
theorem primrec_sub : Primrec₂ sub := by
  exact primrec_add.comp Primrec.fst (primrec_neg.comp Primrec.snd)

theorem primrec_le : PrimrecRel le := by
  unfold le
  apply Primrec.nat_le.comp <;> fun_prop

theorem primrec_lt : PrimrecRel lt := by
  unfold lt
  apply Primrec.nat_lt.comp <;> fun_prop

theorem primrec_min : Primrec₂ min := Primrec.ite primrec_le Primrec.fst Primrec.snd
theorem primrec_max : Primrec₂ max := Primrec.ite primrec_le Primrec.snd Primrec.fst
theorem primrec_abs : Primrec abs :=
  Primrec.ite (primrec_le.comp (Primrec.const (nat 0)) Primrec.id) Primrec.id primrec_neg
theorem primrec_dyadic : Primrec dyadic := by unfold dyadic; fun_prop

end RawQ

namespace OracleComputable

theorem pure {A B} [Primcodable A] [Primcodable B] {f : A → B} (hf : Computable f) :
    OracleComputable (fun _ a => f a) := OraclePartrec.pure f hf

theorem prim {A B} [Primcodable A] [Primcodable B] {f : A → B} (hf : Primrec f) :
    OracleComputable (fun _ a => f a) := pure hf.to_comp

theorem query : OracleComputable (fun p n => p n) := OraclePartrec.query

theorem congr {A B} [Primcodable A] [Primcodable B] {f g : Baire → A → B}
    (hf : OracleComputable f) (he : ∀ p a, f p a = g p a) : OracleComputable g :=
  OraclePartrec.congr hf (fun p a => congrArg Part.some (he p a))

theorem comp {A B C} [Primcodable A] [Primcodable B] [Primcodable C]
    {f : Baire → B → C} {g : Baire → A → B}
    (hf : OracleComputable f) (hg : OracleComputable g) :
    OracleComputable (fun p a => f p (g p a)) :=
  (OraclePartrec.compose hf hg).congr (by simp)

theorem pair {A B C} [Primcodable A] [Primcodable B] [Primcodable C]
    {f : Baire → A → B} {g : Baire → A → C}
    (hf : OracleComputable f) (hg : OracleComputable g) :
    OracleComputable (fun p a => (f p a, g p a)) :=
  (OraclePartrec.pair hf hg).congr (by simp [Seq.seq])

theorem map {A B C} [Primcodable A] [Primcodable B] [Primcodable C]
    {f : Baire → A → B} {g : B → C}
    (hf : OracleComputable f) (hg : Computable g) :
    OracleComputable (fun p a => g (f p a)) := (pure hg).comp hf

theorem precomp {A B C} [Primcodable A] [Primcodable B] [Primcodable C]
    {f : Baire → B → C} {g : A → B}
    (hf : OracleComputable f) (hg : Computable g) :
    OracleComputable (fun p a => f p (g a)) := hf.comp (pure hg)

theorem natRec {A B} [Primcodable A] [Primcodable B]
    {f : Baire → A → B} {g : Baire → (A × ℕ) × B → B}
    (hf : OracleComputable f) (hg : OracleComputable g) :
    OracleComputable (fun p (x : A × ℕ) =>
      Nat.rec (motive := fun _ => B) (f p x.1) (fun k b => g p ((x.1, k), b)) x.2) := by
  apply OraclePartrec.congr (OraclePartrec.natRec hf hg)
  intro p x
  dsimp only
  induction x.2 with
  | zero => rfl
  | succ n ih => simp only [Nat.rec_add_one, ih, Part.bind_some]

theorem listRec {A B C} [Primcodable A] [Primcodable B] [Primcodable C]
    {f : Baire → A → C} {g : Baire → (A × B) × C → C}
    (hf : OracleComputable f) (hg : OracleComputable g) :
    OracleComputable (fun p (x : A × List B) =>
      x.2.foldl (fun c b => g p ((x.1, b), c)) (f p x.1)) := by
  apply OraclePartrec.congr (OraclePartrec.listRec hf hg)
  intro p x
  have hh (l : List B) (c : C) : l.foldl
      (fun previous b => previous.bind (fun d => Part.some (g p ((x.1, b), d))))
      (Part.some c) = Part.some (l.foldl (fun d b => g p ((x.1, b), d)) c) := by
    induction l generalizing c with
    | nil => rfl
    | cons b l ih => simpa only [List.foldl_cons, Part.bind_some] using ih _
  exact hh x.2 (f p x.1)

end OracleComputable
end FactorGraphDebate.Effective
