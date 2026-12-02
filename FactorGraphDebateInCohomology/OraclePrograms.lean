module

public import Mathlib.Computability.Partrec
public import Mathlib.Computability.Primrec.List

/-! # Uniform oracle programs

The oracle is a formal parameter of one program. In particular this is
stronger than asserting that, separately for every oracle, some program
computes the required function. All constructors are ordinary effective
operations on primitively encoded data.
-/

@[expose] public section

namespace FactorGraphDebate.Effective

abbrev Baire := ℕ → ℕ

/-- A uniform partial recursive oracle functional, with typed finite data.
The finite recursion constructors are convenience forms of primitive recursion. -/
inductive OraclePartrec : {A B : Type} → [Primcodable A] → [Primcodable B] →
    (Baire → A → Part B) → Prop
  | pure {A B} [Primcodable A] [Primcodable B] (f : A → B) (hf : Computable f) :
      OraclePartrec (fun _ a => Part.some (f a))
  | query : OraclePartrec (fun p n => Part.some (p n))
  | compose {A B C} [Primcodable A] [Primcodable B] [Primcodable C]
      {f : Baire → B → Part C} {g : Baire → A → Part B}
      (hf : OraclePartrec f) (hg : OraclePartrec g) :
      OraclePartrec (fun p a => (g p a).bind (f p))
  | pair {A B C} [Primcodable A] [Primcodable B] [Primcodable C]
      {f : Baire → A → Part B} {g : Baire → A → Part C}
      (hf : OraclePartrec f) (hg : OraclePartrec g) :
      OraclePartrec (fun p a => Prod.mk <$> f p a <*> g p a)
  | bind {A B C} [Primcodable A] [Primcodable B] [Primcodable C]
      {f : Baire → A → Part B} {g : Baire → A × B → Part C}
      (hf : OraclePartrec f) (hg : OraclePartrec g) :
      OraclePartrec (fun p a => (f p a).bind (fun b => g p (a, b)))
  | natRec {A B} [Primcodable A] [Primcodable B]
      {f : Baire → A → Part B} {g : Baire → (A × ℕ) × B → Part B}
      (hf : OraclePartrec f) (hg : OraclePartrec g) :
      OraclePartrec (fun p (x : A × ℕ) => x.2.rec (f p x.1)
        (fun k previous => previous.bind (fun b => g p ((x.1, k), b))))
  | listRec {A B C} [Primcodable A] [Primcodable B] [Primcodable C]
      {f : Baire → A → Part C} {g : Baire → (A × B) × C → Part C}
      (hf : OraclePartrec f) (hg : OraclePartrec g) :
      OraclePartrec (fun p (x : A × List B) => x.2.foldl
        (fun previous b => previous.bind (fun c => g p ((x.1, b), c))) (f p x.1))
  | search {A} [Primcodable A] {f : Baire → A × ℕ → Part Bool}
      (hf : OraclePartrec f) :
      OraclePartrec (fun p a => Nat.rfind (fun n => f p (a, n)))

def OracleComputable {A B : Type} [Primcodable A] [Primcodable B]
    (f : Baire → A → B) : Prop := OraclePartrec (fun p a => Part.some (f p a))

namespace OraclePartrec

theorem congr {A B} [Primcodable A] [Primcodable B] {f g : Baire → A → Part B}
    (hf : OraclePartrec f) (h : ∀ p a, f p a = g p a) : OraclePartrec g := by
  have he : f = g := funext (fun p => funext (h p))
  exact he ▸ hf

theorem comp {A B C} [Primcodable A] [Primcodable B] [Primcodable C]
    {f : Baire → B → Part C} {g : A → B}
    (hf : OraclePartrec f) (hg : Computable g) :
    OraclePartrec (fun p a => f p (g a)) := by
  exact (OraclePartrec.compose hf (OraclePartrec.pure g hg)).congr (by simp)

end OraclePartrec

end FactorGraphDebate.Effective
