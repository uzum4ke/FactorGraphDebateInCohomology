module

public import FactorGraphDebateInCohomology.EffectivePrimitives

/-! # Primitive recursive operations on the finite data used by game codes -/

@[expose] public section

namespace FactorGraphDebate.Effective

section

variable {A B : Type} [Primcodable A] [Primcodable B]

@[fun_prop] theorem primrec_nat_mod {f g : A → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => f a % g a) := Primrec.nat_mod.comp hf hg
@[fun_prop] theorem primrec_nat_div {f g : A → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => f a / g a) := Primrec.nat_div.comp hf hg
@[fun_prop] theorem primrec_list_headD {f : A → List B} {d : A → B}
    (hf : Primrec f) (hd : Primrec d) : Primrec (fun a => (f a).headD (d a)) := by
  apply (Primrec.option_getD.comp (Primrec.list_head?.comp hf) hd).of_eq
  intro a
  cases f a <;> rfl
@[fun_prop] theorem primrec_list_tail {f : A → List B} (hf : Primrec f) :
    Primrec (fun a => (f a).tail) := Primrec.list_tail.comp hf
@[fun_prop] theorem primrec_list_length {f : A → List B} (hf : Primrec f) :
    Primrec (fun a => (f a).length) := Primrec.list_length.comp hf
@[fun_prop] theorem primrec_list_cons {f : A → B} {g : A → List B}
    (hf : Primrec f) (hg : Primrec g) : Primrec (fun a => f a :: g a) :=
  Primrec.list_cons.comp hf hg
@[fun_prop] theorem primrec_list_append {f g : A → List B} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => f a ++ g a) := Primrec.list_append.comp hf hg
@[fun_prop] theorem primrec_list_range {f : A → ℕ} (hf : Primrec f) :
    Primrec (fun a => List.range (f a)) := Primrec.list_range.comp hf
@[fun_prop] theorem primrec_list_getD {f : A → List B} {i : A → ℕ} {d : A → B}
    (hf : Primrec f) (hi : Primrec i) (hd : Primrec d) :
    Primrec (fun a => (f a)[i a]?.getD (d a)) :=
  Primrec.option_getD.comp (Primrec.list_getElem?.comp hf hi) hd
@[fun_prop] theorem primrec_bool_not {f : A → Bool} (hf : Primrec f) :
    Primrec (fun a => !(f a)) := Primrec.not.comp hf

end

def finiteOrder (n : ℕ) (table : List Bool) (i j : ℕ) : Bool :=
  table[(i % n) * n + j % n]?.getD true

theorem finiteOrder_primrec : Primrec (fun a : (ℕ × List Bool) × (ℕ × ℕ) =>
    finiteOrder a.1.1 a.1.2 a.2.1 a.2.2) := by unfold finiteOrder; fun_prop

theorem primrec_filter {A B : Type} [Primcodable A] [Primcodable B]
    {f : A → List B} {p : A → B → Bool} (hf : Primrec f)
    (hp : Primrec₂ p) : Primrec (fun a => (f a).filter (p a)) := by
  have hg : Primrec₂ (fun a b => bif p a b then some b else none) := by
    change Primrec (fun q : A × B => bif p q.1 q.2 then some q.2 else none)
    exact Primrec.cond hp (Primrec.option_some_iff.mpr Primrec.snd) (Primrec.const none)
  have hh := Primrec.listFilterMap (g := fun a b => bif p a b then some b else none) hf hg
  exact hh.of_eq (fun a => by
    rw [← List.filterMap_eq_filter]
    congr 1
    funext b
    cases hp : p a b <;> simp [hp, Option.guard])

end FactorGraphDebate.Effective
