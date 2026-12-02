module

public import FactorGraphDebateInCohomology.Game

/-!
# Backward induction depends only on the weak order of terminal payoffs
-/

@[expose] public section

namespace FactorGraphDebate.RevelationGame

variable {V : Type*} [Fintype V] [DecidableEq V] (t : V)

variable {R T : Type*} [LinearOrder R] [LinearOrder T]

private theorem payoff_eq_iff (f : Transcript t → R) (g : Transcript t → T)
    (h : ∀ S U, f S ≤ f U ↔ g S ≤ g U) (S U : Transcript t) :
    f S = f U ↔ g S = g U := by
  constructor
  · intro he
    exact le_antisymm ((h S U).mp he.le) ((h U S).mp he.ge)
  · intro he
    exact le_antisymm ((h S U).mpr he.le) ((h U S).mpr he.ge)

noncomputable def payoffRangeIso (f : Transcript t → R) (g : Transcript t → T)
    (h : ∀ S U, f S ≤ f U ↔ g S ≤ g U) : Set.range f ≃o Set.range g where
  toFun x := ⟨g (Classical.choose x.property), ⟨Classical.choose x.property, rfl⟩⟩
  invFun y := ⟨f (Classical.choose y.property), ⟨Classical.choose y.property, rfl⟩⟩
  left_inv x := by
    apply Subtype.ext
    have he : g (Classical.choose
        (show ∃ a, g a = g (Classical.choose x.property) from ⟨_, rfl⟩)) =
        g (Classical.choose x.property) := Classical.choose_spec
          (show ∃ a, g a = g (Classical.choose x.property) from ⟨_, rfl⟩)
    exact ((payoff_eq_iff t f g h _ _).mpr he).trans (Classical.choose_spec x.property)
  right_inv y := by
    apply Subtype.ext
    have he : f (Classical.choose
        (show ∃ a, f a = f (Classical.choose y.property) from ⟨_, rfl⟩)) =
        f (Classical.choose y.property) := Classical.choose_spec
          (show ∃ a, f a = f (Classical.choose y.property) from ⟨_, rfl⟩)
    exact ((payoff_eq_iff t f g h _ _).mp he).trans (Classical.choose_spec y.property)
  map_rel_iff' := by
    intro x y
    change g (Classical.choose x.property) ≤ g (Classical.choose y.property) ↔ x.val ≤ y.val
    rw [← h, Classical.choose_spec x.property, Classical.choose_spec y.property]

theorem payoffRangeIso_apply (f : Transcript t → R) (g : Transcript t → T)
    (h : ∀ S U, f S ≤ f U ↔ g S ≤ g U) (S : Transcript t) :
    payoffRangeIso t f g h ⟨f S, ⟨S, rfl⟩⟩ = ⟨g S, ⟨S, rfl⟩⟩ := by
  apply Subtype.ext
  change g (Classical.choose (show ∃ a, f a = f S from ⟨S, rfl⟩)) = g S
  exact (payoff_eq_iff t f g h _ S).mp (Classical.choose_spec (show ∃ a, f a = f S from ⟨S, rfl⟩))

/-- All node comparisons, including ties, are fixed by the terminal weak order. -/
theorem value_comparison_iff (f : Transcript t → R) (g : Transcript t → T)
    (h : ∀ S U, f S ≤ f U ↔ g S ≤ g U)
    (n m : ℕ) (turn turn' : Bool) (S U : Transcript t) :
    value t f n turn S ≤ value t f m turn' U ↔
      value t g n turn S ≤ value t g m turn' U := by
  classical
  let f' : Transcript t → Set.range f := fun S => ⟨f S, ⟨S, rfl⟩⟩
  let φ := payoffRangeIso t f g h
  have hφ : φ ∘ f' = (fun S : Transcript t => (⟨g S, ⟨S, rfl⟩⟩ : Set.range g)) := by
    funext S
    exact payoffRangeIso_apply t f g h S
  have hleft (k : ℕ) (b : Bool) (A : Transcript t) :
      (value t f' k b A).val = value t f k b A :=
    (map_value t f' Subtype.val (fun _ _ h => h) k b A).symm
  have hright (k : ℕ) (b : Bool) (A : Transcript t) :
      (φ (value t f' k b A)).val = value t g k b A := by
    rw [← map_value t f' φ φ.monotone, hφ]
    exact (map_value t _ Subtype.val (fun _ _ h => h) k b A).symm
  rw [← hleft n turn S, ← hleft m turn' U,
    ← hright n turn S, ← hright m turn' U]
  exact φ.le_iff_le.symm

open Classical in
noncomputable def optimalMoves (f : Transcript t → R) (n : ℕ) (turn : Bool)
    (S : Transcript t) : Finset V :=
  (unused t S).filter (fun v =>
    value t f n (!turn) (reveal t S v) = value t f (n + 1) turn S)

/-- The complete set of optimal moves, including ties, is constant on a weak-order cell. -/
theorem optimalMoves_eq_of_order (f : Transcript t → R) (g : Transcript t → T)
    (h : ∀ S U, f S ≤ f U ↔ g S ≤ g U) (n : ℕ) (turn : Bool) (S : Transcript t) :
    optimalMoves t f n turn S = optimalMoves t g n turn S := by
  classical
  ext v
  simp only [optimalMoves, Finset.mem_filter]
  apply and_congr_right
  intro _
  simp only [le_antisymm_iff]
  exact and_congr (value_comparison_iff t f g h _ _ _ _ _ _)
    (value_comparison_iff t f g h _ _ _ _ _ _)

end FactorGraphDebate.RevelationGame
