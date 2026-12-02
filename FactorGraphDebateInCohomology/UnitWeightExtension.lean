module

public import FactorGraphDebateInCohomology.ActivePathReduction
public import FactorGraphDebateInCohomology.RationalOnPositive

/-! # Extending active comparison coordinates by unit weights -/

@[expose] public section

namespace FactorGraphDebate

noncomputable def extendByOne {E : Type*} (p : E → Prop) (z : {e // p e} → ℝ)
    (e : E) : ℝ := by
  classical
  exact if h : p e then z ⟨e, h⟩ else 1

theorem extendByOne_active {E : Type*} (p : E → Prop) (z : {e // p e} → ℝ)
    (e : E) (he : p e) : extendByOne p z e = z ⟨e, he⟩ := dif_pos he

theorem extendByOne_inactive {E : Type*} (p : E → Prop) (z : {e // p e} → ℝ)
    (e : E) (he : ¬p e) : extendByOne p z e = 1 := dif_neg he

theorem extendByOne_pos {E : Type*} (p : E → Prop) (z : {e // p e} → ℝ)
    (hz : ∀ e, 0 < z e) (e : E) : 0 < extendByOne p z e := by
  classical
  by_cases he : p e
  · rw [extendByOne_active p z e he]; exact hz _
  · rw [extendByOne_inactive p z e he]; exact zero_lt_one

theorem extendByOne_rational {E : Type*} (p : E → Prop) (z : ℝ → {e // p e} → ℝ)
    (hz : ∀ e, IsRationalOnPositive (fun R => z R e)) (e : E) :
    IsRationalOnPositive (fun R => extendByOne p (z R) e) := by
  classical
  by_cases he : p e
  · simpa only [extendByOne_active p _ e he] using hz ⟨e, he⟩
  · simpa only [extendByOne_inactive p _ e he, Rat.cast_one] using
      IsRationalOnPositive.const 1

namespace Graph

variable {V E : Type*} [Fintype V] [Fintype E] (K : Graph V E)

open Classical in
theorem pinOdds_extendByOne (p : E → Prop) (z : {e // p e} → ℝ) (g t : V) :
    K.pinOdds (extendByOne p z) g t = (K.restrictEdges p).pinOdds z g t := by
  classical
  have hn : neutralize p (extendByOne p z) = extendByOne p z := by
    funext e
    by_cases he : p e
    · rw [neutralize, ite_eq_left he]
    · rw [neutralize, ite_eq_right he, extendByOne_inactive p z e he]
  have heq : (fun e : {e // p e} => extendByOne p z e.val) = z := by
    funext e
    exact extendByOne_active p z e.val e.property
  rw [← hn, K.pinOdds_neutralize]
  exact congrArg (fun w => (K.restrictEdges p).pinOdds w g t) heq

end Graph
end FactorGraphDebate
