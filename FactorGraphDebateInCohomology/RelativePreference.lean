module

public import FactorGraphDebateInCohomology.Restriction
public import FactorGraphDebateInCohomology.BitAlgebra

/-!
# Absolute and relative preference classes at two pins
-/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E : Type*} (K : Graph V E)

noncomputable def twoBoundary (_K : Graph V E) (g t : V) : Finset V := by
  classical
  exact {g, t}

noncomputable def boundaryBit (g t : V) (i : Bit) (v : K.twoBoundary g t) : Bit := by
  classical
  exact if v.val = t then i else 0

noncomputable def preferenceLambda (g t : V) : K.H1 (A := Bit) (K.twoBoundary g t) :=
  K.boundaryClass _ (K.boundaryBit g t 1)

def absoluteImage (D : Finset V) : K.H1 (A := Bit) D →+ K.H1 (A := Bit) ∅ :=
  (Inclusion.refl K).restriction ∅ D (by simp)

@[simp] theorem absoluteImage_classOf (D : Finset V) (c : E → Bit) :
    K.absoluteImage D (K.classOf D c) = K.classOf ∅ c := rfl

theorem absolute_class_zero_iff (c : E → Bit) :
    K.classOf ∅ c = 0 ↔ ∃ u : V → Bit, K.coboundary u = c := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := (QuotientAddGroup.eq_zero_iff _).mp h
    exact ⟨u.val, hu⟩
  · rintro ⟨u, rfl⟩
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨⟨u, by simp [relativeCochains]⟩, rfl⟩

theorem boundaryBit_condition (g t : V) (hgt : g ≠ t) (i : Bit) (s : V → Bit) :
    (∀ v : K.twoBoundary g t, s v.val = K.boundaryBit g t i v) ↔ s g = 0 ∧ s t = i := by
  classical
  constructor
  · intro h
    exact ⟨by simpa [boundaryBit, hgt] using h ⟨g, by simp [twoBoundary]⟩,
      by simpa [boundaryBit] using h ⟨t, by simp [twoBoundary]⟩⟩
  · rintro ⟨hg, ht⟩ v
    have hv : v.val = g ∨ v.val = t := by
      simpa only [twoBoundary, Finset.mem_insert, Finset.mem_singleton] using v.property
    rcases hv with hv | hv <;> simp [boundaryBit, hv, hg, ht, hgt]

theorem boundaryBit_zero (g t : V) : K.boundaryClass _ (K.boundaryBit g t 0) = 0 := by
  classical
  have h : K.boundaryExtension (K.twoBoundary g t) (K.boundaryBit g t 0) = 0 := by
    funext v
    simp [boundaryExtension, boundaryBit]
  simp only [boundaryClass, h, map_zero]

theorem relative_preference_iff (g t : V) (hgt : g ≠ t) (α : E → Bit) (i : Bit) :
    K.classOf (K.twoBoundary g t) α = K.boundaryClass _ (K.boundaryBit g t i) ↔
      ∃ u : V → Bit, u g = 0 ∧ u t = i ∧ K.coboundary u = α := by
  rw [← K.nonempty_primitive_iff]
  constructor
  · rintro ⟨u, hu, hd⟩
    have hp := (K.boundaryBit_condition g t hgt i u).mp hu
    exact ⟨u, hp.1, hp.2, hd⟩
  · rintro ⟨u, hg, ht, hd⟩
    exact ⟨u, (K.boundaryBit_condition g t hgt i u).mpr ⟨hg, ht⟩, hd⟩

theorem absoluteImage_boundaryClass (D : Finset V) (b : D → Bit) :
    K.absoluteImage D (K.boundaryClass D b) = 0 := by
  rw [boundaryClass, K.absoluteImage_classOf]
  exact (K.absolute_class_zero_iff _).mpr ⟨_, rfl⟩

/-- The absolute zero class has at most two relative lifts at two pins. -/
theorem absolute_zero_iff_two_lifts (g t : V) (hgt : g ≠ t) (α : E → Bit) :
    K.absoluteImage (K.twoBoundary g t) (K.classOf _ α) = 0 ↔
      K.classOf (K.twoBoundary g t) α = 0 ∨
        K.classOf (K.twoBoundary g t) α = K.preferenceLambda g t := by
  rw [K.absoluteImage_classOf, K.absolute_class_zero_iff]
  constructor
  · rintro ⟨u, hu⟩
    let s : V → Bit := fun v => u v - u g
    have hs : K.coboundary s = α := by
      rw [← hu]
      ext e
      simp [coboundary_apply, s]
    have hp : s g = 0 ∧ s t = u t - u g := ⟨sub_self _, rfl⟩
    have hc := (K.relative_preference_iff g t hgt α (u t - u g)).mpr
      ⟨s, hp.1, hp.2, hs⟩
    rcases bit_eq_zero_or_one (u t - u g) with hz | ho
    · exact Or.inl (by simpa only [hz, K.boundaryBit_zero] using hc)
    · exact Or.inr (by simpa only [ho, preferenceLambda] using hc)
  · intro h
    have hc : K.absoluteImage (K.twoBoundary g t) (K.classOf _ α) = 0 := by
      rcases h with h | h
      · rw [h, map_zero]
      · rw [h, preferenceLambda, K.absoluteImage_boundaryClass]
    exact (K.absolute_class_zero_iff α).mp hc

theorem preferenceLambda_ne_zero (g t : V) (hgt : g ≠ t)
    (hc : K.component g = K.component t) : K.preferenceLambda g t ≠ 0 := by
  intro hz
  have hclass : K.classOf (K.twoBoundary g t) (0 : E → Bit) =
      K.boundaryClass _ (K.boundaryBit g t 1) := by rw [map_zero]; exact hz.symm
  obtain ⟨u, hg, ht, hd⟩ := (K.relative_preference_iff g t hgt 0 1).mp hclass
  have he : u g = u t := K.eq_of_component_eq u (by
    intro e
    have he := congrFun hd e
    exact (sub_eq_zero.mp he).symm) hc
  rw [hg, ht] at he
  exact zero_ne_one he

end FactorGraphDebate.Graph
