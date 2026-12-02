module

public import FactorGraphDebateInCohomology.Restriction

/-!
# The relative-class law commutes with graph restriction

Normalized group-algebra factors make a forgotten edge contribute exactly one.
Taking a coefficient then gives the pushforward identity for class masses.
-/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E W F : Type*} [Fintype V] [Fintype E] [Fintype W] [Fintype F]
  (K : Graph V E) (L : Graph W F)

noncomputable def lawFactor (z : E → ℝ) (D : Finset V) (e : E) :
    AddMonoidAlgebra ℝ (K.H1 (A := Bit) D) := by
  classical
  exact AddMonoidAlgebra.single 0 (1 / (1 + z e)) *
    (1 + AddMonoidAlgebra.single (K.classOf D (Pi.single e 1)) (z e))

noncomputable def lawPolynomial (z : E → ℝ) (D : Finset V) :
    AddMonoidAlgebra ℝ (K.H1 (A := Bit) D) := ∏ e, K.lawFactor z D e

lemma lawPolynomial_eq (z : E → ℝ) (D : Finset V) :
    K.lawPolynomial z D = AddMonoidAlgebra.single 0 ((∏ e, (1 + z e))⁻¹) * K.enumerator z D := by
  classical
  simp only [lawPolynomial, lawFactor, Finset.prod_mul_distrib,
    AddMonoidAlgebra.prod_single, Finset.sum_const_zero,
    one_div, Finset.prod_inv_distrib, K.enumerator_eq_product]

lemma lawPolynomial_coeff (z : E → ℝ) (D : Finset V) (γ : K.H1 (A := Bit) D) :
    (K.lawPolynomial z D).coeff γ = K.classProbability z D γ := by
  rw [K.lawPolynomial_eq, AddMonoidAlgebra.coeff_single_zero_mul, K.enumerator_coeff]
  simp only [classProbability, div_eq_mul_inv, mul_comm]

/-- Every relative class has positive mass when all comparisons are positive. -/
theorem classMass_pos (z : E → ℝ) (hz : ∀ e, 0 < z e) (D : Finset V)
    (γ : K.H1 (A := Bit) D) : 0 < K.classMass z D γ := by
  classical
  obtain ⟨c, hc⟩ := QuotientAddGroup.mk'_surjective (K.relativeCoboundary (A := Bit) D).range γ
  change K.classOf D c = γ at hc
  unfold classMass
  apply Finset.sum_pos'
  · intro c _
    split_ifs
    · exact (K.edgeWeight_pos z hz c).le
    · exact le_refl 0
  · exact ⟨c, Finset.mem_univ _, by simpa [hc] using K.edgeWeight_pos z hz c⟩

theorem classProbability_pos (z : E → ℝ) (hz : ∀ e, 0 < z e) (D : Finset V)
    (γ : K.H1 (A := Bit) D) : 0 < K.classProbability z D γ :=
  div_pos (K.classMass_pos z hz D γ) (Finset.prod_pos fun e _ => by linarith [hz e])

/-- A real indicator with a fixed classical decision procedure. -/
noncomputable def eventTerm (p : Prop) (a : ℝ) : ℝ :=
  @ite ℝ p (Classical.propDecidable p) a 0

/-- Finite summation with a fixed enumeration of the relative-class space. -/
noncomputable def classSum (D : Finset V) (a : K.H1 (A := Bit) D → ℝ) : ℝ := by
  let : Fintype (K.H1 (A := Bit) D) := Fintype.ofFinite _
  exact ∑ γ, a γ

lemma classSum_probability (z : E → ℝ) (hz : ∀ e, 0 < z e) (D : Finset V) :
    K.classSum D (K.classProbability z D) = 1 := by
  unfold classSum
  exact K.sum_classProbability z hz D

namespace Inclusion

variable {K L} (f : Inclusion K L)

private lemma restrict_indicator [DecidableEq E] [DecidableEq F]
    (hf : Function.Injective f.edge) (e : E) :
    (Pi.single (f.edge e) (1 : Bit)) ∘ f.edge = Pi.single e 1 := by
  classical
  funext d
  by_cases h : e = d
  · subst d; simp
  · have h' : f.edge e ≠ f.edge d := fun he => h (hf he)
    simp [Pi.single_apply, h, h']

private lemma restrict_indicator_missing [DecidableEq F] (e : F) (he : e ∉ Set.range f.edge) :
    (Pi.single e (1 : Bit)) ∘ f.edge = 0 := by
  classical
  funext d
  have h : e ≠ f.edge d := fun h => he ⟨d, h.symm⟩
  simp [Pi.single_apply, h]

/-- The normalized enumerator is preserved by forgetting comparison edges. -/
theorem map_lawPolynomial (hf : Function.Injective f.edge)
    (D : Finset V) (B : Finset W) (hD : ∀ v ∈ D, f.vertex v ∈ B)
    (z : E → ℝ) (w : F → ℝ) (hw : ∀ e, 0 < w e)
    (hz : ∀ e, w (f.edge e) = z e) :
    AddMonoidAlgebra.mapDomain (f.restriction (A := Bit) D B hD)
      (L.lawPolynomial w B) = K.lawPolynomial z D := by
  classical
  let R := AddMonoidAlgebra.mapDomainRingHom ℝ (f.restriction (A := Bit) D B hD)
  change R (L.lawPolynomial w B) = K.lawPolynomial z D
  unfold lawPolynomial
  rw [map_prod]
  apply (Fintype.prod_of_injective f.edge hf
    (fun e => K.lawFactor z D e) (fun e => R (L.lawFactor w B e)) ?_ ?_).symm
  · intro e he
    have hzero : f.restriction (A := Bit) D B hD (L.classOf B (Pi.single e 1)) = 0 := by
      rw [f.restriction_classOf, f.restrict_indicator_missing e he, map_zero]
    have hn : 1 + w e ≠ 0 := by linarith [hw e]
    simp only [R, lawFactor, map_mul, map_add, map_one,
      AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single,
      map_zero, hzero]
    rw [AddMonoidAlgebra.one_def, ← AddMonoidAlgebra.single_add,
      AddMonoidAlgebra.single_mul_single]
    simp [hn, AddMonoidAlgebra.one_def]
  · intro e
    have hi : f.restriction (A := Bit) D B hD (L.classOf B (Pi.single (f.edge e) 1)) =
        K.classOf D (Pi.single e 1) := by
      rw [f.restriction_classOf, f.restrict_indicator hf e]
    simp only [R, lawFactor, map_mul, map_add, map_one,
      AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single,
      map_zero, hi, hz]

open Classical in
/-- The relative-class laws form a compatible family (`prop:restriction`). -/
theorem classProbability_pushforward (hf : Function.Injective f.edge)
    (D : Finset V) (B : Finset W) (hD : ∀ v ∈ D, f.vertex v ∈ B)
    (z : E → ℝ) (w : F → ℝ) (hw : ∀ e, 0 < w e)
    (hz : ∀ e, w (f.edge e) = z e) (γ : K.H1 (A := Bit) D) :
    L.classSum B (fun ν => eventTerm (f.restriction D B hD ν = γ)
      (L.classProbability w B ν)) = K.classProbability z D γ := by
  classical
  unfold classSum eventTerm
  let : Fintype (L.H1 (A := Bit) B) := Fintype.ofFinite _
  have h := congrArg (fun x => x.coeff γ) (f.map_lawPolynomial hf D B hD z w hw hz)
  change (Finsupp.mapDomain (f.restriction D B hD) (L.lawPolynomial w B).coeff) γ = _ at h
  rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype] at h
  · rw [lawPolynomial_coeff] at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro ν _
    simp only [Finsupp.single_apply, lawPolynomial_coeff]
    by_cases he : f.restriction D B hD ν = γ <;> simp only [he, ite_true, ite_false]
  · intro ν
    simp

end Inclusion
end FactorGraphDebate.Graph
