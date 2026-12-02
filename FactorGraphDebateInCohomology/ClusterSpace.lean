module

public import FactorGraphDebateInCohomology.RelativeCohomology
public import FactorGraphDebateInCohomology.BitAlgebra
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Combinatorics.SetFamily.FourFunctions

/-!
# The finite cluster space and its log-supermodular multiplicity
-/

@[expose] public section

namespace FactorGraphDebate.Graph

variable {V E : Type*} (K : Graph V E)

/-- Binary assignments constant on every selected edge. -/
def clusterSpace (A : Finset E) : Submodule Bit (V → Bit) where
  carrier := {s | ∀ e ∈ A, s (K.src e) = s (K.dst e)}
  zero_mem' := by simp
  add_mem' := by intro s t hs ht e he; simp only [Pi.add_apply, hs e he, ht e he]
  smul_mem' := by intro a s hs e he; simp only [Pi.smul_apply, hs e he]

@[simp] theorem mem_clusterSpace (A : Finset E) (s : V → Bit) :
    s ∈ K.clusterSpace A ↔ ∀ e ∈ A, s (K.src e) = s (K.dst e) := Iff.rfl

@[simp] theorem clusterSpace_union [DecidableEq E] (A B : Finset E) :
    K.clusterSpace (A ∪ B) = K.clusterSpace A ⊓ K.clusterSpace B := by
  ext s
  simp only [mem_clusterSpace, Submodule.mem_inf, Finset.mem_union]
  simp only [or_imp, forall_and]

theorem clusterSpace_antitone {A B : Finset E} (h : A ⊆ B) :
    K.clusterSpace B ≤ K.clusterSpace A := fun _ hs e he => hs e (h he)

theorem clusterSpace_sup_le_inter [DecidableEq E] (A B : Finset E) :
    K.clusterSpace A ⊔ K.clusterSpace B ≤ K.clusterSpace (A ∩ B) := by
  apply sup_le
  · exact K.clusterSpace_antitone Finset.inter_subset_left
  · exact K.clusterSpace_antitone Finset.inter_subset_right

variable [Fintype V]

noncomputable def clusterMultiplicity (A : Finset E) : ℝ :=
  (2 : ℝ) ^ Module.finrank Bit (K.clusterSpace A)

theorem clusterMultiplicity_pos (A : Finset E) : 0 < K.clusterMultiplicity A := by
  unfold clusterMultiplicity
  positivity

/-- The counting factor in the random-cluster representation is log-supermodular. -/
theorem clusterMultiplicity_logSupermodular [DecidableEq E] (A B : Finset E) :
    K.clusterMultiplicity A * K.clusterMultiplicity B ≤
      K.clusterMultiplicity (A ∩ B) * K.clusterMultiplicity (A ∪ B) := by
  have hd := Submodule.finrank_sup_add_finrank_inf_eq (K.clusterSpace A) (K.clusterSpace B)
  have hi := Submodule.finrank_mono (K.clusterSpace_sup_le_inter A B)
  unfold clusterMultiplicity
  rw [← pow_add, ← pow_add]
  apply pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
  rw [K.clusterSpace_union]
  omega

variable [Fintype E]

noncomputable def clusterWeight (v : E → ℝ) (A : Finset E) : ℝ :=
  K.clusterMultiplicity A * ∏ e ∈ A, v e

theorem clusterWeight_nonneg (v : E → ℝ) (hv : ∀ e, 0 ≤ v e) (A : Finset E) :
    0 ≤ K.clusterWeight v A :=
  mul_nonneg (K.clusterMultiplicity_pos A).le (Finset.prod_nonneg fun e _ => hv e)

open Classical in
theorem clusterWeight_logSupermodular (v : E → ℝ) (hv : ∀ e, 0 ≤ v e) (A B : Finset E) :
    K.clusterWeight v A * K.clusterWeight v B ≤
      K.clusterWeight v (A ∩ B) * K.clusterWeight v (A ∪ B) := by
  classical
  have hp : 0 ≤ (∏ e ∈ A, v e) * ∏ e ∈ B, v e :=
    mul_nonneg (Finset.prod_nonneg fun e _ => hv e) (Finset.prod_nonneg fun e _ => hv e)
  have hm := mul_le_mul_of_nonneg_right (K.clusterMultiplicity_logSupermodular A B) hp
  have hprod : (∏ e ∈ A, v e) * (∏ e ∈ B, v e) =
      (∏ e ∈ A ∩ B, v e) * ∏ e ∈ A ∪ B, v e := by
    rw [← Finset.prod_union_inter]
    exact mul_comm _ _
  unfold clusterWeight
  calc
    _ = (K.clusterMultiplicity A * K.clusterMultiplicity B) *
        ((∏ e ∈ A, v e) * ∏ e ∈ B, v e) := by ring
    _ ≤ (K.clusterMultiplicity (A ∩ B) * K.clusterMultiplicity (A ∪ B)) *
        ((∏ e ∈ A, v e) * ∏ e ∈ B, v e) := hm
    _ = _ := by rw [hprod]; ring

/-- Finite FKG association for the graph's random-cluster measure. -/
theorem cluster_fkg (v : E → ℝ) (hv : ∀ e, 0 ≤ v e) (f g : Finset E → ℝ)
    (hf0 : ∀ A, 0 ≤ f A) (hg0 : ∀ A, 0 ≤ g A) (hf : Monotone f) (hg : Monotone g) :
    (∑ A, K.clusterWeight v A * f A) * (∑ A, K.clusterWeight v A * g A) ≤
      (∑ A, K.clusterWeight v A) * ∑ A, K.clusterWeight v A * (f A * g A) := by
  classical
  exact fkg f g (K.clusterWeight v) (K.clusterWeight_nonneg v hv) hf0 hg0 hf hg
    (K.clusterWeight_logSupermodular v hv)

end FactorGraphDebate.Graph
