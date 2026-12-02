module

public import FactorGraphDebateInCohomology.WeihrauchMoves

/-! # A represented move-list problem restricted to original-table revelation games

A witness supplies finite structural data, positive rational table recipes,
and a table-independent verification of the child-program expansion. The
recipes include direct original-table variables and constant neutral tables.
No real order decisions occur in the finite representation.
-/

@[expose] public section

namespace FactorGraphDebate.Effective

open RevelationGame

theorem payoffCode_pos (c : PayoffCode) (hc : c.1 ≠ [] ∧ c.2 ≠ [])
    (θ : ℕ → ℝ) (hθ : ∀ i, 0 < θ i) : 0 < payoffValue θ c :=
  div_pos (PositivePolynomial.eval_pos c.1 θ hc.1 hθ)
    (PositivePolynomial.eval_pos c.2 θ hc.2 hθ)

structure OriginalGameWitness (G : PolynomialGameCode) where
  V : Type
  E : Type
  [vertices : Fintype V]
  [edges : Fintype E]
  [decEq : DecidableEq V]
  skeleton : FactorModel V E
  recipes : TableIndex V E → PayoffCode
  recipes_valid : ∀ a, (recipes a).1 ≠ [] ∧ (recipes a).2 ≠ []
  remaining : ℕ
  history : skeleton.Transcript
  labels : List V
  labels_nonempty : labels ≠ []
  labels_nodup : labels.Nodup
  labels_correct : ∀ v, v ∈ labels ↔ v ∈ unused skeleton.target history
  remaining_legal : remaining + 1 ≤ (unused skeleton.target history).card
  expansion : ∀ (θ : ℕ → ℝ) (hθ : ∀ i, 0 < θ i),
    G.2.2.map (programValue (leafValue G θ)) = labels.map (fun v =>
      value skeleton.target (skeleton.withTables (fun a => payoffValue θ (recipes a))
        (fun a => payoffCode_pos (recipes a) (recipes_valid a) θ hθ)).transcriptOdds
        remaining (!G.2.1) (reveal skeleton.target history v))

attribute [instance] OriginalGameWitness.vertices OriginalGameWitness.edges OriginalGameWitness.decEq

def OriginalGameCode (G : PolynomialGameCode) : Prop := Nonempty (OriginalGameWitness G)

def OriginalMoveLists : DiscreteProblem :=
  fun p r => PolynomialMoveLists p r ∧ OriginalGameCode (gameCode p)

def variablePayoff (i : ℕ) : PayoffCode := ([[i]], [[]])

@[simp] theorem payoffValue_variable (θ : ℕ → ℝ) (i : ℕ) :
    payoffValue θ (variablePayoff i) = θ i := by simp [payoffValue, variablePayoff, PositivePolynomial.eval]

@[simp] theorem payoffValue_default (θ : ℕ → ℝ) : payoffValue θ defaultPayoff = 1 := by
  simp [payoffValue, defaultPayoff, PositivePolynomial.eval]

private theorem tables_odds_congr {V E : Type} [Fintype V] [Fintype E]
    (M : FactorModel V E) (θ ψ : TableIndex V E → ℝ) (hθ : ∀ a, 0 < θ a)
    (hψ : ∀ a, 0 < ψ a) (he : θ = ψ) (S : M.Transcript) :
    (M.withTables θ hθ).transcriptOdds S = (M.withTables ψ hψ).transcriptOdds S := by
  cases he
  rfl

private theorem odds_transport {V E : Type} [Fintype V] [Fintype E]
    (M A : FactorModel V E) (h : M = A) (S : M.Transcript) :
    M.transcriptOdds S = A.transcriptOdds ⟨S.val, by cases h; exact S.property⟩ := by
  cases h
  rfl

theorem expandedGame_is_original {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (M : FactorModel V E) (ι : TableIndex V E → ℕ) {N : ℕ} (e : M.Transcript ≃ Fin N)
    (n : ℕ) (turn : Bool) (S : M.Transcript) (hn : (unused M.target S).Nonempty)
    (hlegal : n + 1 ≤ (unused M.target S).card) :
    OriginalGameCode (expandedGame M ι e n turn S) := by
  refine ⟨{
    V := V, E := E, skeleton := M
    recipes := fun a => variablePayoff (ι a)
    recipes_valid := fun _ => ⟨by simp [variablePayoff], by simp [variablePayoff]⟩
    remaining := n, history := S, labels := (unused M.target S).toList
    labels_nonempty := by simpa using hn.ne_empty
    labels_nodup := Finset.nodup_toList _
    labels_correct := fun _ => Finset.mem_toList
    remaining_legal := hlegal
    expansion := ?_ }⟩
  intro θ hθ
  have hp : (M.withTables (fun a => payoffValue θ (variablePayoff (ι a)))
      (fun a => payoffCode_pos _ ⟨by simp [variablePayoff], by simp [variablePayoff]⟩ θ hθ)).transcriptOdds =
      (M.withTables (θ ∘ ι) (fun a => hθ (ι a))).transcriptOdds := by
    funext T
    apply tables_odds_congr
    funext a
    simp
  rw [hp]
  exact expandedGame_child_values M ι e θ hθ n turn S

def starRecipes (k : ℕ) : TableIndex (Fin (k + 3)) (Fin k) → PayoffCode
  | .inl _ => defaultPayoff
  | .inr (j, i, _) => if i = 0 then variablePayoff j.val else defaultPayoff

theorem starRecipes_valid (k : ℕ) (a : TableIndex (Fin (k + 3)) (Fin k)) :
    (starRecipes k a).1 ≠ [] ∧ (starRecipes k a).2 ≠ [] := by
  cases a with
  | inl a => simp [starRecipes, defaultPayoff]
  | inr a =>
    obtain ⟨j, i, b⟩ := a
    by_cases hi : i = 0 <;> simp [starRecipes, hi, variablePayoff, defaultPayoff]

private theorem starRecipes_model (k : ℕ) (θ : ℕ → ℝ) (hθ : ∀ i, 0 < θ i) :
    (tieStar k (fun _ => 1) (fun _ => zero_lt_one)).withTables
      (fun a => payoffValue θ (starRecipes k a))
      (fun a => payoffCode_pos _ (starRecipes_valid k a) θ hθ) =
      tieStar k (fun j => θ j.val) (fun j => hθ j.val) := by
  unfold FactorModel.withTables tieStar
  congr 1
  · funext v i
    simp [starRecipes]
  · funext j i b
    by_cases hi : i = 0 <;> simp [starRecipes, hi]

private theorem starRecipes_odds (k : ℕ) (θ : ℕ → ℝ) (hθ : ∀ i, 0 < θ i)
    (S : (tieStar k (fun _ => 1) (fun _ => zero_lt_one)).Transcript) :
    ((tieStar k (fun _ => 1) (fun _ => zero_lt_one)).withTables
      (fun a => payoffValue θ (starRecipes k a))
      (fun a => payoffCode_pos _ (starRecipes_valid k a) θ hθ)).transcriptOdds S =
      ∏ j, if starVariable j ∈ S.val then θ j.val else 1 := by
  classical
  have ht : (0 : Fin (k + 3)) ∈ S.val := S.property
  let A := (tieStar k (fun _ => 1) (fun _ => zero_lt_one)).withTables
      (fun a => payoffValue θ (starRecipes k a))
      (fun a => payoffCode_pos _ (starRecipes_valid k a) θ hθ)
  let S' : A.Transcript := ⟨S.val, S.property⟩
  change A.transcriptOdds S' = _
  rw [odds_transport A _ (starRecipes_model k θ hθ) S', tieStar_transcriptOdds]

def starMove {k : ℕ} (j : Fin (k + 1)) : Fin (k + 3) := ⟨j.val + 2, by omega⟩

theorem starMove_labels (k : ℕ) (v : Fin (k + 3)) :
    v ∈ List.ofFn (starMove (k := k)) ↔ 2 ≤ v.val := by
  simp only [List.mem_ofFn]
  constructor
  · rintro ⟨j, rfl⟩
    dsimp [starMove]
    omega
  · intro hv
    refine ⟨⟨v.val - 2, by omega⟩, ?_⟩
    apply Fin.ext
    dsimp [starMove]
    omega

theorem lowerGame_is_original (k : ℕ) : OriginalGameCode (lowerGame k) := by
  let M := tieStar k (fun _ => (1 : ℝ)) (fun _ => zero_lt_one)
  refine ⟨{
    V := Fin (k + 3), E := Fin k, skeleton := M
    recipes := starRecipes k, recipes_valid := starRecipes_valid k
    remaining := 0, history := tieHistory k _ _
    labels := List.ofFn starMove
    labels_nonempty := by simp
    labels_nodup := by
      apply List.nodup_ofFn.mpr
      intro i j hij
      apply Fin.ext
      have hh := congrArg Fin.val hij
      dsimp [starMove] at hh
      omega
    labels_correct := fun v => (starMove_labels k v).trans (tieStar_unused k _ _ v).symm
    remaining_legal := by
      apply Nat.succ_le_iff.mpr
      apply Finset.card_pos.mpr
      exact ⟨2, (tieStar_unused k _ _ 2).mpr (by simp only [Fin.val_two]; exact le_rfl)⟩
    expansion := ?_ }⟩
  intro θ hθ
  change _ = (List.ofFn (starMove (k := k))).map (fun v =>
    (M.withTables (fun a => payoffValue θ (starRecipes k a))
      (fun a => payoffCode_pos _ (starRecipes_valid k a) θ hθ)).transcriptOdds
      (reveal M.target (tieHistory k _ _) v))
  have hchildren : (List.ofFn (starMove (k := k))).map (fun v =>
      (M.withTables (fun a => payoffValue θ (starRecipes k a))
        (fun a => payoffCode_pos _ (starRecipes_valid k a) θ hθ)).transcriptOdds
        (reveal M.target (tieHistory k _ _) v)) =
      (List.ofFn (starMove (k := k))).map (fun v =>
        (tieStar k (fun j => θ j.val) (fun j => hθ j.val)).transcriptOdds
          (reveal (tieStar k (fun j => θ j.val) (fun j => hθ j.val)).target
            (tieHistory k (fun j => θ j.val) (fun j => hθ j.val)) v)) := by
    apply List.map_congr_left
    intro v hv
    rw [starRecipes_odds k θ hθ, tieStar_transcriptOdds]
    rfl
  rw [hchildren]
  change ((List.range (k + 1)).map (fun j => [(0, j)])).map
    (programValue (leafValue (lowerGame k) θ)) = _
  simp only [List.map_map, Function.comp_apply, programValue_singleton]
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, Function.comp_apply,
      programValue_singleton]
    cases j with
    | zero =>
      rw [lowerGame_leaf_zero]
      change 1 = (tieStar k (fun j => θ j.val) (fun j => hθ j.val)).transcriptOdds
        (reveal (tieStar k (fun j => θ j.val) (fun j => hθ j.val)).target
          (tieHistory k (fun j => θ j.val) (fun j => hθ j.val)) 2)
      exact (tieStar_dummy_odds k (fun j => θ j.val) (fun j => hθ j.val)).symm
    | succ j =>
      have hjk : j < k := by
        have hh : j + 1 < k + 1 := by simpa only [List.length_map, List.length_range] using hj
        omega
      rw [lowerGame_leaf_succ k θ j hjk]
      let e : Fin k := ⟨j, hjk⟩
      have he : starMove (⟨j + 1, by omega⟩ : Fin (k + 1)) = starVariable e := by
        apply Fin.ext
        simp [starMove, starVariable, e]
      rw [he, tieStar_parameter_odds]

/-- The original-table revelation-game subproblem has precisely degree LPO-star. -/
theorem original_move_lists_weihrauch_LPOStar : WeihrauchEquiv OriginalMoveLists LPOStar :=
  move_list_subclass_weihrauch_LPOStar OriginalGameCode lowerGame_is_original

end FactorGraphDebate.Effective
