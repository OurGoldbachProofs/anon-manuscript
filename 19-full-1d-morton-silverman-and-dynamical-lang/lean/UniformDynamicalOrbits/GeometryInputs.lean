import Mathlib
import UniformDynamicalOrbits.CurveCover

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace UniformDynamicalOrbits.GeometryInputs

/-- The implication about components of genus at most one in the two-map
case. The index type parametrizes pairs of fixed degrees. -/
def LowGenusCriterion {P : Type*} (special : P → Prop)
    (common low : P → ℕ → ℕ → Prop) : Prop :=
  ∀ p, (∀ r s, 0 < r → 0 < s → low p r s) →
    special p ∨ ∃ r s, 0 < r ∧ 0 < s ∧ common p r s

/-- One search stage contains bounded equations for commensurability
and tests on the normalization of finitely many fibre products. -/
def stage {P : Type*} (special : P → Prop) (common low : P → ℕ → ℕ → Prop)
    (n : ℕ) : Set P :=
  {p | special p ∨ ∃ r s, 0 < r ∧ 0 < s ∧ r ≤ n ∧ s ≤ n ∧
    (common p r s ∨ ¬ low p r s)}

theorem searchStops {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {special : P → Prop} {common low : P → ℕ → ℕ → Prop}
    (hg : LowGenusCriterion special common low)
    (hc : ∀ n, IsOpen (stage special common low n)) :
    ∃ M : ℕ, ∀ p, ¬ special p → (∀ r s, 0 < r → 0 < s → ¬ common p r s) →
      ∃ r s, 0 < r ∧ 0 < s ∧ r ≤ M ∧ s ≤ M ∧ ¬ low p r s := by
  classical
  have alt : CurveCover.GeometricAlternative Set.univ (stage special common low) := by
    intro p _
    by_cases h : ∀ r s, 0 < r → 0 < s → low p r s
    · rcases hg p h with hs | ⟨r, s, hr, ht, he⟩
      · exact ⟨0, Or.inl hs⟩
      · exact ⟨max r s, Or.inr ⟨r, s, hr, ht, le_max_left _ _, le_max_right _ _, Or.inl he⟩⟩
    · push Not at h
      obtain ⟨r, s, hr, ht, he⟩ := h
      exact ⟨max r s, Or.inr ⟨r, s, hr, ht, le_max_left _ _, le_max_right _ _, Or.inr he⟩⟩
  obtain ⟨M, hm⟩ := CurveCover.finiteDepth isCompact_univ hc alt id
  refine ⟨M, ?_⟩
  intro p hn hco
  obtain ⟨j, hj, hle⟩ := hm p (Set.mem_univ p)
  obtain ⟨r, s, hr, hs, a, b, he⟩ := Or.resolve_left hj hn
  exact ⟨r, s, hr, hs, a.trans hle, b.trans hle, he.resolve_left (hco _ _ hr hs)⟩

/-- Genus and field degree are upper bounds. The point set here is on one
smooth geometrically integral curve, in one field of definition. -/
def SmoothCurveBound {C X : Type*} (genus degree : C → ℕ) (rational : C → Set X)
    (G D B : ℕ) : Prop :=
  ∀ c, 2 ≤ genus c → genus c ≤ G → degree c ≤ D →
    ∀ S : Finset X, (↑S : Set X) ⊆ rational c → S.card ≤ B

theorem countComponents {C X J Z : Type*} [DecidableEq Z]
    {genus degree : C → ℕ} {rational : C → Set X} {G D B : ℕ}
    (hg : SmoothCurveBound genus degree rational G D B)
    (components : Finset J) (curve : J → C) (points : J → Finset X)
    (image : J → X → Z) (singular : Finset Z)
    (good : ∀ j ∈ components, 2 ≤ genus (curve j) ∧ genus (curve j) ≤ G ∧
      degree (curve j) ≤ D ∧ (↑(points j) : Set X) ⊆ rational (curve j)) :
    (singular ∪ components.biUnion (fun j => (points j).image (image j))).card ≤
      singular.card + components.card * B := by
  apply CurveCover.descentCount
  intro j hj
  obtain ⟨a,b,c,d⟩ := good j hj
  exact hg _ a b c _ d

/-- The dominance output from the fibre power theorem, expressed on
indices for families, targets, and the power. -/
def FibrePower {F Y : Type*} (generalFibre : F → Prop) (generalTarget : Y → Prop)
    (dominates : F → ℕ → Y → Prop) : Prop :=
  ∀ f, generalFibre f → ∃ k : ℕ, 0 < k ∧ ∃ y, generalTarget y ∧ dominates f k y

theorem finitePowerChoice {F Y : Type*} {generalFibre : F → Prop} {generalTarget : Y → Prop}
    {dominates : F → ℕ → Y → Prop} (h : FibrePower generalFibre generalTarget dominates)
    (T : Finset F) (good : ∀ f ∈ T, generalFibre f) :
    ∃ M : ℕ, ∀ f ∈ T, ∃ k ≤ M, 0 < k ∧ ∃ y, generalTarget y ∧ dominates f k y := by
  classical
  choose! m hm using (fun f hf => h f (good f hf))
  exact ⟨T.sup m, fun f hf => ⟨m f, Finset.le_sup hf, hm f hf⟩⟩

end UniformDynamicalOrbits.GeometryInputs

#print axioms UniformDynamicalOrbits.GeometryInputs.searchStops
#print axioms UniformDynamicalOrbits.GeometryInputs.countComponents
#print axioms UniformDynamicalOrbits.GeometryInputs.finitePowerChoice
