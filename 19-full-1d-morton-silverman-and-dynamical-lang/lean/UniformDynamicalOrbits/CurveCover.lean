import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace UniformDynamicalOrbits.CurveCover

/-- A cover in the constructible topology. An index may encode a level
of inverse images, a periodicity equation, or a group presentation. -/
def GeometricAlternative {P J : Type*} (domain : Set P) (chart : J → Set P) : Prop :=
  ∀ p ∈ domain, ∃ j, p ∈ chart j

theorem finiteDepth {P J : Type*} [TopologicalSpace P]
    {domain : Set P} {chart : J → Set P} (hc : IsCompact domain)
    (ho : ∀ j, IsOpen (chart j)) (alt : GeometricAlternative domain chart)
    (depth : J → ℕ) :
    ∃ M, ∀ p ∈ domain, ∃ j, p ∈ chart j ∧ depth j ≤ M := by
  have sub : domain ⊆ ⋃ j, chart j := fun p hp => Set.mem_iUnion.mpr (alt p hp)
  obtain ⟨T, ht⟩ := hc.elim_finite_subcover chart ho sub
  refine ⟨T.sup depth, ?_⟩
  intro p hp
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (ht hp)
  obtain ⟨hm, h⟩ := Set.mem_iUnion.mp hj
  exact ⟨j, h, Finset.le_sup (f := depth) hm⟩

/-- Numerical input on the rational points of the normalized components.
The singular locus of the original curve is deliberately separate. -/
def CurvePointBound {J Y : Type*} (components : Finset J)
    (points : J → Finset Y) (bound : ℕ) : Prop :=
  ∀ j ∈ components, (points j).card ≤ bound

theorem descentCount {J Y Z : Type*} [DecidableEq Z]
    (components : Finset J) (points : J → Finset Y) (normalize : J → Y → Z)
    (singular : Finset Z) {B : ℕ} (hb : CurvePointBound components points B) :
    (singular ∪ components.biUnion (fun j => (points j).image (normalize j))).card ≤
      singular.card + components.card * B := by
  apply (Finset.card_union_le _ _).trans
  apply Nat.add_le_add_left
  exact Finset.card_biUnion_le_card_mul _ _ B fun j h =>
    Finset.card_image_le.trans (hb _ h)

def Meetings {X : Type*} (x y : ℕ → X) (I : Finset (ℕ × ℕ)) : Prop :=
  ∀ t ∈ I, x t.1 = y t.2

theorem earlyRows {X : Type*} (x y : ℕ → X) (I : Finset (ℕ × ℕ))
    (hx : Function.Injective x) (hy : Function.Injective y)
    (meet : Meetings x y I) (r s : ℕ) :
    (I.filter (fun t => t.1 < r ∨ t.2 < s)).card ≤ r + s := by
  have h1 : (I.filter (fun t => t.1 < r)).card ≤ (Finset.range r).card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · exact fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro i hi j hj he
      refine Prod.ext he (hy ?_)
      rw [← meet i (Finset.mem_filter.mp hi).1, ← meet j (Finset.mem_filter.mp hj).1, he]
  have h2 : (I.filter (fun t => t.2 < s)).card ≤ (Finset.range s).card := by
    apply Finset.card_le_card_of_injOn Prod.snd
    · exact fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro i hi j hj he
      refine Prod.ext (hx ?_) he
      rw [meet i (Finset.mem_filter.mp hi).1, meet j (Finset.mem_filter.mp hj).1, he]
  rw [Finset.filter_or]
  simpa using (Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)

theorem pullbackCount {X : Type*} [DecidableEq X] (x y : ℕ → X) (I : Finset (ℕ × ℕ))
    (hx : Function.Injective x) (hy : Function.Injective y)
    (meet : Meetings x y I) (r s : ℕ) (Z : Finset (X × X))
    (pull : ∀ t ∈ I, r ≤ t.1 → s ≤ t.2 → (x (t.1-r), y (t.2-s)) ∈ Z) :
    I.card ≤ r + s + Z.card := by
  let small := I.filter (fun t => t.1 < r ∨ t.2 < s)
  have h : ∀ t ∈ I \ small, t ∈ I ∧ r ≤ t.1 ∧ s ≤ t.2 := by
    intro t ht
    obtain ⟨hi, hs⟩ := Finset.mem_sdiff.mp ht
    simp [small, hi] at hs
    exact ⟨hi, hs⟩
  have large : (I \ small).card ≤ Z.card := by
    apply Finset.card_le_card_of_injOn (fun t : ℕ × ℕ => (x (t.1-r), y (t.2-s)))
    · intro t ht
      obtain ⟨a,b,c⟩ := h t ht
      exact pull t a b c
    · intro i hi j hj he
      obtain ⟨_, h1, h2⟩ := h i hi
      obtain ⟨_, h3, h4⟩ := h j hj
      have h5 : i.1-r = j.1-r := hx (congrArg Prod.fst he)
      have h6 : i.2-s = j.2-s := hy (congrArg Prod.snd he)
      exact Prod.ext (by omega) (by omega)
  have sm : small.card ≤ r+s := earlyRows x y I hx hy meet r s
  have he := Finset.card_sdiff_add_card_eq_card (show small ⊆ I from Finset.filter_subset _ _)
  omega

end UniformDynamicalOrbits.CurveCover

#print axioms UniformDynamicalOrbits.CurveCover.finiteDepth
#print axioms UniformDynamicalOrbits.CurveCover.descentCount
#print axioms UniformDynamicalOrbits.CurveCover.earlyRows
#print axioms UniformDynamicalOrbits.CurveCover.pullbackCount
