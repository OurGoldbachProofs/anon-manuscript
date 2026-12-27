import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveUnlikelyIntersections.DefectTests

/- An index represents a relatively closed irreducible subvariety. -/
variable {I : Type*} [PartialOrder I] {P : Type*}

def Optimal (δ : I → ℕ) (z : I) : Prop :=
  ∀ w, z < w → δ z < δ w

def MaximalSpecial (δ : I → ℕ) (z : I) : Prop :=
  δ z = 0 ∧ ∀ w, z < w → δ w ≠ 0

def SpecialClosureBound (point : P → I) (δ : I → ℕ) (torsion : P → Prop)
    (base : ℕ) : Prop :=
  ∀ p, torsion p → δ (point p) ≤ base

def KugaDimension (point : P → I) (δ : I → ℕ) (base rank : ℕ) : Prop :=
  ∀ p w, point p < w → base + rank ≤ δ w + 1

def OptimalList (δ : I → ℕ) (L : Finset I) : Prop :=
  ∀ z, z ∈ L ↔ Optimal δ z

def DegreeSum (deg : I → ℕ) (L : Finset I) (cap : ℕ) : Prop :=
  (∑ i ∈ L, deg i) ≤ cap

theorem defect_zero {δ : I → ℕ} {z : I} (hz : δ z = 0) :
    Optimal δ z ↔ MaximalSpecial δ z := by
  constructor
  · intro h
    refine ⟨hz, fun w hw => ?_⟩
    have hlt := h w hw
    exact (hz ▸ hlt : 0 < δ w).ne'
  · rintro ⟨_, h⟩ w hw
    rw [hz]
    exact Nat.pos_of_ne_zero (h w hw)

theorem torsion_optimal {point : P → I} {δ : I → ℕ} {T : P → Prop}
    {base rank : ℕ} (ht : SpecialClosureBound point δ T base)
    (hc : KugaDimension point δ base rank) (hr : 2 ≤ rank)
    {p : P} (hp : T p) : Optimal δ (point p) := by
  intro w hw
  have h₁ := ht p hp
  have h₂ := hc p w hw
  omega

theorem positive_degrees {J : Type*} {deg : J → ℕ} {L : Finset J} {cap : ℕ}
    (pos : ∀ i ∈ L, 1 ≤ deg i) (bound : DegreeSum deg L cap) :
    L.card ≤ cap := by
  calc
    L.card = ∑ _i ∈ L, (1 : ℕ) := by simp
    _ ≤ ∑ i ∈ L, deg i := Finset.sum_le_sum pos
    _ ≤ cap := bound

theorem count_points {point : P → I} {δ deg : I → ℕ}
    {X : Finset P} {L : Finset I} {cap : ℕ}
    (inj : Function.Injective point) (opt : ∀ p ∈ X, Optimal δ (point p))
    (listed : OptimalList δ L) (pos : ∀ i ∈ L, 1 ≤ deg i)
    (bound : DegreeSum deg L cap) : X.card ≤ cap := by
  apply le_trans _ (positive_degrees pos bound)
  exact Finset.card_le_card_of_injOn point
    (fun p hp => (listed (point p)).mpr (opt p hp)) inj.injOn

theorem pullback_count [DecidableEq P] {B : Type*} (Y : Finset B) (π : B → P)
    (degree cap : ℕ) (small : (Y.image π).card ≤ cap)
    (fibres : ∀ p ∈ Y.image π, (Y.filter fun t => π t = p).card ≤ degree) :
    Y.card ≤ degree * cap :=
  (Y.card_le_mul_card_image degree fibres).trans (Nat.mul_le_mul_left _ small)

theorem rank_one_test : ¬Optimal (fun _ : ℕ => 3) 0 := by
  intro ho
  exact (Nat.lt_irrefl 3) (ho 1 Nat.zero_lt_one)

end EffectiveUnlikelyIntersections.DefectTests

#print axioms EffectiveUnlikelyIntersections.DefectTests.defect_zero
#print axioms EffectiveUnlikelyIntersections.DefectTests.torsion_optimal
#print axioms EffectiveUnlikelyIntersections.DefectTests.positive_degrees
#print axioms EffectiveUnlikelyIntersections.DefectTests.count_points
#print axioms EffectiveUnlikelyIntersections.DefectTests.pullback_count
#print axioms EffectiveUnlikelyIntersections.DefectTests.rank_one_test
