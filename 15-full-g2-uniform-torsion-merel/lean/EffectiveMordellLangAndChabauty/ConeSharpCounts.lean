module

public import EffectiveMordellLangAndChabauty.ConeSharpPoints

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveMordellLangAndChabauty

open ChartCoordinate

variable {K : Type*} [CommRing K]

theorem sexticPointSet
    (finiteValues : ∀ x y : K, y ^ 2 = 12 * (x ^ 2 + 1) ^ 3 - 3 ↔
      x = 0 ∧ (y = 3 ∨ y = -3))
    (atInfinity : ∀ z : K, z ^ 2 ≠ 12) :
    sexticPoints K = {affine 0 3, affine 0 (-3)} := by
  ext P
  cases P with
  | affine x y =>
    change y ^ 2 = 12 * (x ^ 2 + 1) ^ 3 - 3 ↔ _
    simp [finiteValues, and_or_left]
  | infinity z =>
    change z ^ 2 = 12 ↔ _
    simp [atInfinity]

theorem octicPointSet [NoZeroDivisors K]
    (finiteValues : ∀ x y : K, y ^ 2 = 81 * x ^ 8 + 1 ↔
      x = 0 ∧ (y = 1 ∨ y = -1)) :
    octicPoints K = {affine 0 1, affine 0 (-1), infinity 9, infinity (-9)} := by
  ext P
  cases P with
  | affine x y =>
    change y ^ 2 = 81 * x ^ 8 + 1 ↔ _
    simp [finiteValues, and_or_left]
  | infinity z =>
    change z ^ 2 = 81 ↔ _
    rw [show (81 : K) = (9 : K) ^ 2 by norm_num, sq_eq_sq_iff_eq_or_eq_neg]
    simp

lemma sexticCount
    (pts : sexticPoints K = {affine 0 3, affine 0 (-3)}) (hne : (3 : K) ≠ -3) :
    (sexticPoints K).Finite ∧ (sexticPoints K).ncard = 2 := by
  rw [pts, Set.ncard_insert_of_notMem (by simp [hne]), Set.ncard_singleton]
  exact ⟨(Set.finite_singleton _).insert _, rfl⟩

lemma octicCount
    (pts : octicPoints K = {affine 0 1, affine 0 (-1), infinity 9, infinity (-9)})
    (h₁ : (1 : K) ≠ -1) (h₉ : (9 : K) ≠ -9) :
    (octicPoints K).Finite ∧ (octicPoints K).ncard = 4 := by
  rw [pts, Set.ncard_insert_of_notMem (by simp [h₁]),
    Set.ncard_insert_of_notMem (by simp), Set.ncard_insert_of_notMem (by simp [h₉]),
    Set.ncard_singleton]
  exact ⟨(((Set.finite_singleton _).insert _).insert _).insert _, rfl⟩

/-- A genus-two example with equality at five. -/
theorem sexticSharpFive :
    (sexticPoints ℚ).Finite ∧ (sexticPoints (ZMod 5)).Finite ∧
    (sexticPoints ℚ).ncard = (sexticPoints (ZMod 5)).ncard ∧
    (sexticPoints ℚ).ncard = 2 := by
  obtain ⟨hf, hc⟩ := sexticCount (sexticPointSet sexticAffineRat sexticNoInfinity) (by norm_num)
  obtain ⟨hf', hc'⟩ := sexticCount
    (sexticPointSet sexticAffineFive sexticNoInfinityFive) (by decide)
  exact ⟨hf, hf', hc.trans hc'.symm, hc⟩

/-- The two values on the fiber at infinity contribute half the points
in this genus-three example, both over the rationals and at seventeen. -/
theorem octicSharpSeventeen :
    (octicPoints ℚ).Finite ∧ (octicPoints (ZMod 17)).Finite ∧
    (octicPoints ℚ).ncard = (octicPoints (ZMod 17)).ncard ∧
    (octicPoints ℚ).ncard = 4 := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  obtain ⟨hf, hc⟩ := octicCount (octicPointSet octicAffineRat) (by norm_num) (by norm_num)
  obtain ⟨hf', hc'⟩ := octicCount (octicPointSet octicAffineSeventeen) (by decide) (by decide)
  exact ⟨hf, hf', hc.trans hc'.symm, hc⟩


#print axioms sexticPointSet
#print axioms octicPointSet
#print axioms sexticCount
#print axioms octicCount
#print axioms sexticSharpFive
#print axioms octicSharpSeventeen

end EffectiveMordellLangAndChabauty
