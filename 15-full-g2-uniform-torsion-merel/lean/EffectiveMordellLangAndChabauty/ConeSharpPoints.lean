module

public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section

namespace EffectiveMordellLangAndChabauty

/-- For an even degree equation y² = f(x) these are the affine points and
the possible values of y/x^(g+1) on the fiber over infinity. -/
inductive ChartCoordinate (K : Type*) where
  | affine (x y : K)
  | infinity (slope : K)

open ChartCoordinate

def sexticPoints (K : Type*) [CommRing K] : Set (ChartCoordinate K) :=
  Set.ofPred fun
  | affine x y => y ^ 2 = 12 * (x ^ 2 + 1) ^ 3 - 3
  | infinity z => z ^ 2 = 12

def octicPoints (K : Type*) [CommRing K] : Set (ChartCoordinate K) :=
  Set.ofPred fun
  | affine x y => y ^ 2 = 81 * x ^ 8 + 1
  | infinity z => z ^ 2 = 81

/-- The affine sextic produces a Fermat cubic over the rationals. -/
theorem sexticAffineRat (x y : ℚ) :
    y ^ 2 = 12 * (x ^ 2 + 1) ^ 3 - 3 ↔ x = 0 ∧ (y = 3 ∨ y = -3) := by
  constructor
  · intro h
    have h₀ : (3 + y) ^ 3 + (3 - y) ^ 3 = (6 * (x ^ 2 + 1)) ^ 3 := by
      linear_combination 18 * h
    have hy : y = 3 ∨ y = -3 := by
      by_contra! hn
      exact (fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree)
        (3 + y) (3 - y) (6 * (x ^ 2 + 1)) (by intro ha; exact hn.2 (by linarith only [ha]))
        (by intro hb; exact hn.1 (by linarith only [hb])) (by positivity) h₀
    refine ⟨?_, hy⟩
    have h₁ : (x ^ 2 + 1) ^ 3 = (1 : ℚ) ^ 3 := by
      rcases hy with rfl | rfl <;> linarith only [h]
    have h₂ := Odd.pow_injective (by decide : Odd 3) h₁
    nlinarith only [h₂]
  · rintro ⟨rfl, rfl | rfl⟩ <;> norm_num

theorem sexticNoInfinity (z : ℚ) : z ^ 2 ≠ 12 := by
  intro h
  have hs : IsSquare ((12 : ℤ) : ℚ) := ⟨z, by rw [← sq, h]; norm_num⟩
  obtain ⟨u, hu⟩ := Rat.isSquare_intCast_iff.mp hs
  have : u ≤ -4 ∨ 4 ≤ u ∨ (-3 ≤ u ∧ u ≤ 3) := by omega
  rcases this with h₁ | h₁ | ⟨h₁, h₂⟩
  · nlinarith only [h₁, hu]
  · nlinarith only [h₁, hu]
  · nlinarith only [h₁, h₂, hu]

/-- Clearing rational denominators yields a sum of two integral fourth
powers which is a square. The numerator must vanish. -/
theorem fourthPlusOne (q y : ℚ) (h : q ^ 4 + 1 = y ^ 2) : q = 0 := by
  by_contra hn
  have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hs : IsSquare (((q.num ^ 4 + (q.den : ℤ) ^ 4 : ℤ)) : ℚ) := by
    refine ⟨y * (q.den : ℚ) ^ 2, ?_⟩
    push_cast
    have hf : ((q.num : ℚ) / q.den) ^ 4 + 1 = y ^ 2 := by rw [q.num_div_den, h]
    field_simp at hf
    linarith only [hf]
  obtain ⟨u, hu⟩ := Rat.isSquare_intCast_iff.mp hs
  exact not_fermat_42 (Rat.num_ne_zero.mpr hn) (Int.natCast_ne_zero.mpr q.den_ne_zero)
    (c := u) (by rw [sq, hu])

theorem octicAffineRat (x y : ℚ) :
    y ^ 2 = 81 * x ^ 8 + 1 ↔ x = 0 ∧ (y = 1 ∨ y = -1) := by
  constructor
  · intro h
    have hz := fourthPlusOne (3 * x ^ 2) y (by rw [h]; ring)
    have hx : x = 0 := by simpa using hz
    refine ⟨hx, sq_eq_sq_iff_eq_or_eq_neg.mp ?_⟩
    rw [h, hx]
    norm_num
  · rintro ⟨rfl, rfl | rfl⟩ <;> norm_num

theorem sexticAffineFive :
    ∀ x y : ZMod 5, y ^ 2 = 12 * (x ^ 2 + 1) ^ 3 - 3 ↔ x = 0 ∧ (y = 3 ∨ y = -3) := by
  decide +kernel

theorem sexticNoInfinityFive : ∀ z : ZMod 5, z ^ 2 ≠ 12 := by
  decide +kernel

theorem octicAffineSeventeen (x y : ZMod 17) :
    y ^ 2 = 81 * x ^ 8 + 1 ↔ x = 0 ∧ (y = 1 ∨ y = -1) := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  have values : ∀ a : ZMod 17, a = 0 ∨ a ^ 8 = 1 ∨ a ^ 8 = -1 := by decide +kernel
  have nonsquare : ∀ b : ZMod 17, b ^ 2 ≠ 81 * 1 + 1 ∧ b ^ 2 ≠ 81 * (-1) + 1 := by
    decide +kernel
  constructor
  · intro h
    have hx : x = 0 := by
      rcases values x with hx | hx | hx
      · exact hx
      · rw [hx] at h
        exact ((nonsquare y).1 h).elim
      · rw [hx] at h
        exact ((nonsquare y).2 h).elim
    refine ⟨hx, sq_eq_sq_iff_eq_or_eq_neg.mp ?_⟩
    rw [h, hx]
    norm_num
  · rintro ⟨rfl, rfl | rfl⟩ <;> norm_num


#print axioms sexticAffineRat
#print axioms sexticNoInfinity
#print axioms fourthPlusOne
#print axioms octicAffineRat
#print axioms sexticAffineFive
#print axioms sexticNoInfinityFive
#print axioms octicAffineSeventeen

end EffectiveMordellLangAndChabauty
