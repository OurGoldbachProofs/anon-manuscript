module
public import QuarticAndSexticTwistsMordell.QstThreeCompose

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace QuarticAndSexticTwistsMordell

open WeierstrassCurve.Affine Polynomial

abbrev threeQuadratic := QuadraticAlgebra ℚ (-3) 0

lemma threeEight_not_square {a : ℚ} (h : a ^ 2 = 8) : False := by
  have h' := congrArg (padicValRat 2) h
  rw [show (8 : ℚ) = 2 ^ 3 by norm_num, padicValRat.pow, padicValRat.pow, sValTwo] at h'
  omega

lemma threeEight_quadratic {y : threeQuadratic} : y ^ 2 ≠ 8 ∧ y ^ 2 ≠ -24 := by
  constructor
  · intro h
    rw [sq, QuadraticAlgebra.ext_iff] at h
    simp [QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat] at h
    obtain ⟨hr, hi⟩ := h
    have hz : y.re * y.im = 0 := by linarith
    rcases mul_eq_zero.mp hz with h₁ | h₂
    · rw [h₁] at hr
      nlinarith [sq_nonneg y.im]
    · rw [h₂] at hr
      exact threeEight_not_square (a := y.re) (by linarith)
  · intro h
    rw [sq, QuadraticAlgebra.ext_iff] at h
    simp [QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat] at h
    obtain ⟨hr, hi⟩ := h
    have hz : y.re * y.im = 0 := by linarith
    rcases mul_eq_zero.mp hz with h₁ | h₂
    · rw [h₁] at hr
      exact threeEight_not_square (a := y.im) (by linarith)
    · rw [h₂] at hr
      nlinarith [sq_nonneg y.re]

lemma threeEight_split :
    ((X : Polynomial threeQuadratic) ^ 3 + C 8).Splits := by
  let j : threeQuadratic := ⟨0, 1⟩
  have hj : j ^ 2 = -3 := by ext <;> norm_num [j, sq]
  have hj' : (C j) ^ 2 = -3 := by rw [← map_pow, hj, map_neg, map_ofNat]
  have h : (X : Polynomial threeQuadratic) ^ 3 + C 8 =
      (X - C (-2)) * (X - C (1 + j)) * (X - C (1 - j)) := by
    simp only [map_neg, map_ofNat, map_add, map_sub, map_one]
    linear_combination (X + 2) * hj'
  rw [h]
  exact ((Splits.X_sub_C _).mul (Splits.X_sub_C _)).mul (Splits.X_sub_C _)

lemma threeQuadratic_fact : Fact (∀ r : ℚ, r ^ 2 ≠ -3 + 0 * r) :=
  ⟨fun r h => by nlinarith [sq_nonneg r]⟩

attribute [local instance] threeQuadratic_fact

/-- The splitting field of X³+8 has no nonzero three-torsion of E₈. -/
theorem threeEight_wall :
    ((X : Polynomial threeQuadratic) ^ 3 + C 8).Splits ∧
      ∀ P : (threeModel (8 : threeQuadratic)).Point, 3 • P = 0 → P = 0 := by
  refine ⟨threeEight_split, ?_⟩
  rintro (_ | ⟨x, y, h⟩) ht
  · rfl
  rcases (threeTorsion_field (by norm_num) h).mp ht with ⟨_, hy⟩ | ⟨_, hy⟩
  · exact (threeEight_quadratic.1 hy).elim
  · exact (threeEight_quadratic.2 (by rw [hy]; norm_num)).elim

end QuarticAndSexticTwistsMordell

