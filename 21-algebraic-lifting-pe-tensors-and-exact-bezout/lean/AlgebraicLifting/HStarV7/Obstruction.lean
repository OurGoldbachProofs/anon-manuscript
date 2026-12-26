import AlgebraicLifting.HStarV7.Shift
import AlgebraicLifting.HStar.ExampleEulerian

/-! Why the geometric-series factor on the left matters above codegree one. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.HStarV7
open Ehrhart HStar Polynomial

theorem unscaled_forces_interior {ι : Type} [Fintype ι] {P : Set (ι → ℝ)}
    (hp : IntegralHull P) (hne : P.Nonempty) {l : ℕ} (hl : 0 < l)
    {A B : ℝ[X]} (hA : Palindrome A (dim P)) (hB : ∀ j, 0 ≤ B.coeff j)
    (h : hStar P = A + X^l * B) : 0 < count (intrinsicInterior ℝ P) 1 := by
  have ha := hA.2 0 (Nat.zero_le _)
  have he := HStar.coeff_zero hp hne
  rw [h,coeff_add,coeff_X_pow_mul',ite_eq_right (not_le.mpr hl),add_zero] at he
  rw [Nat.sub_zero,he] at ha
  have htop := HStar.coeff_top hp hne
  rw [h,coeff_add,← ha,coeff_X_pow_mul'] at htop
  have hp' : (0 : ℝ) < ↑(count (intrinsicInterior ℝ P) 1) := by
    rw [← htop]
    exact add_pos_of_pos_of_nonneg zero_lt_one (by split; exact hB _; exact le_rfl)
  exact_mod_cast hp'

theorem square_numerator : hStar (cube 2) = 1 + X := by
  have e : hStar (cube 0) = 1 := by
    ext k
    rw [cube_eulerian,eulerian_initial,Polynomial.coeff_one]
    by_cases h : k = 0 <;> simp [h]
  rw [cube_recursion 1,cube_recursion 0,e]
  simp

theorem square_counterexample :
    (hStar (cube 2)).natDegree = 1 ∧
    (¬ ∃ A B : ℝ[X], Palindrome A 2 ∧ (∀ j, 0 ≤ B.coeff j) ∧
      hStar (cube 2) = A + X^2 * B) ∧
    (1+X) * hStar (cube 2) = 1 + 2*X + X^2 := by
  refine ⟨?_,?_,by rw [square_numerator]; ring⟩
  · rw [square_numerator,natDegree_add_eq_right_of_natDegree_lt (by simp),natDegree_X]
  rintro ⟨A,B,ha,hb,h⟩
  have hi := unscaled_forces_interior (cube_hull 2) ⟨0,le_rfl,zero_le_one⟩
    (by decide : 0 < 2) (by rwa [cube_dim] : Palindrome A (dim (cube 2))) hb h
  have ht := HStar.coeff_top (cube_hull 2) ⟨0,le_rfl,zero_le_one⟩
  rw [cube_dim,square_numerator,coeff_add] at ht
  norm_num [Polynomial.coeff_one,Polynomial.coeff_X] at ht
  exact hi.ne (by exact_mod_cast ht)

end AlgebraicLifting.HStarV7
