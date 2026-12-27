import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ThinPrimeBV.PastSixth.Dispersion

theorem centered (s : Finset ℕ) (m : ℕ → ℝ) :
    (∏ p ∈ s, m p) - 1 =
      ∑ d ∈ s.powerset.erase ∅, ∏ p ∈ d, (m p - 1) := by
  have e := Finset.prod_one_add (f := fun p => m p - 1) s
  rw [← Finset.sum_erase_add _ _ (Finset.empty_mem_powerset s)] at e
  simp only [Finset.prod_empty, show ∀ x : ℝ, 1 + (x - 1) = x from fun x => by ring] at e
  exact sub_eq_of_eq_add e

theorem mixed_kernel (r s d e : ℝ) :
    (r*s)*(d*e) - 1 = (r*s - 1)*(d*e-1) + (r*s-1) + (d*e-1) := by ring

theorem no_full_tensor :
    ((0:ℝ)*0 - 1) ≠ (0-1)*(0-1) := by norm_num

theorem dual_frequency (u v x y : ℚ) :
    (u-v)^2 + (x-y)^2 = u^2+x^2 + (v^2+y^2) - 2*(u*v+x*y) := by ring

theorem angle_recursion (x : ℝ) (h : x^2 = 2) :
    4+2*x = (2+2*x)*x ∧ 2+2*x = (2+2*x)*1 ∧
    (2+2*x)^2 + 2 = 14+8*x := by
  refine ⟨?_,by ring,?_⟩ <;> nlinarith only [h]

theorem lift_exponent {r s h m b : ℚ}
    (hr : h ≤ r) (hs : m ≤ 2*s) (gap : 3*r/2 + 3*s < b) :
    2*(h+m)-b-(h+m)/2 < 0 := by linarith

theorem shift_budget {r s b : ℚ} (hs : 0 ≤ s) (h : b+2*(r+s)-r < 1/2) :
    s < 1/2-b-r-s ∧ s < 1/2-b-r := by
  constructor
  · linarith
  · linarith

/-- A row estimate for the block Gram matrix after localizing each fibre. -/
theorem schur {ι : Type} (I : Finset ι) (K : ι → ι → ℝ)
    (a : ι → ℝ) (M : ℝ) (pos : ∀ i j, 0 ≤ K i j)
    (symm : ∀ i j, K i j = K j i)
    (row : ∀ i ∈ I, ∑ j ∈ I, K i j ≤ M) :
    ∑ i ∈ I, ∑ j ∈ I, K i j * (a i * a j) ≤ M * ∑ i ∈ I, (a i)^2 := by
  have aux : ∑ i ∈ I, ∑ j ∈ I, K i j * (a i)^2 ≤ M * ∑ i ∈ I, (a i)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (row i hi) (sq_nonneg _)
  have aux' : ∑ i ∈ I, ∑ j ∈ I, K i j * (a j)^2 ≤ M * ∑ i ∈ I, (a i)^2 := by
    rw [Finset.sum_comm]
    conv_lhs => enter [2, j, 2, i]; rw [symm i j]
    exact aux
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 2)
  rw [Finset.mul_sum, two_mul (M * _)]
  refine le_trans ?_ (add_le_add aux aux')
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  nlinarith only [mul_nonneg (pos i j) (sq_nonneg (a i - a j))]

theorem fibre_restriction (a : Finset ℕ) (x : ℕ → ℝ) (B : ℝ)
    (h : (a.card : ℝ) ≤ B) :
    (∑ i ∈ a, x i)^2 ≤ B * ∑ i ∈ a, (x i)^2 := by
  have g := Finset.sum_mul_sq_le_sq_mul_sq a (fun _ => (1 : ℝ)) x
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at g
  exact g.trans (mul_le_mul_of_nonneg_right h (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem frequency_unique {a b q r : ℤ}
    (h : |a*r - b*q| < 1) : a*r = b*q := by
  rw [abs_lt] at h
  omega

end ThinPrimeBV.PastSixth.Dispersion
