import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace CriticalMoments
open Real Finset

theorem interpolate {ι : Type} (F : Finset ι) (w s : ι → ℝ)
    (A B a b d e : ℝ) (hA : 0 < A) (hB : 0 < B)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b=1) (he : d*a+e*b=0)
    (hw : ∀ i ∈ F, 0 ≤ w i) (hs : ∀ i ∈ F, 0 < s i)
    (u : ∑ i ∈ F, w i * s i ^ d ≤ A)
    (v : ∑ i ∈ F, w i * s i ^ e ≤ B) :
    ∑ i ∈ F, w i ≤ A^a * B^b := by
  let C := A^a * B^b
  have hc : 0 < C := by unfold C; positivity
  apply le_of_mul_le_mul_right _ (inv_pos.mpr hc)
  change _ ≤ C * C⁻¹
  rw [mul_inv_cancel₀ hc.ne', sum_mul]
  calc
    _ ≤ ∑ i ∈ F, ((a/A)*(w i * s i ^ d)+(b/B)*(w i * s i ^ e)) := by
      apply sum_le_sum
      intro i hi
      have hi' := hs i hi
      have z := Real.geom_mean_le_arith_mean2_weighted ha hb
        (show 0 ≤ s i ^ d / A by positivity) (show 0 ≤ s i ^ e / B by positivity) h
      rw [Real.div_rpow (by positivity) hA.le, Real.div_rpow (by positivity) hB.le,
        ← Real.rpow_mul hi'.le, ← Real.rpow_mul hi'.le, div_mul_div_comm,
        ← Real.rpow_add hi', he, Real.rpow_zero, one_div] at z
      exact (mul_le_mul_of_nonneg_left z (hw i hi)).trans_eq (by ring)
    _ ≤ a+b := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      exact add_le_add ((mul_le_mul_of_nonneg_left u (div_nonneg ha hA.le)).trans_eq
        (div_mul_cancel₀ _ hA.ne')) ((mul_le_mul_of_nonneg_left v (div_nonneg hb hB.le)).trans_eq
        (div_mul_cancel₀ _ hB.ne'))
    _ = 1 := h

theorem surface {ι : Type} (F : Finset ι) (w s : ι → ℝ) (A B D : ℝ)
    (hA : 0 < A) (hB : 0 < B) (hw : ∀ i ∈ F, 0 ≤ w i) (hs : ∀ i ∈ F, 0 < s i)
    (u : ∑ i ∈ F, w i * s i ^ (-4 : ℝ) ≤ A)
    (v : ∑ i ∈ F, w i * s i ^ (8/15 : ℝ) ≤ B)
    (test : A^(2/17 : ℝ)*B^(15/17 : ℝ) < D) : 0 < D - ∑ i ∈ F, w i :=
  sub_pos.mpr (lt_of_le_of_lt (interpolate F w s A B (2/17) (15/17) _ _ hA hB
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hw hs u v) test)

theorem productGoursat {ι : Type} (F : Finset ι) (w s : ι → ℝ) (A B D : ℝ)
    (hA : 0 < A) (hB : 0 < B) (hw : ∀ i ∈ F, 0 ≤ w i) (hs : ∀ i ∈ F, 0 < s i)
    (u : ∑ i ∈ F, w i * s i ^ (-3 : ℝ) ≤ A)
    (v : ∑ i ∈ F, w i * s i ^ (6/11 : ℝ) ≤ B)
    (test : A^(2/13 : ℝ)*B^(11/13 : ℝ) < D) : 0 < D - ∑ i ∈ F, w i :=
  sub_pos.mpr (lt_of_le_of_lt (interpolate F w s A B (2/13) (11/13) _ _ hA hB
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hw hs u v) test)

theorem powers :
    (2-1/8 : ℚ)*(1/2+2/60)=1 ∧ (2-1/6 : ℚ)*(1/2+2/44)=1 ∧
    (1/2 + 2/60 : ℚ)=8/15 ∧ (1/2 + 2/44 : ℚ)=6/11 ∧
    (1/2 + 4/8 : ℚ)=1 ∧ (1/2 + 3/6 : ℚ)=1 := by norm_num

theorem degrees (q : ℝ) :
    (q^4-1)*q^60 = (q^3+q^2+q+1)*((q-1)*q^60) ∧
    (q^2-1)^2 = (q+1)^2*(q-1)^2 := by constructor <;> ring

theorem shifts (j : ℕ) :
    (4*j ≤ 64 ↔ j ≤ 16) ∧ (3*j ≤ 4 ↔ j ≤ 1) := by omega

theorem deficit (r : ℝ) (hr : 0 < r) (β : ℝ) :
    1 < (2-β)*(1/2+2/r) ↔ β*(r+4) < 8 := by
  field_simp
  constructor <;> intro h <;> linarith

end CriticalMoments

#print axioms CriticalMoments.interpolate
#print axioms CriticalMoments.surface
#print axioms CriticalMoments.productGoursat
#print axioms CriticalMoments.powers
#print axioms CriticalMoments.degrees
#print axioms CriticalMoments.shifts
#print axioms CriticalMoments.deficit
