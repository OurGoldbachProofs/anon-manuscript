import EffectiveCharacterSumsAndLinnik.PositiveTrigonometricKernel
import EffectiveCharacterSumsAndLinnik.PolyaVinogradovParity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveCharacterSumsAndLinnik

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

theorem range_gauss (χ : DirichletCharacter ℂ q) (m : ZMod q) :
    gaussSum χ (ZMod.stdAddChar.mulShift m) =
      ∑ j ∈ Finset.range q, χ j * ZMod.stdAddChar (m*(j:ZMod q)) := by
  unfold gaussSum
  apply Finset.sum_bij' (fun (a : ZMod q) _ => a.val) (fun (j : ℕ) _ => (j : ZMod q))
  · exact fun a _ => Finset.mem_range.mpr a.val_lt
  · exact fun _ _ => Finset.mem_univ _
  · exact fun a _ => ZMod.natCast_zmod_val a
  · exact fun j hj => ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)
  · intro a _
    rw [ZMod.natCast_zmod_val, AddChar.mulShift_apply]

theorem grid_phase (m j : ℕ) :
    ZMod.stdAddChar ((m : ZMod q)*(j:ZMod q)) =
      (Real.cos (m * angleGrid q j) : ℂ) + Real.sin (m * angleGrid q j)*Complex.I := by
  have e := ZMod.stdAddChar_coe (N := q) (↑(m*j : ℕ))
  rw [Int.cast_natCast, Nat.cast_mul, Int.cast_natCast, Nat.cast_mul] at e
  rw [e, Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I]
  unfold angleGrid
  push_cast
  congr 1
  ring

theorem grid_gauss_sine (hc : χ.IsPrimitive) (ho : χ.Odd) (m : ℕ) (hm : χ m = 1) :
    Complex.I * ∑ j ∈ Finset.range q, χ j * (Real.sin (m * angleGrid q j) : ℂ) =
      gaussSum χ ZMod.stdAddChar := by
  have e := gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hc (m : ZMod q)
  have f := gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hc (-(m : ZMod q))
  rw [range_gauss, ← MulChar.star_apply', hm, star_one, one_mul] at e
  rw [range_gauss, ← MulChar.star_apply', ho.eval_neg, hm, star_neg, star_one] at f
  have v : 2 * (Complex.I * ∑ j ∈ Finset.range q, χ j * (Real.sin (m * angleGrid q j) : ℂ)) =
      gaussSum χ ZMod.stdAddChar - -1 * gaussSum χ ZMod.stdAddChar := by
    rw [← e, ← show ∑ j ∈ Finset.range q, χ j * ZMod.stdAddChar (-(m:ZMod q)*(j:ZMod q)) =
      -1 * (∑ j ∈ Finset.range q, χ j * ZMod.stdAddChar ((m:ZMod q)*(j:ZMod q))) by rw [f,e],
      ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [neg_mul, AddChar.map_neg_eq_conj, grid_phase]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  linear_combination v / 2

theorem small_values {m : ℕ} {χ : DirichletCharacter ℂ m} (n : ℕ) (h : ∀ p : ℕ, p.Prime → p ≤ n → χ p = 1) :
    ∀ m : ℕ, 0 < m → m ≤ n → χ m = 1 := by
  intro m
  induction m using Nat.recOnMul with
  | zero => simp
  | one => simp
  | prime p hp => exact fun _ hl => h p hp hl
  | mul a b ha hb =>
    intro hp hle
    have h1 := Nat.le_of_dvd hp (dvd_mul_right a b)
    have h2 := Nat.le_of_dvd hp (dvd_mul_left b a)
    have ua : 0 < a := Nat.pos_of_ne_zero (by intro ha0; simp [ha0] at hp)
    have ub : 0 < b := Nat.pos_of_ne_zero (by intro hb0; simp [hb0] at hp)
    rw [Nat.cast_mul, map_mul, ha ua (h1.trans hle), hb ub (h2.trans hle), mul_one]

theorem paley_identity (hc : χ.IsPrimitive) (ho : χ.Odd) (n : ℕ)
    (h : ∀ p : ℕ, p.Prime → p ≤ n → χ p = 1) :
    Complex.I * ∑ j ∈ Finset.range q, (triangleSin n (angleGrid q j) : ℂ) * χ j =
      (triangleMass n : ℂ) * gaussSum χ ZMod.stdAddChar := by
  unfold triangleSin triangleMass
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have g := grid_gauss_sine hc ho (i+1) (small_values n h (i+1) (Nat.succ_pos i)
    (Finset.mem_range.mp hi))
  rw [Nat.cast_add, Nat.cast_one] at g
  rw [← g, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem grid_bound {M : ℝ} (hq : 1 < q) (hm : 0 ≤ M)
    (h : ∀ i, ‖prefixSum χ i‖ ≤ M) (n : ℕ) :
    ‖∑ j ∈ Finset.range q, (triangleSin n (angleGrid q j) : ℂ) * χ j‖ ≤
      ((n:ℝ)+1) * (2*Real.pi) * M := by
  let f := fun j => (triangleSin n (angleGrid q j) : ℂ)
  have eq := Finset.sum_range_by_parts f (fun j => χ j) (q+1)
  simp only [smul_eq_mul, Nat.add_sub_cancel] at eq
  rw [Finset.sum_range_succ, show f q = 0 by simp [f, triangle_end],
    zero_mul, zero_mul, add_zero, zero_sub] at eq
  change ‖∑ j ∈ Finset.range q, f j * χ j‖ ≤ _
  rw [eq, norm_neg]
  apply le_trans (norm_sum_le _ _)
  apply le_trans _ (mul_le_mul_of_nonneg_right (triangle_variation n q) hm)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  let : Fact (1 < q) := ⟨hq⟩
  have e : ∑ j ∈ Finset.range (i+1), χ j = prefixSum χ i := by
    rw [Finset.sum_range_succ', prefixSum, ← Finset.Ico_add_one_right_eq_Icc,
      Finset.sum_Ico_eq_sum_range]
    simp [Nat.add_comm, MulChar.map_zero]
  rw [norm_mul, e]
  dsimp [f]
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

theorem paley_lower (hq : 1 < q) (hc : χ.IsPrimitive) (ho : χ.Odd) (n : ℕ)
    (h : ∀ p : ℕ, p.Prime → p ≤ n → χ p = 1) {M : ℝ}
    (hm : ∀ i, ‖prefixSum χ i‖ ≤ M) :
    (Real.log ((n:ℝ)+1) - 1) * Real.sqrt q ≤ 2*Real.pi*M := by
  have a := congrArg norm (paley_identity hc ho n h)
  rw [norm_mul, Complex.norm_I, one_mul, norm_mul, primitive_magnitude hc,
    Complex.norm_real, Real.norm_eq_abs] at a
  have b := grid_bound hq ((norm_nonneg _).trans (hm 0)) hm n
  rw [a] at b
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)+1 by positivity)
  rw [← mul_assoc, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right ((triangle_log n).trans (le_abs_self _))
    (Real.sqrt_nonneg _)).trans b

end EffectiveCharacterSumsAndLinnik
