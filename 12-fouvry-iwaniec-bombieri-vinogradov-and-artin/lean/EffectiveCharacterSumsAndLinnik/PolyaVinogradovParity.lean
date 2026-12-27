import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveCharacterSumsAndLinnik

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

theorem orthogonal_phase (t : ZMod q) :
    ∑ m : ZMod q, ZMod.stdAddChar (t * m) = if t = 0 then (q : ℂ) else 0 := by
  split_ifs with ht
  · simp [ht, AddChar.map_zero_eq_one]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q ht)

theorem primitive_inversion (h : χ.IsPrimitive) (a : ZMod q) :
    (q : ℂ) * χ a = gaussSum χ ZMod.stdAddChar *
      ∑ m : ZMod q, χ⁻¹ m * ZMod.stdAddChar (-(a * m)) := by
  symm
  rw [Finset.mul_sum]
  have step (m : ZMod q) :
      gaussSum χ ZMod.stdAddChar * (χ⁻¹ m * ZMod.stdAddChar (-(a * m))) =
      ∑ b : ZMod q, χ b * ZMod.stdAddChar ((b - a) * m) := by
    rw [← mul_assoc, mul_comm _ (χ⁻¹ m), ← gaussSum_mulShift_of_isPrimitive _ h,
      gaussSum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    rw [AddChar.mulShift_apply, sub_mul, sub_eq_add_neg, AddChar.map_add_eq_mul, mul_comm m,
      mul_assoc]
  simp_rw [step]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, orthogonal_phase, sub_eq_zero, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_comm (χ a)]

theorem primitive_magnitude (h : χ.IsPrimitive) :
    ‖gaussSum χ ZMod.stdAddChar‖ = Real.sqrt q := by
  have e := primitive_inversion h (-1)
  simp only [neg_one_mul, neg_neg] at e
  change (q : ℂ) * χ (-1) = gaussSum χ ZMod.stdAddChar * gaussSum χ⁻¹ ZMod.stdAddChar at e
  have t := congrArg norm e
  rw [gaussSum_inv_eq_conj] at t
  simp only [norm_mul, Complex.norm_natCast, χ.norm_neg_one, mul_one, one_mul,
    Complex.norm_conj] at t
  exact ((Real.sqrt_eq_iff_mul_self_eq (Nat.cast_nonneg q) (norm_nonneg _)).mpr t).symm

noncomputable def angle (a m : ZMod q) : ℝ := 2 * Real.pi * (a * m).val / q

theorem positive_phase (a m : ZMod q) :
    ZMod.stdAddChar (a * m) = (Real.cos (angle a m) : ℂ) + Real.sin (angle a m) * Complex.I := by
  have e := ZMod.stdAddChar_coe (N := q) (↑(a*m).val)
  rw [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_natCast] at e
  rw [e, Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I]
  unfold angle
  push_cast
  congr 1
  ring

theorem negative_phase (a m : ZMod q) :
    ZMod.stdAddChar (-(a * m)) = (Real.cos (angle a m) : ℂ) - Real.sin (angle a m) * Complex.I := by
  rw [AddChar.map_neg_eq_conj, positive_phase]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, sub_eq_add_neg]

noncomputable def prefixSum (ψ : DirichletCharacter ℂ q) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, ψ n

theorem finite_fourier (h : χ.IsPrimitive) (N : ℕ) :
    (q : ℂ) * prefixSum χ N = gaussSum χ ZMod.stdAddChar *
      ∑ m : ZMod q, χ⁻¹ m * ∑ n ∈ Finset.Icc 1 N, ZMod.stdAddChar (-((n : ZMod q)*m)) := by
  rw [prefixSum, Finset.mul_sum]
  simp_rw [primitive_inversion h, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]

theorem parity_pair (h : χ.IsPrimitive) (a : ZMod q) :
    (q : ℂ) * χ a = gaussSum χ ZMod.stdAddChar *
      ∑ m : ZMod q, χ⁻¹ m * ((ZMod.stdAddChar (-(a*m)) +
        χ⁻¹ (-1) * ZMod.stdAddChar (a*m)) / 2) := by
  rw [primitive_inversion h]
  congr 1
  have e := Equiv.sum_comp (Equiv.neg (ZMod q))
    (fun m => χ⁻¹ m * ZMod.stdAddChar (-(a*m)))
  simp only [Equiv.neg_apply, mul_neg, neg_neg] at e
  have f (m : ZMod q) : χ⁻¹ (-m) = χ⁻¹ (-1) * χ⁻¹ m := by rw [← map_mul, neg_one_mul]
  conv_lhs at e => arg 2; ext m; rw [f m]
  symm
  calc
    _ = ((∑ m : ZMod q, χ⁻¹ m * ZMod.stdAddChar (-(a*m))) +
         (∑ m : ZMod q, χ⁻¹ (-1) * χ⁻¹ m * ZMod.stdAddChar (a*m))) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro m _
      ring
    _ = _ := by rw [e]; ring

theorem even_fourier (h : χ.IsPrimitive) (he : χ.Even) (N : ℕ) :
    (q : ℂ) * prefixSum χ N = gaussSum χ ZMod.stdAddChar *
      ∑ m : ZMod q, χ⁻¹ m * ∑ n ∈ Finset.Icc 1 N, (Real.cos (angle n m) : ℂ) := by
  have hv : χ⁻¹ (-1) = 1 := by rw [← MulChar.star_apply', show χ (-1) = 1 from he, star_one]
  rw [prefixSum, Finset.mul_sum]
  simp_rw [parity_pair h, hv, negative_phase, positive_phase, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  ring

theorem odd_fourier (h : χ.IsPrimitive) (ho : χ.Odd) (N : ℕ) :
    (q : ℂ) * prefixSum χ N = gaussSum χ ZMod.stdAddChar *
      ∑ m : ZMod q, χ⁻¹ m * ∑ n ∈ Finset.Icc 1 N,
        (-(Real.sin (angle n m) : ℂ) * Complex.I) := by
  have hv : χ⁻¹ (-1) = -1 := by
    rw [← MulChar.star_apply', show χ (-1) = -1 from ho, star_neg, star_one]
  rw [prefixSum, Finset.mul_sum]
  simp_rw [parity_pair h, hv, negative_phase, positive_phase, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  ring

end EffectiveCharacterSumsAndLinnik
