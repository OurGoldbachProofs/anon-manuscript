import EffectiveCharacterSumsAndLinnik.PaleyLowerBound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace EffectiveCharacterSumsAndLinnik

theorem cosine_telescopes (x : ℝ) (n : ℕ) :
    2*Real.sin (x/2) * (∑ j ∈ Finset.Icc 1 n, Real.cos (j*x)) =
      Real.sin ((n+1/2:ℝ)*x) - Real.sin (x/2) := by
  induction n with
  | zero => simp [div_eq_mul_inv, mul_comm]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    push_cast
    rw [show ((n:ℝ)+1/2)*x = (n+1:ℝ)*x-x/2 by ring,
      show ((n:ℝ)+1+1/2)*x = (n+1:ℝ)*x+x/2 by ring, Real.sin_sub, Real.sin_add]
    ring

theorem sine_telescopes (x : ℝ) (n : ℕ) :
    2*Real.sin (x/2) * (∑ j ∈ Finset.Icc 1 n, Real.sin (j*x)) =
      Real.cos (x/2) - Real.cos ((n+1/2:ℝ)*x) := by
  induction n with
  | zero => simp [div_eq_mul_inv, mul_comm]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    push_cast
    rw [show ((n:ℝ)+1/2)*x = (n+1:ℝ)*x-x/2 by ring,
      show ((n:ℝ)+1+1/2)*x = (n+1:ℝ)*x+x/2 by ring, Real.cos_sub, Real.cos_add]
    ring

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

theorem grid_trig (m : ZMod q) (j : ℕ) :
    Real.cos (angle j m) = Real.cos (j * angleGrid q m.val) ∧
    Real.sin (angle j m) = Real.sin (j * angleGrid q m.val) := by
  have e := grid_phase (q := q) j m.val
  rw [ZMod.natCast_zmod_val, positive_phase, Complex.ext_iff] at e
  simpa only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero, zero_add] using e

theorem grid_sine_nonzero {m : ZMod q} (h : m ≠ 0) :
    2*Real.sin (angleGrid q m.val/2) ≠ 0 := by
  have hp : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hm : (0:ℝ) < m.val := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by
    intro he
    apply h
    apply ZMod.val_injective
    simpa using he))
  have ht : (m.val : ℝ) < q := by exact_mod_cast m.val_lt
  apply ne_of_gt
  apply mul_pos (by norm_num)
  apply Real.sin_pos_of_pos_of_lt_pi
  · unfold angleGrid
    positivity
  · unfold angleGrid
    field_simp
    exact ht

theorem sine_endpoint [Fact (1 < q)] (hc : χ.IsPrimitive) (he : χ.Even) (N : ℕ) :
    (q:ℂ) * prefixSum χ N = gaussSum χ ZMod.stdAddChar *
      ∑ m : ZMod q, χ⁻¹ m * (↑((Real.sin ((N+1/2:ℝ)*angleGrid q m.val) -
        Real.sin (angleGrid q m.val/2))/(2*Real.sin (angleGrid q m.val/2))) : ℂ) := by
  rw [even_fourier hc he]
  apply congrArg (fun v : ℂ => _ * v)
  apply Finset.sum_congr rfl
  intro m _
  by_cases h : m = 0
  · rw [h, MulChar.map_zero, zero_mul, zero_mul]
  rw [← cosine_telescopes, mul_div_cancel_left₀ _ (grid_sine_nonzero h), Complex.ofReal_sum]
  apply congrArg (fun v : ℂ => _ * v)
  exact Finset.sum_congr rfl fun j _ => congrArg Complex.ofReal (grid_trig m j).1

theorem cosine_difference_endpoint [Fact (1 < q)] (hc : χ.IsPrimitive) (ho : χ.Odd) (N : ℕ) :
    (q:ℂ) * prefixSum χ N = gaussSum χ ZMod.stdAddChar *
      ∑ m : ZMod q, χ⁻¹ m * (-(↑((Real.cos (angleGrid q m.val/2) -
        Real.cos ((N+1/2:ℝ)*angleGrid q m.val))/(2*Real.sin (angleGrid q m.val/2))) : ℂ) *
        Complex.I) := by
  rw [odd_fourier hc ho]
  apply congrArg (fun v : ℂ => _ * v)
  apply Finset.sum_congr rfl
  intro m _
  by_cases h : m = 0
  · rw [h, MulChar.map_zero, zero_mul, zero_mul]
  rw [← sine_telescopes, mul_div_cancel_left₀ _ (grid_sine_nonzero h), Complex.ofReal_sum,
    ← Finset.sum_neg_distrib, Finset.sum_mul]
  apply congrArg (fun v : ℂ => _ * v)
  apply Finset.sum_congr rfl
  intro j _
  rw [(grid_trig m j).2]

end EffectiveCharacterSumsAndLinnik
