module

public import GRHSynthesis.ExponentialZeta

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHSynthesis
noncomputable section
open Complex HurwitzZeta DirichletCharacter

variable {q : ℕ} [NeZero q]

/-- First generalized Bernoulli number, with the zero summand omitted by the
character when the modulus is greater than one. -/
def bernoulliOne (ψ : DirichletCharacter ℂ q) : ℂ :=
  ∑ j : ZMod q, ψ j * ((j.val:ℂ) / q - 1/2)

namespace Boundary

theorem antisymmetric {j : ZMod q} (hj : j ≠ 0) :
    expZeta (ZMod.toAddCircle j) 1 - expZeta (ZMod.toAddCircle (-j)) 1 =
    -(2 * (Real.pi:ℂ) * I * ((j.val:ℂ) / q - 1/2)) := by
  rw [exponential_zeta_one j hj, exponential_zeta_one _ (neg_ne_zero.mpr hj), show ∀ a b : ℂ, -a - -b = -(a-b) by intros; ring]
  let z := ZMod.stdAddChar j
  have ha := positive_real (unit_norm j) (nontrivial hj)
  have hb := positive_real (unit_norm (-j)) (nontrivial (neg_ne_zero.mpr hj))
  have h₁ := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (.inl ha))
  have h₂ := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (.inl hb))
  have hq := NeZero.pos q
  have ht : 0 < (j.val:ℝ)/q :=
    div_pos (by exact_mod_cast Nat.pos_of_ne_zero ((ZMod.val_ne_zero j).mpr hj)) (by positivity)
  have hu : (j.val:ℝ)/q < 1 :=
    (div_lt_one (by positivity)).mpr (by exact_mod_cast ZMod.val_lt j)
  have he : 2 * (Real.pi:ℂ) * I * ((j.val:ℂ) / q - 1/2) =
      ((2*Real.pi*((j.val:ℝ)/q - 1/2) : ℝ):ℂ)*I := by push_cast; ring
  congr 1
  apply exp_inj_of_neg_pi_lt_of_le_pi
  · rw [sub_im,log_im,log_im]; linarith
  · rw [sub_im,log_im,log_im]; linarith
  · rw [he,mul_I_im,ofReal_re]; nlinarith [Real.pi_pos]
  · rw [he,mul_I_im,ofReal_re]; nlinarith [Real.pi_pos]
  have h₃ : 1 - ZMod.stdAddChar j ≠ 0 := ne_of_apply_ne re (by rw [zero_re]; exact ha.ne')
  have h₄ : 1 - ZMod.stdAddChar (-j) ≠ 0 := ne_of_apply_ne re (by rw [zero_re]; exact hb.ne')
  rw [exp_sub, exp_log h₃, exp_log h₄, mul_sub, sub_eq_add_neg (2 * (Real.pi:ℂ) * I * _),
    show 2 * (Real.pi:ℂ) * I * (1/2) = Real.pi * I by ring, exp_add, exp_neg_pi_mul_I]
  have hh := phase j
  push_cast at hh
  rw [← hh,div_eq_iff h₄,AddChar.map_neg_eq_inv]
  have hz : ZMod.stdAddChar j ≠ 0 := norm_ne_zero_iff.mp (by rw [unit_norm]; norm_num)
  field_simp
  ring

theorem paired (ψ : DirichletCharacter ℂ q) (hz : ψ 0 = 0)
    (ho : ∀ j : ZMod q, ψ (-j) = -ψ j) :
    ∑ j, ψ j * expZeta (ZMod.toAddCircle j) 1 =
      -((Real.pi:ℂ)*I) * bernoulliOne ψ := by
  let E := fun j : ZMod q => expZeta (ZMod.toAddCircle j) 1
  have hh : ∑ j, ψ j * E (-j) = -(∑ j, ψ j * E j) := by
    rw [← Equiv.sum_comp (Equiv.neg (ZMod q)) (fun j => ψ j * E (-j))]
    simp only [Equiv.neg_apply,neg_neg,ho,neg_mul,Finset.sum_neg_distrib]
  have h : ∑ j, ψ j * (E j - E (-j)) =
      2 * (-((Real.pi:ℂ)*I) * bernoulliOne ψ) := by
    unfold bernoulliOne
    rw [← mul_assoc,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j = 0
    · simp [hj,hz]
    · unfold E
      rw [antisymmetric hj]
      ring
  simp only [mul_sub,Finset.sum_sub_distrib] at h
  rw [hh] at h
  change ∑ j, ψ j * E j = _
  linear_combination h / 2

end Boundary

theorem odd_L_one {χ : DirichletCharacter ℂ q} (hp : χ.IsPrimitive) (ho : χ.Odd) :
    χ.LFunction 1 = (Real.pi:ℂ)*I*gaussSum χ ZMod.stdAddChar / q * bernoulliOne χ⁻¹ := by
  have hn : χ ≠ 1 := fun e => DirichletCharacter.Odd.not_even χ ho (e.symm ▸ even_one)
  have hq : q ≠ 1 := fun e => hn (eq_one_iff_conductor_eq_one.mpr (hp.trans e))
  have h0 := χ⁻¹.map_zero' hq
  have hi := MulChar.mul_apply χ⁻¹ χ (-1)
  have hneg : χ (-1) = -1 := ho
  rw [inv_mul_cancel,MulChar.one_apply isUnit_one.neg,hneg,mul_neg_one] at hi
  have hoi (j : ZMod q) : χ⁻¹ (-j) = -χ⁻¹ j := by
    rw [← neg_one_mul j,map_mul,show χ⁻¹ (-1) = -1 by rw [hi,neg_neg],neg_one_mul]
  have hod (j : ZMod q) : χ (-j) = -χ j := by rw [← neg_one_mul j,map_mul,hneg,neg_one_mul]
  have h := ZMod.LFunction_dft (ZMod.dft ⇑χ) (s := 1) (.inl (by
    rw [hp.fourierTransform_eq_inv_mul_gaussSum,neg_zero,h0,zero_mul]))
  rw [ZMod.dft_dft] at h
  have hl : ZMod.LFunction (fun j => (q:ℂ) • χ (-j)) 1 = -(q:ℂ)*χ.LFunction 1 := by
    unfold DirichletCharacter.LFunction ZMod.LFunction
    rw [← mul_assoc,mul_comm (-(q:ℂ)),mul_assoc,Finset.mul_sum (a := -(q:ℂ))]
    simp only [hod, smul_eq_mul, mul_neg, neg_mul, mul_assoc]
  rw [hl,← Equiv.sum_comp (Equiv.neg (ZMod q))] at h
  have hr : -(q:ℂ)*χ.LFunction 1 =
      gaussSum χ ZMod.stdAddChar * ∑ j, χ⁻¹ j * expZeta (ZMod.toAddCircle j) 1 := by
    rw [h, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Equiv.neg_apply,hp.fourierTransform_eq_inv_mul_gaussSum,neg_neg]
    ring
  rw [Boundary.paired χ⁻¹ h0 hoi] at hr
  rw [div_mul_eq_mul_div,eq_div_iff (by exact_mod_cast (NeZero.ne q))]
  linear_combination -hr

theorem prime_odd_L_one [Fact q.Prime] {χ : DirichletCharacter ℂ q} (ho : χ.Odd) :
    χ.LFunction 1 = (Real.pi:ℂ)*I*gaussSum χ ZMod.stdAddChar / q * bernoulliOne χ⁻¹ := by
  apply odd_L_one _ ho
  exact ((Nat.dvd_prime (Fact.out : q.Prime)).mp χ.conductor_dvd_level).resolve_left
    (fun e => DirichletCharacter.Odd.not_even χ ho ((eq_one_iff_conductor_eq_one.mpr e).symm ▸ even_one))

end
end GRHSynthesis
