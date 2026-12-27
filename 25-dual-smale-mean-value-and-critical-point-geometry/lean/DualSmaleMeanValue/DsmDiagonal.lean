module
public import DualSmaleMeanValue.DsmCoincidence

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
noncomputable section
open Polynomial Complex
open scoped ComplexConjugate
namespace DualSmaleMeanValue

/-- There are n free reciprocals after one critical point has been fixed. -/
def diag (n : ℕ) (u : ℂ) : ℂ :=
  area ((1-X) * (1-C u*X)^n)

lemma diag_identity (n : ℕ) (u : ℂ) :
    ((n:ℂ)+1)*((n:ℂ)+2)*u^2*diag n u =
    ((n:ℂ)+2)*u - 1 + (1-u)^(n+2) := by
  have e : u * diag n u = area ((1-C u*X)^(n+1)) -
      (1-u)*area ((1-C u*X)^n) := by
    rw [diag, ← area_scale, ← area_scale, ← map_sub, pow_succ', map_sub C, map_one]
    congr 1
    ring
  have e1 := area_power u n
  have e2 := area_power u (n+1)
  rw [Nat.cast_succ] at e2
  rw [pow_succ (1-u) (n+1)] at e2 ⊢
  linear_combination ((n:ℂ)+1)*((n:ℂ)+2)*u * e +
    ((n:ℂ)+1) * e2 - ((n:ℂ)+2)*(1-u) * e1

lemma area_one_minus : area (1-X) = 1/2 := by
  have h := area_at_one 1
  norm_num only [Nat.cast_one, one_add_one_eq_two, pow_one] at h
  linear_combination h/2

lemma diag_zero (n : ℕ) : diag n 0 = 1/2 := by simp [diag,area_one_minus]
lemma diag_one (n : ℕ) : ((n:ℂ)+2)*diag n 1 = 1 := by
  have h := area_at_one (n+1)
  rw [diag, map_one, one_mul, ← pow_succ']
  push_cast at h
  linear_combination h

lemma diag_variation (m : ℕ) :
    area ((1-X) * (-X * (1-X)^m)) ≠ 0 := by
  have e : (1-(X:ℂ[X])) * (-X * (1-X)^m) = (1-X)^(m+2) - (1-X)^(m+1) := by ring
  rw [e, map_sub]
  intro he
  have h1 := area_at_one (m+1)
  have h2 := area_at_one (m+2)
  push_cast at h1 h2
  have h : (1:ℂ) = 0 := by
    linear_combination ((m:ℂ)+2) * h2 - ((m:ℂ)+3) * h1 -
      ((m:ℂ)+2)*((m:ℂ)+3)*he
  exact one_ne_zero h

def scaled (n : ℕ) (u : ℂ) := ((n:ℂ)+2)*diag n u

lemma diag_support_edge {n : ℕ} (hn : 0 < n) {w : ℂ} (hw : w.re = normSq w)
    (he : w ≠ 1) : 1 < (scaled n w).re := by
  by_cases hw0 : w = 0
  · subst w
    have nn : (0:ℝ) < n := by exact_mod_cast hn
    norm_num [scaled, diag_zero]
    linarith
  have hv : w⁻¹.re = 1 := by rw [inv_re, hw, div_self (normSq_pos.mpr hw0).ne']
  have hlt : ‖1-w‖ < 1 := by
    have h : ‖1-w‖^2 < 1 := by
      rw [Complex.sq_norm, normSq_sub, normSq_one, one_mul, conj_re, hw]
      linarith [normSq_pos.mpr hw0]
    nlinarith
  let E := (w⁻¹-1)^2 * (1-w)^n
  have hE : ‖E‖ < w⁻¹.im ^ 2 := by
    have ne : w⁻¹-1 ≠ 0 := sub_ne_zero.mpr (by simpa using he)
    have t := mul_lt_mul_of_pos_left (pow_lt_one₀ (norm_nonneg _) hlt hn.ne')
      (pow_pos (norm_pos_iff.mpr ne) 2)
    rw [mul_one] at t
    have h : ‖w⁻¹-1‖^2 = w⁻¹.im ^ 2 := by
      rw [Complex.sq_norm, normSq_apply, sub_re, hv, one_re, sub_im, one_im]
      ring
    unfold E
    rw [norm_mul, norm_pow, norm_pow]
    exact t.trans_eq h
  have eq : ((n:ℂ)+1)*scaled n w =
      ((n:ℂ)+2)*w⁻¹ - w⁻¹*w⁻¹ + E := by
    dsimp only [E,scaled]
    field_simp
    linear_combination diag_identity n w
  have H := congrArg Complex.re eq
  simp only [mul_re, add_re, sub_re, add_im, natCast_re, natCast_im, one_im, one_re,
    show (2:ℂ).im = 0 by norm_num, show (2:ℂ).re = 2 by norm_num, hv, zero_add, zero_mul, sub_zero] at H
  have h : (n:ℝ)+1 < ((n:ℝ)+1)*(scaled n w).re := by
    linarith [(neg_le_abs E.re).trans_lt ((abs_re_le_norm E).trans_lt hE)]
  exact lt_of_mul_lt_mul_left (by simpa using h :
    ((n:ℝ)+1)*1 < ((n:ℝ)+1)*(scaled n w).re) (by positivity)

lemma scaled_diff (n : ℕ) : Differentiable ℂ (scaled n) := by
  obtain ⟨p,_,e,_⟩ := diagonal 1 (-X) n (times area (1-X))
  have h : scaled n = fun z => ((n:ℂ)+2)*p.eval z := by
    funext z
    rw [e, times_apply, lin, mul_neg, ← sub_eq_add_neg, scaled, diag]
  rw [h]
  exact p.differentiable.const_mul _

#print axioms diag_identity
#print axioms area_one_minus
#print axioms diag_zero
#print axioms diag_one
#print axioms diag_variation
#print axioms diag_support_edge
#print axioms scaled_diff

end DualSmaleMeanValue
