module
public import EffectiveModularCurvesAndIsogenies.HeightConventions

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace EffectiveModularCurvesAndIsogenies
open Real

theorem reflected_period {x y q : ℝ} (hx : 0 < x) (hy : 0 < y) (hq : 0 < q)
    (hs : 1-x = y) (hsin : sin (π*x) = √q/2) :
    log (Gamma x) + log (Gamma y) = log (2*π) - log q/2 := by
  have h := Gamma_mul_Gamma_one_sub x
  rw [hs,hsin] at h
  rw [← log_mul (Gamma_pos_of_pos hx).ne' (Gamma_pos_of_pos hy).ne',h,
    div_div_eq_mul_div, mul_comm π, log_div (by positivity) (by positivity),
    log_sqrt hq.le]

theorem hexagonal_height {χ : ℕ → ℤ} {L : ℂ → ℂ} {del : ℝ}
    (h : CMHeightFormula 3 1 6 χ L del) (a : χ 1 = 1) (b : χ 2 = -1) :
    del = -log (3 * Gamma (1/3)^6 / (2*π)^3)/2 ∧ del < 0 := by
  have t : gammaSum 3 χ = log (Gamma (1/3)) - log (Gamma (2/3)) := by
    rw [gammaSum, Finset.sum_Ico_eq_sum_range]
    norm_num [Finset.sum_range_succ,a,b,sub_eq_add_neg]
  have he := cm_gamma_formula h
  rw [t] at he
  push_cast at he
  have he' : del = log 3 / 4 - 3/2 * (log (Gamma (1/3)) - log (Gamma (2/3))) := by
    rw [he]; ring
  refine ⟨?_,he'.trans_lt equianharmonic_sign⟩
  have hp := reflected_period (x:=1/3) (y:=2/3) (q:=3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by rw [← mul_div_assoc, mul_one, sin_pi_div_three])
  have hg : 0 < Gamma (1/3) := Gamma_pos_of_pos (by norm_num)
  rw [log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow]
  push_cast
  linarith only [hp,he']

theorem square_height {χ : ℕ → ℤ} {L : ℂ → ℂ} {del : ℝ}
    (h : CMHeightFormula 4 1 4 χ L del) (a : χ 1 = 1) (b : χ 2 = 0) (c : χ 3 = -1) :
    del = log (2*π) - 2*log (Gamma (1/4)) ∧ del < 0 := by
  have t : gammaSum 4 χ = log (Gamma (1/4)) - log (Gamma (3/4)) := by
    rw [gammaSum, Finset.sum_Ico_eq_sum_range]
    norm_num [Finset.sum_range_succ,a,b,c,sub_eq_add_neg]
  have he := cm_gamma_formula h
  rw [t] at he
  push_cast at he
  have he' : del = log 4 / 4 - (log (Gamma (1/4)) - log (Gamma (3/4))) := by
    rw [he]; ring
  refine ⟨?_,he'.trans_lt lemniscatic_sign⟩
  have hp := reflected_period (x:=1/4) (y:=3/4) (q:=2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by rw [← mul_div_assoc, mul_one, sin_pi_div_four])
  have hl : log 4 = 2*log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
    norm_num
  linarith only [hp,he',hl]

#print axioms reflected_period
#print axioms hexagonal_height
#print axioms square_height
end EffectiveModularCurvesAndIsogenies
