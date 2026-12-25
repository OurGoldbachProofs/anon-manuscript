module

public import GRHApplications.Circle
public import GRHPillars.ArGrid

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHApplications
noncomputable section
open GRHPillars Finset

open scoped ComplexConjugate
open MeasureTheory

theorem phase_plus (u v : ℝ) : phase (u + v) = phase u * phase v := by
  rw [phase, Complex.ofReal_add, mul_add, Complex.exp_add, phase, phase]

theorem phase_integer (k : ℤ) : phase k = 1 := by
  rw [phase, Complex.ofReal_intCast, mul_comm, Complex.exp_int_mul_two_pi_mul_I]

theorem phase_conj (u : ℝ) : conj (phase u) = phase (-u) := by
  rw [phase, ← Complex.exp_conj, phase]
  simp [mul_neg, map_ofNat]

theorem phase_cont : Continuous phase := by unfold phase; fun_prop

theorem freq_cont (n : ℕ) : Continuous (fun x : ℝ => phase (n * x)) :=
  phase_cont.comp (continuous_const.mul continuous_id)

theorem orthogonal_phase (n m : ℕ) :
    (∫ x in (0:ℝ)..1, phase (n*x) * conj (phase (m*x))) =
      if n = m then (1:ℂ) else 0 := by
  by_cases h : n = m
  · subst m
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, Ar.norm_phase]
  rw [ite_eq_right h]
  let t := (n:ℤ) - m
  let c : ℂ := t * (2 * Real.pi * Complex.I)
  have ht : t ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
  have hc : c ≠ 0 := by
    unfold c
    exact mul_ne_zero (Int.cast_ne_zero.mpr ht)
      (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero)
  have he (x : ℝ) : phase (n*x) * conj (phase (m*x)) = Complex.exp (c * x) := by
    rw [phase_conj, ← phase_plus, phase]
    congr 1
    unfold c t
    push_cast
    ring
  simp_rw [he]
  rw [integral_exp_mul_complex hc, Complex.ofReal_one, mul_one, Complex.ofReal_zero,
    mul_zero, Complex.exp_zero, show Complex.exp c = 1 from Complex.exp_int_mul_two_pi_mul_I t,
    sub_self, zero_div]

def poly (s : Finset ℕ) (w : ℕ → ℂ) (x : ℝ) : ℂ := ∑ n ∈ s, w n * phase (n * x)

theorem poly_cont (s : Finset ℕ) (w : ℕ → ℂ) : Continuous (poly s w) :=
  continuous_finsetSum _ (fun n _ => (freq_cont n).const_mul _)

def coeff (f : ℝ → ℂ) (m : ℕ) : ℂ :=
  ∫ x in (0:ℝ)..1, f x * conj (phase (m * x))

theorem coeff_sum {ι : Type} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) (m : ℕ) :
    coeff (fun x => ∑ i ∈ s, f i x) m = ∑ i ∈ s, coeff (f i) m := by
  unfold coeff
  simp_rw [sum_mul]
  exact intervalIntegral.integral_finsetSum fun i hi =>
    ((hf i hi).mul (Complex.continuous_conj.comp (freq_cont m))).intervalIntegrable _ _

theorem coeff_poly (s : Finset ℕ) (w : ℕ → ℂ) (m : ℕ) :
    coeff (poly s w) m = if m ∈ s then w m else 0 := by
  rw [show poly s w = (fun x => ∑ n ∈ s, w n * phase (n * x)) from rfl,
    coeff_sum s (fun n x => w n * phase (n * x)) (fun n _ => (freq_cont n).const_mul _)]
  simp only [coeff, mul_assoc, intervalIntegral.integral_const_mul, orthogonal_phase,
    mul_ite, mul_one, mul_zero, sum_ite_eq']

theorem integral_against_poly (s : Finset ℕ) (w : ℕ → ℂ) (f : ℝ → ℂ)
    (hf : Continuous f) :
    (∫ x in (0:ℝ)..1, f x * conj (poly s w x)) =
      ∑ m ∈ s, conj (w m) * coeff f m := by
  have he (x : ℝ) : f x * conj (poly s w x) =
      ∑ m ∈ s, conj (w m) * (f x * conj (phase (m*x))) := by
    rw [poly, map_sum, mul_sum]
    exact sum_congr rfl fun m _ => by rw [map_mul, mul_left_comm]
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (f := fun m x => conj (w m) * (f x * conj (phase (m*x)))) (fun m _ =>
    ((hf.mul (Complex.continuous_conj.comp (freq_cont m))).const_mul (conj (w m))).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const_mul, coeff]

theorem poly_parseval (s : Finset ℕ) (w : ℕ → ℂ) :
    (∫ x in (0:ℝ)..1, ‖poly s w x‖^2) = ∑ n ∈ s, ‖w n‖^2 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal, Complex.ofReal_sum]
  simp_rw [Complex.sq_norm, ← Complex.mul_conj]
  rw [integral_against_poly s w _ (poly_cont _ _)]
  exact sum_congr rfl fun n hn => by rw [coeff_poly, ite_eq_left hn, mul_comm]

/-- Finite Bessel inequality for the unnormalized exponential basis on [0,1]. -/
theorem coeff_bessel (s : Finset ℕ) (f : ℝ → ℂ) (hf : Continuous f) :
    ∑ m ∈ s, ‖coeff f m‖^2 ≤ ∫ x in (0:ℝ)..1, ‖f x‖^2 := by
  let P := poly s (coeff f)
  have hp : Continuous P := poly_cont _ _
  have he : (∫ x in (0:ℝ)..1, f x * conj (P x)) =
      ((∑ m ∈ s, ‖coeff f m‖^2 : ℝ) : ℂ) := by
    rw [integral_against_poly _ _ _ hf, Complex.ofReal_sum]
    exact sum_congr rfl fun n _ => by rw [mul_comm, Complex.mul_conj, Complex.sq_norm]
  have hb := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
    (f := fun x => f x * conj (P x)) (by norm_num : (0:ℝ) ≤ 1)
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
    (sum_nonneg fun _ _ => sq_nonneg _)] at hb
  simp only [norm_mul, Complex.norm_conj] at hb
  have hi : (∫ x in (0:ℝ)..1, 2 * (‖f x‖ * ‖P x‖)) ≤
      ∫ x in (0:ℝ)..1, ‖f x‖^2 + ‖P x‖^2 := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (((hf.norm.mul hp.norm).const_mul _).intervalIntegrable _ _)
      (((hf.norm.pow 2).add (hp.norm.pow 2)).intervalIntegrable _ _) ?_
    intro x _
    nlinarith only [sq_nonneg (‖f x‖ - ‖P x‖)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    (f := fun x => ‖f x‖ ^ 2) (g := fun x => ‖P x‖ ^ 2)
    ((hf.norm.pow 2).intervalIntegrable _ _) ((hp.norm.pow 2).intervalIntegrable _ _),
    show (∫ x in (0:ℝ)..1, ‖P x‖^2) = ∑ m ∈ s, ‖coeff f m‖^2 from poly_parseval s _] at hi
  linarith only [hb, hi]

end
end GRHApplications
