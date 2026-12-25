module

/- Ported from GRHClassical (Apache-2.0) with new module paths and namespace. -/

/- Adapted from CentralZeroDensity (Apache-2.0). Reworked for the fourth-power estimate. -/

public import GRHPillars.Interfaces

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHPillars
noncomputable section
open Finset MeasureTheory

namespace Derivative

/-- Multiplication by the index amounts to summing over all suffixes.
The formula also holds for the empty interval. -/
theorem weighted_eq_suffix (f : ℕ → ℂ) (l r : ℕ) :
    ∑ n ∈ Icc l r, (n : ℂ) * f n =
      ∑ j ∈ range r, ∑ n ∈ Icc (max l (j+1)) r, f n := by
  have hs (j : ℕ) : Icc (max l (j+1)) r = (Icc l r).filter (fun n => j < n) := by
    ext n
    simp only [mem_Icc, mem_filter, max_le_iff]
    omega
  simp_rw [hs, sum_filter]
  rw [sum_comm (s := range r)]
  refine sum_congr rfl fun n hn => ?_
  have h : (range r).filter (fun j => j < n) = range n := by
    ext j
    have hnr := (mem_Icc.mp hn).2
    simp only [mem_filter, mem_range]
    omega
  rw [← sum_filter, h, sum_const, card_range, nsmul_eq_mul]

variable {q : ℕ} (χ : DirichletCharacter ℂ q) (l r : ℕ)

/-- Real differentiation with the original positive phase convention.
The chain rule is as in Sampling.lean, lines 34–38 and 147–153. -/
theorem deriv_suffix (β : ℝ) :
    deriv (charPoly χ l r) β =
      2 * Real.pi * Complex.I * ∑ j ∈ range r, charPoly χ (max l (j+1)) r β := by
  have hd (n : ℕ) : HasDerivAt (fun t : ℝ => phase (n*t))
      (phase (n*β) * (2 * Real.pi * Complex.I * n)) β := by
    simpa [phase] using
      ((((hasDerivAt_id' β).const_mul (n:ℝ)).ofReal_comp).const_mul
        (2 * (Real.pi : ℂ) * Complex.I)).cexp
  have hs := HasDerivAt.sum (u := Icc l r) (A := fun n t => charCoeff χ n * phase (n*t))
    (fun n _ => (hd n).const_mul (charCoeff χ n))
  simp only [sum_fn] at hs
  unfold charPoly
  rw [hs.deriv, ← weighted_eq_suffix (fun n => charCoeff χ n * phase (n*β)), Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem continuous_sq : Continuous (fun β : ℝ => ‖charPoly χ l r β‖ ^ 2) := by
  unfold charPoly phase
  fun_prop

theorem continuous_d (X : ℝ) :
    Continuous (fun β : ℝ => ‖deriv (charPoly χ l r) β / (X : ℂ)‖ ^ 2) := by
  simp_rw [deriv_suffix]
  unfold charPoly phase
  fun_prop

theorem point {X : ℝ} (hx : 0 < X) (β : ℝ) :
    ‖deriv (charPoly χ l r) β / (X:ℂ)‖ ^ 2 ≤
      ((2 * Real.pi / X)^2 * r) * ∑ j ∈ range r, ‖charPoly χ (max l (j+1)) r β‖ ^ 2 := by
  let f := fun j : ℕ => charPoly χ (max l (j+1)) r β
  have hs : ‖∑ j ∈ range r, f j‖ ^ 2 ≤ (r : ℝ) * ∑ j ∈ range r, ‖f j‖ ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    simpa only [card_range] using
      sq_sum_le_card_mul_sum_sq (s := range r) (f := fun j => ‖f j‖)
  rw [deriv_suffix, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_ofNat, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hx]
  refine le_trans ?_ (le_of_eq (mul_assoc ((2 * Real.pi / X)^2) (r : ℝ) _).symm)
  rw [mul_div_right_comm, mul_pow]
  exact mul_le_mul_of_nonneg_left hs (sq_nonneg _)

theorem integral_d {X Δ K : ℝ} (hx : 0 < X) (hr : (r:ℝ) ≤ 2 * X)
    (hΔ : 0 ≤ Δ) (hK : 0 ≤ K) (hb : ∀ j : ℕ,
      (∫ β in -Δ..Δ, ‖charPoly χ (max l (j+1)) r β‖ ^ 2) ≤ K) :
    (∫ β in -Δ..Δ, ‖deriv (charPoly χ l r) β / (X:ℂ)‖ ^ 2) ≤
      (4 * Real.pi)^2 * K := by
  let f := fun (j : ℕ) (β : ℝ) => ‖charPoly χ (max l (j+1)) r β‖ ^ 2
  let A := (2 * Real.pi / X)^2 * r
  have hA : 0 ≤ A := by unfold A; positivity
  have hf (j : ℕ) : Continuous (f j) := continuous_sq χ _ _
  have hc := (continuous_finsetSum (range r) (fun j _ => hf j)).const_mul A
  refine (intervalIntegral.integral_mono_on (neg_le_self hΔ)
    ((continuous_d χ l r X).intervalIntegrable _ _) (hc.intervalIntegrable _ _)
    (fun β _ => point χ l r hx β)).trans ?_
  change (∫ β in -Δ..Δ, A * ∑ j ∈ range r, f j β) ≤ _
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
    (fun j _ => (hf j).intervalIntegrable _ _)]
  have hs : (∑ j ∈ range r, ∫ β in -Δ..Δ, f j β) ≤ ∑ _ ∈ range r, K :=
    sum_le_sum fun j _ => hb j
  rw [sum_const, card_range, nsmul_eq_mul] at hs
  refine (mul_le_mul_of_nonneg_left hs hA).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hK
  unfold A
  calc
    _ ≤ (2 * Real.pi / X)^2 * (2 * X) * (2 * X) := by gcongr
    _ = _ := by field_simp; ring

end Derivative

open GRHPillars.Derivative in
theorem charEnergy_of_value (h : ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ), 8 ≤ X →
    ∀ (l r q : ℕ) [NeZero q], X/4 ≤ l → (r:ℝ) ≤ 2*X → (q:ℝ) ≤ X →
    ∀ (χ : DirichletCharacter ℂ q) (Δ : ℝ), 1/X ≤ Δ → Δ ≤ 1/2 →
    (∫ β in -Δ..Δ, ‖charPoly χ l r β‖^2) ≤ C * Real.log (3*X)^4 * X * Δ) :
    CharEnergyFour := by
  obtain ⟨C, hC, hc⟩ := h
  refine ⟨(1 + (4 * Real.pi)^2) * C, by positivity, ?_⟩
  intro X hX l r q _ hl hr hq χ Δ hlo hhi
  have hx : 0 < X := by linarith
  have hd : 0 ≤ Δ := le_trans (by positivity) hlo
  have hsum := hc X hX l r q hl hr hq χ Δ hlo hhi
  have hder := integral_d χ l r (K := C * Real.log (3*X)^4 * X * Δ) hx hr hd (by positivity)
    (fun j => hc X hX _ r q (hl.trans (Nat.cast_le.mpr (le_max_left l (j+1)))) hr hq χ Δ hlo hhi)
  rw [intervalIntegral.integral_add ((continuous_sq χ l r).intervalIntegrable _ _)
    ((continuous_d χ l r X).intervalIntegrable _ _)]
  exact (add_le_add hsum hder).trans_eq (by ring)

end
end GRHPillars
