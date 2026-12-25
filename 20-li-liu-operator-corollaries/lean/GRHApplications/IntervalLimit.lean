module

public import GRHApplications.SmoothLinnik

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHApplications
noncomputable section
open GRHPillars Finset

open Linnik

/-- At x = q the proposed length would in particular give primes of
order q^(3/2) times a squared logarithm, uniformly in the class. -/
theorem interval_implication {C : ℝ} (hc : 0 < C)
    (h : ∀ (x : ℝ) (q a : ℕ) (h : ℝ), 4 ≤ x → 1 ≤ q → (q:ℝ) ≤ x → a.Coprime q →
      C * (q.totient:ℝ) * Real.sqrt x * Real.log (3*x)^2 ≤ h →
      ∃ p : ℕ, p.Prime ∧ p % q = a % q ∧ x < p ∧ (p:ℝ) ≤ x + h)
    (q a : ℕ) (hq : 4 ≤ q) (ha : a.Coprime q) :
    ∃ p : ℕ, p.Prime ∧ p % q = a % q ∧ q < p ∧
      (p:ℝ) ≤ q + C * (q:ℝ) * Real.sqrt q * Real.log (3 * (q:ℝ))^2 := by
  obtain ⟨p,hp,he,hl,hu⟩ := h q q a _ (by exact_mod_cast hq) (by omega) le_rfl ha le_rfl
  refine ⟨p,hp,he,Nat.cast_lt.mp hl,hu.trans ?_⟩
  gcongr
  exact Nat.totient_le _

/-- For every fixed C the upper-endpoint error in the theta-gap test
already dominates the interval length on all prime moduli q ≥ 4 C², q ≥ 5.
This is an obstruction to that test alone. -/
theorem theta_gap_dominated {C : ℝ} (hc : 0 < C) (q : ℕ) (hp : q.Prime)
    (hq : 5 ≤ q) (hb : 4*C^2 ≤ (q:ℝ)) :
    let h := C * (q.totient:ℝ) * Real.sqrt q * Real.log (3 * (q:ℝ))^2
    h ≤ (q.totient:ℝ) * (8 * (psiConstant + 2) * Real.sqrt (q+h) * Real.log (q+h)^2) := by
  intro h
  have h5 : (5:ℝ) ≤ q := by exact_mod_cast hq
  have ht : (q:ℝ)/2 ≤ q.totient := by
    rw [Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]
    linarith
  have hr : 2*C ≤ Real.sqrt q :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr (by linarith)
  have he : C * Real.sqrt q ≤ q.totient := by
    have hmul := mul_le_mul_of_nonneg_right hr (Real.sqrt_nonneg (q:ℝ))
    rw [Real.mul_self_sqrt (by positivity)] at hmul
    linarith
  have h0 : 0 ≤ h := by unfold h; positivity
  have hy : (q:ℝ) ≤ q + h := le_add_of_nonneg_right h0
  have hl : 1 ≤ Real.log (q + h) := one_le_log (by linarith)
  have h3 := log_three_mul_le (by linarith : (4:ℝ) ≤ q)
  have hl3 : Real.log (3 * (q:ℝ)) ≤ 2 * Real.log (q+h) :=
    h3.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hy) (by norm_num))
  have hl0 : 0 ≤ Real.log (3 * (q:ℝ)) := Real.log_nonneg (by linarith)
  have hh : Real.sqrt h ≤ (q.totient:ℝ) * (2 * Real.log (q+h)) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    calc
      h = (C * Real.sqrt q) * q.totient * Real.log (3 * (q:ℝ))^2 := by unfold h; ring
      _ ≤ (q.totient:ℝ) * q.totient * (2 * Real.log (q+h))^2 := by gcongr
      _ = _ := by ring
  have hd : 2 ≤ 8 * (psiConstant + 2) := by linarith [psiConstant_pos]
  calc
    h = Real.sqrt h * Real.sqrt h := (Real.mul_self_sqrt h0).symm
    _ ≤ ((q.totient:ℝ) * (2 * Real.log (q+h))) * Real.sqrt (q+h) :=
      mul_le_mul hh (Real.sqrt_le_sqrt (by linarith)) (by positivity) (by positivity)
    _ = (q.totient:ℝ) * (2 * Real.sqrt (q+h) * Real.log (q+h)) := by ring
    _ ≤ _ := by
      have hl2 := le_self_pow₀ hl (by decide : (2:ℕ) ≠ 0)
      gcongr

end
end GRHApplications
