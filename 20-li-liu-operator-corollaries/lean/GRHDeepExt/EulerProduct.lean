module

public import GRHDeepExt.IharaEuler

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeepExt
noncomputable section
open GRHPillars GRHDeep Filter
open scoped Classical Topology

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- A single conductor logarithm for every cutoff N ≥ 64. The limiting
logarithm is chosen by the ordered Euler factors. -/
theorem euler_log_rate (hg : PrimitiveGRH) (hχ : χ ≠ 1) :
    ∃ z : ℂ, Complex.exp z = χ.LFunction 1 ∧
      Tendsto (fun N : ℕ => ∑ p ∈ Nat.primesLE N, Complex.log (1 - χ p / (p:ℂ))⁻¹)
        atTop (𝓝 z) ∧
      ∀ N : ℕ, 64 ≤ N →
        ‖(∑ p ∈ Nat.primesLE N, Complex.log (1 - χ p / (p:ℂ))⁻¹) - z‖ ≤
          5 * 10^17 * Real.log (3 * (q:ℝ) * N) / Real.sqrt N := by
  obtain ⟨z,hz⟩ := LogL.ordered_limit χ hg hχ
  exact ⟨z,LogL.exp_boundary χ hg hχ hz, LogL.primeLog_tendsto χ hz,
    fun _ hn => Euler.log_error χ hg hχ hz hn⟩

namespace Euler

/-- Control the logarithmic error at the conductor-dependent cutoff. -/
theorem small {L x : ℝ} (hl : 1 ≤ L) (hx : 10^40 * L^2 ≤ x) :
    64 ≤ x ∧ 5 * 10^17 * (L + Real.log x) / Real.sqrt x ≤ 1 := by
  have h2 : (10:ℝ)^40 ≤ x := by
    exact (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl)).trans hx
  have hp : 0 < x := by linarith only [h2]
  have hs : 10^20 * L ≤ Real.sqrt x := by
    apply (Real.le_sqrt (by positivity) hp.le).mpr
    exact (show (10^20 * L)^2 = 10^40 * L^2 by ring).trans_le hx
  have h := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt x / 10^20 by positivity)
  rw [Real.log_div (by positivity) (by positivity), Real.log_sqrt hp.le, Real.log_pow] at h
  have ht := Real.log_le_log (by norm_num : (0:ℝ) < 10) (by norm_num : (10:ℝ) ≤ 2^4)
  rw [Real.log_pow] at ht
  push_cast at h ht
  refine ⟨by linarith only [h2], (div_le_one (by positivity)).mpr ?_⟩
  linarith only [hs,hl,h,ht,Real.log_two_lt_d9]

theorem relative (hg : PrimitiveGRH) (hχ : χ ≠ 1) (N : ℕ) (hN : 64 ≤ N)
    (hb : 5 * 10^17 * Real.log (3 * (q:ℝ) * N) / Real.sqrt N ≤ 1) :
    ‖(χ.LFunction 1)⁻¹ * (∏ p ∈ Nat.primesLE N, (1 - χ p / (p:ℂ))⁻¹) - 1‖ ≤
      10^18 * Real.log (3 * (q:ℝ) * N) / Real.sqrt N := by
  obtain ⟨z,he,_,hz⟩ := euler_log_rate χ hg hχ
  have ht := hz N hN
  rw [← he, ← LogL.exp_primeLog, mul_comm, ← div_eq_mul_inv, ← Complex.exp_sub]
  exact (Complex.norm_exp_sub_one_le (ht.trans hb)).trans
    ((mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

theorem floor_cost {N : ℕ} {x : ℝ} (hn : 64 ≤ (N:ℝ)) (h₁ : (N:ℝ) ≤ x)
    (h₂ : x ≤ 2*N) :
    10^18 * Real.log (3 * (q:ℝ) * N) / Real.sqrt N ≤
      2 * 10^18 * Real.log (3 * (q:ℝ) * x) / Real.sqrt x := by
  have hp : 0 < (N:ℝ) := by linarith
  have hpx : 0 < x := hp.trans_le h₁
  have hq : (1:ℝ) ≤ q := by exact_mod_cast Nat.pos_of_neZero q
  have hl : 1 ≤ Real.log (3 * (q:ℝ) * x) := one_le_log (by nlinarith only [hn.trans h₁,hq])
  have hs : Real.sqrt x ≤ 2 * Real.sqrt N := by
    apply (Real.sqrt_le_iff).mpr
    rw [mul_pow, Real.sq_sqrt hp.le]
    exact ⟨by positivity, by linarith⟩
  calc
    _ = 2 * 10^18 * Real.log (3 * (q:ℝ) * N) / (2 * Real.sqrt N) := by ring
    _ ≤ _ := by gcongr

end Euler

/-- Effective relative error for every real cutoff above an explicit
square of the logarithm of the modulus. -/
theorem euler_product_ratio (hg : PrimitiveGRH) (hχ : χ ≠ 1) (x : ℝ)
    (hx : 2 * 10^40 * Real.log (3 * (q:ℝ))^2 ≤ x) :
    ‖(χ.LFunction 1)⁻¹ * (∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - χ p / (p:ℂ))⁻¹) - 1‖ ≤
      2 * 10^18 * Real.log (3 * (q:ℝ) * x) / Real.sqrt x := by
  have hq : (1:ℝ) ≤ q := by exact_mod_cast Nat.pos_of_neZero q
  have hl : 1 ≤ Real.log (3 * (q:ℝ)) :=
    (by linarith [Real.log_three_gt_d9] : 1 ≤ Real.log 3).trans
      (Real.log_le_log (by norm_num) (by linarith))
  have hs : 1 ≤ Real.log (3 * (q:ℝ))^2 := one_le_pow₀ hl
  have hnn : 10^40 * Real.log (3 * (q:ℝ))^2 ≤ (⌊x⌋₊:ℝ) := by
    linarith only [hs,hx,Nat.lt_floor_add_one x]
  obtain ⟨hn,hb⟩ := Euler.small hl hnn
  rw [← Real.log_mul (by positivity) (by positivity)] at hb
  refine (Euler.relative χ hg hχ _ (by exact_mod_cast hn) hb).trans
    (Euler.floor_cost hn (Nat.floor_le (by linarith only [hs,hx])) ?_)
  linarith only [hn,Nat.lt_floor_add_one x]

/-- Absolute approximation, with the scale of L(1,χ) kept on the right. -/
theorem euler_product_error (hg : PrimitiveGRH) (hχ : χ ≠ 1) (x : ℝ)
    (hx : 2 * 10^40 * Real.log (3 * (q:ℝ))^2 ≤ x) :
    ‖(∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - χ p / (p:ℂ))⁻¹) - χ.LFunction 1‖ ≤
      ‖χ.LFunction 1‖ * (2 * 10^18 * Real.log (3 * (q:ℝ) * x) / Real.sqrt x) := by
  have h := mul_le_mul_of_nonneg_left (euler_product_ratio χ hg hχ x hx)
    (norm_nonneg (χ.LFunction 1))
  rwa [← norm_mul, mul_sub, mul_inv_cancel_left₀ (χ.LFunction_apply_one_ne_zero hχ),
    mul_one] at h

end
end GRHDeepExt
