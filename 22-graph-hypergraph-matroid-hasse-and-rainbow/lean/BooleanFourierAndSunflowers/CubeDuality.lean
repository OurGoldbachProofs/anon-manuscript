module
public import BooleanFourierAndSunflowers.CubeBonami

@[expose] public noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace BooleanFourierAndSunflowers.Cube
open Finset
variable {n : ℕ}

def moment (f : Signal n) := avg fun x => |f x| ^ ((4:ℝ)/3)

theorem moment_nn (f : Signal n) : 0 ≤ moment f := avg_nn fun _ => by positivity

theorem holder_four (f g : Signal n) (h : 0 ≤ avg fun x => f x * g x) :
    (avg fun x => f x * g x)^4 ≤ fourth f * moment g ^ 3 := by
  have hc : Real.HolderConjugate 4 (4/3) := by rw [Real.holderConjugate_iff]; norm_num
  have h₁ := Real.inner_le_Lp_mul_Lq univ f g hc
  unfold avg at h
  rw [le_div_iff₀ (by positivity), zero_mul] at h
  have h₀ := h
  have ht := pow_le_pow_left₀ h₀ h₁ 4
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity),
    ← Real.rpow_mul_natCast (by positivity),
    show (1:ℝ)/4 * ↑(4:ℕ) = 1 by norm_num,
    show (1:ℝ)/(4/3) * ↑(4:ℕ) = ↑(3:ℕ) by norm_num,
    Real.rpow_one, Real.rpow_natCast] at ht
  have hp (x : ℝ) : |x| ^ (4:ℝ) = x^4 := by
    rw [show (4:ℝ) = ↑(4:ℕ) by norm_num, Real.rpow_natCast, show 4 = 2*2 from rfl,
      pow_mul, sq_abs, ← pow_mul]
  simp only [hp] at ht
  unfold fourth moment avg
  rw [div_pow, div_pow, div_mul_div_comm, ← pow_succ']
  exact div_le_div_of_nonneg_right ht (by positivity)

theorem dual_pair (r : ℝ) (f : Signal n) :
    avg (fun x => noise r (noise r f) x * f x) = mass (noise r f) := by
  rw [planch, parseval]
  simp only [coef_noise]
  exact sum_congr rfl fun _ _ => by ring

theorem dual_squared {r : ℝ} (hr : 3*r^2 ≤ 1) (f : Signal n) :
    mass (noise r f)^2 ≤ moment f ^ 3 := by
  have h := holder_four _ _ ((dual_pair r f).symm ▸ mass_nn (noise r f) :
    0 ≤ avg fun x => noise r (noise r f) x * f x)
  rw [dual_pair] at h
  have k := h.trans (mul_le_mul_of_nonneg_right (contract hr _) (pow_nonneg (moment_nn f) 3))
  rcases (sq_nonneg (mass (noise r f))).eq_or_lt with e|e
  · rw [← e]
    exact pow_nonneg (moment_nn _) _
  · apply le_of_mul_le_mul_left _ e
    convert k using 1
    ring

theorem dual_norm {r : ℝ} (hr : |r| ≤ 1 / Real.sqrt 3) (f : Signal n) :
    norm2 (noise r f) ≤ moment f ^ ((3:ℝ)/4) := by
  have hu := pow_le_pow_left₀ (abs_nonneg _) (show |r| ≤ threshold from hr) 2
  rw [sq_abs, radius] at hu
  have h := dual_squared (r := r) (by linarith only [hu]) f
  rw [norm2, Real.sqrt_le_iff]
  refine ⟨Real.rpow_nonneg (moment_nn f) _, le_of_sq_le_sq ?_ (sq_nonneg _)⟩
  rw [← pow_mul, ← Real.rpow_mul_natCast (moment_nn f),
    show (3:ℝ)/4 * ↑(2*2:ℕ) = ↑(3:ℕ) by norm_num, Real.rpow_natCast]
  exact h

theorem critical_dual (f : Signal n) :
    (∑ s, (coef f s)^2 / 3^s.card) ≤ moment f * Real.sqrt (moment f) := by
  have hm := moment_nn f
  have h := dual_squared (r := threshold) (by rw [radius]; norm_num) f
  have e : (∑ s, (coef f s)^2 / 3^s.card) = mass (noise threshold f) := by
    rw [parseval]
    apply sum_congr rfl
    intro t _
    rw [coef_noise, mul_pow, ← pow_mul, mul_comm t.card, pow_mul, radius, div_pow, one_pow]
    ring
  rw [e]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt hm, ← pow_succ]
  exact h

theorem level_bound (f : Signal n) (k : ℕ) :
    (∑ s : Index n with s.card = k, (coef f s)^2) ≤
      3^k * (moment f * Real.sqrt (moment f)) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (critical_dual f) (by positivity : 0 ≤ (3:ℝ)^k))
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun t : Index n => t.card = k) univ)
    fun _ _ _ => by positivity)
  apply le_of_eq
  refine sum_congr rfl fun t ht => ?_
  rw [(mem_filter.mp ht).2]
  field_simp

end BooleanFourierAndSunflowers.Cube
