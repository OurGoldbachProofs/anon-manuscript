module

/- The variation and inversion arguments adapt GRHApplications.SmoothEstimate,
   SmoothRamp and GRHDeepExt.IharaPrefix (Apache-2.0). -/
public import GRHApplications.SmoothRamp

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHApex
noncomputable section
open GRHPillars GRHPillars.Sharp GRHApplications.Smooth
open scoped Classical

namespace Ankeny

variable {q : ℕ} [NeZero q] {X Y : ℝ}

/-- The smoothing width is fixed relative to X. The height estimate can
use any Y dominating both the conductor modulus and X. -/
theorem variation (hg : PrimitiveGRH) (χ : DirichletCharacter ℂ q)
    (hX : 8 ≤ X) (hY : X ≤ Y) (hq : (q:ℝ) ≤ Y) :
    (∫ t : ℝ, ‖spectrum X (B χ X) t - spectrum X (B χ X) (t+gap X)‖) ≤
      4 * variationCost * L Y := by
  let A := spectrum X (B χ X)
  have hc : Continuous A := cont_wide hX (cont_B hg χ hX)
  have hi : MeasureTheory.Integrable A := integrable_wide hg χ hX
  have hm := localCost_pos
  have hy : 0 < L Y := zero_lt_one.trans_le (one_L (hX.trans hY))
  have hc' : Continuous (fun t => ‖A t - A (t+gap X)‖) :=
    (hc.sub (hc.comp (continuous_id.add continuous_const))).norm
  refine (weighted_variation (A := localCost * (13 * L Y)) (le_refl (8:ℝ)) (by positivity) _
    hc' (fun _ => norm_nonneg _) (hi.sub (hi.comp_add_right (gap X))).norm ?_).trans ?_
  · intro a
    exact (wide_local hg χ hX a).trans
      ((mul_le_mul_of_nonneg_left (env_height le_rfl (hX.trans hY) hq a) hm.le).trans_eq
        (by ring))
  · have he : L 8 ≤ 4 := by
      refine (Real.log_le_log (by norm_num : (0:ℝ) < 3*8)
        (by norm_num : (3:ℝ)*8 ≤ 2^5)).trans ?_
      rw [Real.log_pow]
      push_cast
      linarith [Real.log_two_lt_d9]
    exact (mul_le_mul_of_nonneg_left he
      (by positivity : 0 ≤ 32 * (localCost * (13 * L Y)))).trans_eq (by unfold variationCost; ring)

/-- A ramp equal to one up to X and zero from 2X onwards, with main
term 3X/2 for the principal character even when q exceeds X. -/
theorem smoothed (hg : PrimitiveGRH) (χ : DirichletCharacter ℂ q)
    (hX : 8 ≤ X) (hY : X ≤ Y) (hq : (q:ℝ) ≤ Y) :
    ‖(∑' n, twist χ n * ramp X X n) -
      (if χ = 1 then (1:ℂ) else 0) * ((X + X/2 : ℝ) : ℂ)‖ ≤
      4 * 10^15 * Real.sqrt X * L Y := by
  have hx : X ∈ Set.Icc (X/8) (2*X) := ⟨by linarith, by linarith⟩
  rw [ramp_formula hg χ hX (by linarith), add_sub_cancel_left]
  refine (synth_difference hX (integrable_wide hg χ hX) hx (by linarith)).trans ?_
  have hpow : X^(line X) ≤ 15 * Real.sqrt X := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    linarith [pow_cost hX hx]
  have hv := variation hg χ hX hY hq
  have hl : 0 < L Y := zero_lt_one.trans_le (one_L (hX.trans hY))
  have hc := variationCost_pos
  calc
    _ ≤ 48 * (4 * variationCost * L Y) * (15 * Real.sqrt X) := by gcongr
    _ = (48 * 4 * variationCost * 15) * Real.sqrt X * L Y := by ring
    _ ≤ _ := by
      have h := psiConstant_le
      unfold psiConstant prefixCost at h
      gcongr ?_ * _ * _
      linarith

open ArithmeticFunction

omit [NeZero q] in
/-- If all small unit primes are in the kernel, then the smoothed
coefficients agree term by term. Nonunits vanish on both sides. -/
theorem agree (χ : DirichletCharacter ℂ q) (hX : 0 ≤ X)
    (h : ∀ p : ℕ, p.Prime → (p:ℝ) ≤ 2 * X → χ p ≠ 0 → χ p = 1) :
    (∑' n, twist χ n * ramp X X n) =
      ∑' n, twist (1 : DirichletCharacter ℂ q) n * ramp X X n := by
  refine tsum_congr fun n => ?_
  rcases le_total (n:ℝ) (2 * X) with hn | hn
  · by_cases hm : vonMangoldt n = 0
    · simp [twist, hm]
    obtain ⟨p,j,hp,hj,rfl⟩ := (isPrimePow_nat_iff n).mp (vonMangoldt_ne_zero_iff.mp hm)
    have he : χ p = (1 : DirichletCharacter ℂ q) p := by
      by_cases hu : IsUnit (p : ZMod q)
      · rw [MulChar.one_apply hu]
        exact h p hp ((Nat.cast_le.mpr (le_self_pow₀ hp.one_le hj.ne')).trans hn)
          (MulChar.apply_ne_zero_iff.mpr hu)
      · rw [MulChar.map_nonunit _ hu, MulChar.map_nonunit _ hu]
    rw [twist, twist, Nat.cast_pow, map_pow χ, map_pow (1 : DirichletCharacter ℂ q), he]
  · rw [ramp_zero hn hX, mul_zero, mul_zero]

/-- Separate the two ramp estimates by comparing their main terms. -/
theorem separate (hg : PrimitiveGRH) (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hX : 8 ≤ X) (hY : X ≤ Y) (hq : (q:ℝ) ≤ Y)
    (hlarge : 10^16 * L Y ≤ Real.sqrt X) :
    ∃ p : ℕ, p.Prime ∧ χ p ≠ 0 ∧ χ p ≠ 1 ∧ (p:ℝ) ≤ 2 * X := by
  by_contra! h
  have ht := agree χ (X := X) (by linarith)
    (fun p hp hb hu => by_contra fun hn => (h p hp hu hn).not_ge hb)
  have hi := smoothed hg χ hX hY hq
  have hj := smoothed hg (1 : DirichletCharacter ℂ q) hX hY hq
  rw [ite_eq_right hχ, zero_mul, sub_zero, ht] at hi
  rw [ite_eq_left rfl, one_mul, norm_sub_rev] at hj
  have hk := (norm_le_norm_sub_add _ _).trans (add_le_add hj hi)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at hk
  have hl := mul_le_mul_of_nonneg_right hlarge (Real.sqrt_nonneg X)
  rw [Real.mul_self_sqrt (by linarith)] at hl
  linarith only [hX, hk, hl]

end Ankeny

/-- Ankeny bound for every nonprincipal Dirichlet character, including
imprimitive characters. The prime is necessarily coprime to the modulus. -/
theorem ankeny (hg : PrimitiveGRH) (q : ℕ) (hq : 2 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ∃ p : ℕ, p.Prime ∧ χ p ≠ 0 ∧ χ p ≠ 1 ∧
      (p:ℝ) ≤ 2 * 10^36 * Real.log (3 * (q:ℝ))^2 := by
  have : NeZero q := ⟨by omega⟩
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  let u := Real.log (3 * (q:ℝ))
  let X := (10^18 * u)^2
  have hu : 1 ≤ u := one_le_log (by linarith)
  have hp : 0 < u := by linarith
  have hX : 8 ≤ X := by
    unfold X
    exact le_trans (by norm_num : (8:ℝ) ≤ (10^18 * 1)^2) (by gcongr)
  have hY : X ≤ q * X := le_mul_of_one_le_left (by linarith) (by linarith)
  have hqY : (q:ℝ) ≤ q * X := le_mul_of_one_le_right (by positivity) (by linarith)
  have hL : L (q * X) ≤ 100 * u := by
    have ht := Real.log_le_log (by norm_num : (0:ℝ) < 10^3) (by norm_num : (10:ℝ)^3 ≤ 2^10)
    rw [Real.log_pow, Real.log_pow] at ht
    rw [L, ← mul_assoc, Real.log_mul (by positivity) (by linarith : X ≠ 0)]
    change u + Real.log ((10^18 * u)^2) ≤ _
    rw [Real.log_pow, Real.log_mul (by norm_num) hp.ne', Real.log_pow]
    push_cast at ht ⊢
    linarith only [ht, hu, Real.log_two_lt_d9, Real.log_le_sub_one_of_pos hp]
  have hs : 10^16 * L (q * X) ≤ Real.sqrt X := by
    rw [show X = (10^18 * u)^2 from rfl, Real.sqrt_sq (by positivity)]
    linarith only [hL]
  obtain ⟨p,hp',hn,he,hb⟩ := Ankeny.separate hg χ hχ hX hY hqY hs
  exact ⟨p,hp',hn,he,hb.trans_eq (by unfold X u; ring)⟩

end
end GRHApex
