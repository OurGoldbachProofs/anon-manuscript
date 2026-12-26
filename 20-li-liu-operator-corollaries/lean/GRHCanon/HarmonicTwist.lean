module

public import GRHCanon.PrimeTwist
public import GRHCanon.LargestFactor

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHCanon.MV
noncomputable section
open Finset GRHPillars GRHPillars.Ar GRHApplications Real
variable {q N Y : ℕ}

theorem loglog_lower (hq : 2 ≤ q) : 1/3 ≤ log (log (3 * (q:ℝ))) := by
  have h : 3/2 ≤ log (3 * (q:ℝ)) := by
    refine le_trans ?_ (log_le_log (by norm_num : (0:ℝ) < 3*2) (by gcongr; exact_mod_cast hq))
    rw [log_mul (by norm_num) (by norm_num)]
    linarith only [log_two_gt_d9,log_three_gt_d9]
  refine le_trans ?_ (log_le_log (by norm_num) h)
  convert one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 3/2) using 1
  norm_num

theorem threshold (hq : 2 ≤ q) :
    ∃ Y : ℕ, 4 ≤ Y ∧ (10^19 * log (3 * (q:ℝ))^3)^6 ≤ (Y:ℝ) ∧
      log Y ≤ 900 * log (log (3 * (q:ℝ))) := by
  let L := log (3 * (q:ℝ))
  have hL : 1 ≤ L := log_scale (by omega)
  have hl : 0 < L := by linarith
  let X := (10^19 * L^3)^6
  have h : 4 ≤ X := le_trans (by norm_num : (4:ℝ) ≤ (10^19 * 1^3)^6) (by unfold X; gcongr)
  have hx : 0 < X := by linarith
  have hc : X ≤ (⌈X⌉₊:ℝ) := Nat.le_ceil _
  refine ⟨⌈X⌉₊, by exact_mod_cast h.trans hc,hc,?_⟩
  refine (log_le_log (hx.trans_le hc) (show (⌈X⌉₊:ℝ) ≤ 2*X by
    linarith only [h,Nat.ceil_lt_add_one hx.le])).trans ?_
  rw [log_mul (by norm_num) hx.ne']
  have ht := log_le_log (by norm_num : (0:ℝ) < 10^3) (by norm_num : (10:ℝ)^3 ≤ 2^10)
  unfold X
  rw [log_pow, log_mul (by norm_num) (by positivity),log_pow,log_pow]
  rw [log_pow,log_pow] at ht
  push_cast at ht ⊢
  unfold L
  linarith only [ht,log_two_lt_d9,loglog_lower hq]

variable [NeZero q] {χ : DirichletCharacter ℂ q}

theorem prime_tail (hg : PrimitiveGRH) (hχ : χ.IsPrimitive) (hN : N ≤ q)
    (hY : 4 ≤ Y) (hx : (10^19 * log (3 * (q:ℝ))^3)^6 ≤ (Y:ℝ)) (m : ℕ) (α : ℝ) :
    ‖∑ p ∈ largePrimes N Y m, χ p * phase (p * α) / p‖ ≤ 4 / log (3 * (q:ℝ)) := by
  have hL : 0 < log (3 * (q:ℝ)) := zero_lt_one.trans_le (log_scale (NeZero.pos q))
  by_cases ht : lower Y m ≤ N/m
  · have hy : Y ≤ lower Y m := le_max_left _ _
    have hn := (Nat.div_le_self N m).trans hN
    rw [largePrimes, sum_sdiff_eq_sub (fun p hp => Nat.mem_primesLE.mpr
      ⟨(Nat.mem_primesLE.mp hp).1.trans ht,(Nat.mem_primesLE.mp hp).2⟩)]
    refine (abel_reciprocal (fun p => χ p * phase (p * α)) (by omega : 1 ≤ lower Y m)
      ht hn (by positivity : 0 ≤ (log (3 * (q:ℝ))^2)⁻¹) ?_).trans_eq (by field_simp)
    intro n hn'
    exact prime_twist hg hχ ((mem_Icc.mp hn').2.trans hn) α
      (hx.trans (Nat.cast_le.mpr (hy.trans (mem_Icc.mp hn').1)))
  · have he : largePrimes N Y m = ∅ := by
      apply eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
      exact hb (Nat.mem_primesLE.mpr
        ⟨(Nat.mem_primesLE.mp ha).1.trans (le_of_not_ge ht),(Nat.mem_primesLE.mp ha).2⟩)
    rw [he,sum_empty,norm_zero]
    positivity

theorem rough_harmonic (hg : PrimitiveGRH) (hχ : χ.IsPrimitive) (hN : N ≤ q)
    (hY : 4 ≤ Y) (hx : (10^19 * log (3 * (q:ℝ))^3)^6 ≤ (Y:ℝ)) (α : ℝ) :
    ‖∑ n ∈ Icc 1 N \ N.smoothNumbersUpTo (Y+1), χ n * phase (n * α) / n‖ ≤ 8 := by
  have hL : 0 < log (3 * (q:ℝ)) := zero_lt_one.trans_le (log_scale (NeZero.pos q))
  rcases eq_zero_or_pos N with h | h
  · simp [h]
  rw [← large_factor_sum]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right (harmonic_block_bound h hN)
    (by positivity : 0 ≤ 4 / log (3 * (q:ℝ)))).trans_eq (by field_simp; norm_num))
  rw [sum_mul]
  refine sum_le_sum fun m _ => ?_
  have he : (∑ p ∈ largePrimes N Y m, χ (↑(m*p:ℕ)) * phase (↑(m*p:ℕ) * α) / ↑(m*p:ℕ)) =
      χ m / m * ∑ p ∈ largePrimes N Y m, χ p * phase (p * (m * α)) / p := by
    rw [mul_sum]
    refine sum_congr rfl fun p _ => ?_
    simp only [Nat.cast_mul, map_mul]
    rw [show (m:ℝ)*p*α = p*(m*α) by ring]
    ring
  rw [he,norm_mul,norm_div,Complex.norm_natCast]
  refine mul_le_mul ?_ (prime_tail hg hχ hN hY hx m _) (norm_nonneg _) (by positivity)
  rw [div_eq_mul_inv]
  exact mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)

/-- The harmonic sum over all positive frequencies to any cutoff at most q. -/
theorem harmonic_bound (hg : PrimitiveGRH) (hq : 2 ≤ q) (hχ : χ.IsPrimitive)
    (hN : N ≤ q) (α : ℝ) :
    ‖harmonicSum χ N α‖ ≤ 53000 * log (log (3 * (q:ℝ))) := by
  obtain ⟨Y,hY,hx,hy⟩ := threshold hq
  rw [harmonicSum, ← sum_sdiff (smooth_subset N Y)]
  refine (norm_add_le _ _).trans ((add_le_add (rough_harmonic hg hχ hN hY hx α)
    ((norm_sum_le _ _).trans ((sum_le_sum ?_).trans (smooth_harmonic hY N)))).trans ?_)
  · intro n _
    rw [norm_div,norm_mul,norm_phase,mul_one,Complex.norm_natCast,div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)
  · linarith only [hy,loglog_lower hq]

end
end GRHCanon.MV
