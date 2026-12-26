module

/- The Fourier and induction steps adapt GRHCanon.PolyaVinogradov (Apache-2.0). -/
public import GRHSynthesis.Smooth
public import GRHCanon.PolyaVinogradov

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHSynthesis
noncomputable section
open GRHPillars GRHPillars.Ar GRHApplications Finset Real GRHCanon.MV

namespace MV

variable {q N : ℕ}

theorem log_small {x : ℝ} (hx : 1/3 ≤ x) (hu : x ≤ 6) : exp x ≤ 70*x := by
  by_cases h : x ≤ 1
  · linarith only [hx,exp_le_exp.mpr h,exp_one_lt_three]
  have he : exp 6 ≤ 420 := by
    rw [show (6:ℝ) = (6:ℕ)*1 by norm_num, exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le
      (show exp 1 ≤ 2.72 by linarith [exp_one_lt_d9]) _).trans (by norm_num)
  have hp : 6 ≤ x*(7-x) := by nlinarith
  apply le_of_mul_le_mul_left _ (exp_pos (6-x))
  rw [← exp_add, sub_add_cancel]
  linarith only [he,hp,mul_le_mul_of_nonneg_right (add_one_le_exp (6-x)) (by linarith : 0 ≤ x)]

theorem threshold (hq : 2 ≤ q) (hlg : 6 ≤ log (log (3 * (q:ℝ)))) :
    ∃ Y : ℕ, 4 ≤ Y ∧ (10^19 * log (3 * (q:ℝ))^3)^6 ≤ (Y:ℝ) ∧
      250 ≤ log Y ∧ log Y ≤ 63 * log (log (3 * (q:ℝ))) := by
  let L := log (3 * (q:ℝ))
  have hL : 1 ≤ L := log_scale (by omega)
  have hl : 0 < L := by linarith
  let X := (10^19 * L^3)^6
  have h : 4 ≤ X := le_trans (by norm_num : (4:ℝ) ≤ (10^19 * 1^3)^6) (by unfold X; gcongr)
  have hx : 0 < X := by linarith
  have hc : X ≤ (⌈X⌉₊:ℝ) := Nat.le_ceil _
  refine ⟨⌈X⌉₊, by exact_mod_cast h.trans hc,hc,?_⟩
  have ht₀ : 2 ≤ log 10 := by
    rw [le_log_iff_exp_le (by norm_num : (0:ℝ) < 10),show (2:ℝ) = (2:ℕ)*1 by norm_num,exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le _).trans (by norm_num)
  constructor
  · refine le_trans ?_ (log_le_log hx hc)
    unfold X
    rw [log_pow,log_mul (by norm_num) (by positivity),log_pow,log_pow]
    push_cast
    unfold L
    linarith only [ht₀,hlg]
  refine (log_le_log (hx.trans_le hc) (show (⌈X⌉₊:ℝ) ≤ 2*X by
    linarith only [h,Nat.ceil_lt_add_one hx.le])).trans ?_
  rw [log_mul (by norm_num) hx.ne']
  have ht := log_le_log (by norm_num : (0:ℝ) < 10^3) (by norm_num : (10:ℝ)^3 ≤ 2^10)
  unfold X
  rw [log_pow, log_mul (by norm_num) (by positivity),log_pow,log_pow]
  rw [log_pow,log_pow] at ht
  push_cast at ht ⊢
  unfold L
  linarith only [ht,log_two_lt_d9,hlg]

variable [NeZero q] {χ : DirichletCharacter ℂ q}

theorem absolute_harmonic (hN : N ≤ q) (α : ℝ) :
    ‖harmonicSum χ N α‖ ≤ log (3 * (q:ℝ)) := by
  have hh := harmonic_le_one_add_log q
  rw [harmonic_eq_sum_Icc,Rat.cast_sum] at hh
  simp only [Rat.cast_inv,Rat.cast_natCast] at hh
  unfold harmonicSum
  refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans
    ((sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hN)
      (fun n _ _ => by positivity)).trans (hh.trans ?_)))
  · intro n _
    rw [norm_div,norm_mul,norm_phase,mul_one,Complex.norm_natCast,div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)
  · rw [log_mul (by norm_num) (Nat.cast_ne_zero.mpr (NeZero.ne q))]
    linarith only [log_three_gt_d9]

theorem harmonic_bound (hg : PrimitiveGRH) (hq : 2 ≤ q) (hχ : χ.IsPrimitive)
    (hN : N ≤ q) (α : ℝ) :
    ‖harmonicSum χ N α‖ ≤ 135 * log (log (3 * (q:ℝ))) - 18 := by
  have hl := loglog_lower hq
  rcases le_total (log (log (3 * (q:ℝ)))) 6 with h|h
  · have hh := log_small hl h
    rw [exp_log (zero_lt_one.trans_le (log_scale (NeZero.pos q)))] at hh
    exact (absolute_harmonic hN α).trans (by linarith only [hl,hh])
  obtain ⟨Y,hY,hx,hy,hu⟩ := threshold hq h
  rw [harmonicSum, ← sum_sdiff (smooth_subset N Y)]
  refine (norm_add_le _ _).trans ((add_le_add (rough_harmonic hg hχ hN hY hx α)
    ((norm_sum_le _ _).trans ((sum_le_sum ?_).trans (smooth_harmonic hy N)))).trans ?_)
  · intro n _
    rw [norm_div,norm_mul,norm_phase,mul_one,Complex.norm_natCast,div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)
  · linarith only [h,hu]

theorem half_bound (hg : PrimitiveGRH) {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (N H : ℕ) (hH : 2*H ≤ q)
    {s : ℝ} (hs : |s| = 1) :
    ‖halfSum χ N H s‖ ≤ 45 * q * log (log (3 * (q:ℝ))) := by
  have he := half_error χ N H hH hs
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add he le_rfl).trans ?_)
  rw [norm_mul, norm_div, Complex.norm_natCast,arg_norm,hs,mul_one]
  have hp : (q:ℝ) / (2 * π) ≤ q / 6 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith [pi_gt_three])
  have ht := harmonic_bound hg hq hχ (by omega : H ≤ q)
  refine (add_le_add le_rfl (mul_le_mul hp ((norm_sub_le _ _).trans
    (add_le_add (ht _) (ht _))) (norm_nonneg _) (by positivity))).trans ?_
  have hh : 2*(H:ℝ) ≤ q := by exact_mod_cast hH
  linarith only [hh]

end MV

/-- Conditional Pólya–Vinogradov for every primitive character. The upper
endpoint is unrestricted; the finite inversion already accounts for periods. -/
theorem polya_vinogradov (hg : PrimitiveGRH) (q : ℕ) (hq : 2 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (N : ℕ) :
    ‖∑ n ∈ Icc 1 N, χ n‖ ≤ 90 * √q * log (log (3 * (q:ℝ))) := by
  have : NeZero q := ⟨by omega⟩
  have hp : 0 < q := by omega
  apply le_of_mul_le_mul_right _ (by positivity : 0 < √(q:ℝ))
  have h := congrArg norm (fourier_identity hχ N)
  rw [norm_mul, DirichletCharacter.norm_gaussSum_stdAddChar hχ.inv, halves hq] at h
  rw [h]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  refine (add_le_add (MV.half_bound hg hq hχ.inv N _ (by omega) (by norm_num : |(1:ℝ)| = 1))
    ((mul_le_of_le_one_left (norm_nonneg _) ((χ⁻¹).norm_le_one _)).trans
      (MV.half_bound hg hq hχ.inv N _ (by omega) (by norm_num : |(-1:ℝ)| = 1)))).trans_eq ?_
  linear_combination -90 * log (log (3 * (q:ℝ))) * Real.sq_sqrt (Nat.cast_nonneg q)

theorem polya_vinogradov_nonprincipal (hg : PrimitiveGRH) (q : ℕ) (hq : 2 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (N : ℕ) :
    ‖∑ n ∈ Icc 1 N, χ n‖ ≤ 180 * √q * log (log (3 * (q:ℝ))) := by
  simpa only [show (2:ℝ) * 90 = 180 by norm_num] using
    GRHCanon.induced_bound (by norm_num : (0:ℝ) ≤ 90) (polya_vinogradov hg) q hq χ hχ N

theorem polya_vinogradov_interval (hg : PrimitiveGRH) (q : ℕ) (hq : 2 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (M N : ℕ) :
    ‖∑ n ∈ Ioc M (M+N), χ n‖ ≤ 180 * √q * log (log (3 * (q:ℝ))) :=
  (GRHCanon.MV.interval _ (polya_vinogradov hg q hq χ hχ) M N).trans_eq (by ring)

theorem polya_vinogradov_interval_nonprincipal (hg : PrimitiveGRH) (q : ℕ) (hq : 2 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (M N : ℕ) :
    ‖∑ n ∈ Ioc M (M+N), χ n‖ ≤ 360 * √q * log (log (3 * (q:ℝ))) :=
  (GRHCanon.MV.interval _ (polya_vinogradov_nonprincipal hg q hq χ hχ) M N).trans_eq (by ring)

end
end GRHSynthesis
