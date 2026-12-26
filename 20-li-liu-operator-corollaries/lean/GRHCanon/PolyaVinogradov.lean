module

public import GRHCanon.HarmonicTwist
public import GRHCanon.Induced

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHCanon
noncomputable section
open GRHPillars Finset Real
open MV

theorem MV.half_bound (hg : PrimitiveGRH) {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (N H : ℕ) (hH : 2*H ≤ q)
    {s : ℝ} (hs : |s| = 1) :
    ‖halfSum χ N H s‖ ≤ 18000 * q * log (log (3 * (q:ℝ))) := by
  have hl := loglog_lower hq
  have he := half_error χ N H hH hs
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add he le_rfl).trans ?_)
  rw [norm_mul, norm_div, Complex.norm_natCast,arg_norm,hs,mul_one]
  have hp : (q:ℝ) / (2 * π) ≤ q / 6 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith [pi_gt_three])
  have ht := harmonic_bound hg hq hχ (by omega : H ≤ q)
  refine (add_le_add le_rfl (mul_le_mul hp ((norm_sub_le _ _).trans
    (add_le_add (ht _) (ht _))) (norm_nonneg _) (by positivity))).trans ?_
  have hh : (H:ℝ) ≤ q := by exact_mod_cast (show H ≤ q by omega)
  linarith only [hh, mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg q),Nat.cast_nonneg (α := ℝ) q]

/-- Conditional Pólya–Vinogradov for every primitive character. The upper
endpoint is unrestricted; the finite inversion already accounts for periods. -/
theorem polya_vinogradov (hg : PrimitiveGRH) (q : ℕ) (hq : 2 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (N : ℕ) :
    ‖∑ n ∈ Icc 1 N, χ n‖ ≤ 36000 * √q * log (log (3 * (q:ℝ))) := by
  have : NeZero q := ⟨by omega⟩
  have hp : 0 < q := by omega
  apply le_of_mul_le_mul_right _ (by positivity : 0 < √(q:ℝ))
  have h := congrArg norm (fourier_identity hχ N)
  rw [norm_mul, DirichletCharacter.norm_gaussSum_stdAddChar hχ.inv, halves hq] at h
  rw [h]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  refine (add_le_add (half_bound hg hq hχ.inv N _ (by omega) (by norm_num : |(1:ℝ)| = 1))
    ((mul_le_of_le_one_left (norm_nonneg _) ((χ⁻¹).norm_le_one _)).trans
      (half_bound hg hq hχ.inv N _ (by omega) (by norm_num : |(-1:ℝ)| = 1)))).trans_eq ?_
  linear_combination -36000 * log (log (3 * (q:ℝ))) * Real.sq_sqrt (Nat.cast_nonneg q)

theorem polya_vinogradov_nonprincipal (hg : PrimitiveGRH) (q : ℕ) (hq : 2 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (N : ℕ) :
    ‖∑ n ∈ Icc 1 N, χ n‖ ≤ 72000 * √q * log (log (3 * (q:ℝ))) := by
  simpa only [show (2:ℝ) * 36000 = 72000 by norm_num] using
    induced_bound (by norm_num : (0:ℝ) ≤ 36000) (polya_vinogradov hg) q hq χ hχ N

theorem MV.interval (f : ℕ → ℂ) {B : ℝ} (h : ∀ n, ‖∑ i ∈ Icc 1 n, f i‖ ≤ B) (M N : ℕ) :
    ‖∑ n ∈ Ioc M (M+N), f n‖ ≤ B+B := by
  have ht : Icc 1 (M+N) \ Icc 1 M = Ioc M (M+N) := by
    ext n
    simp only [mem_sdiff,mem_Icc,mem_Ioc]
    omega
  rw [← ht, sum_sdiff_eq_sub (Icc_subset_Icc le_rfl (Nat.le_add_right M N))]
  exact (norm_sub_le _ _).trans (add_le_add (h _) (h _))

theorem polya_vinogradov_interval (hg : PrimitiveGRH) (q : ℕ) (hq : 2 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (M N : ℕ) :
    ‖∑ n ∈ Ioc M (M+N), χ n‖ ≤ 72000 * √q * log (log (3 * (q:ℝ))) :=
  (MV.interval _ (polya_vinogradov hg q hq χ hχ) M N).trans_eq (by ring)

theorem polya_vinogradov_interval_nonprincipal (hg : PrimitiveGRH) (q : ℕ) (hq : 2 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (M N : ℕ) :
    ‖∑ n ∈ Ioc M (M+N), χ n‖ ≤ 144000 * √q * log (log (3 * (q:ℝ))) :=
  (MV.interval _ (polya_vinogradov_nonprincipal hg q hq χ hχ) M N).trans_eq (by ring)

end
end GRHCanon
