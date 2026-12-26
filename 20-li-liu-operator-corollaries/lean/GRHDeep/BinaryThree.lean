module

/- A taper removes both endpoint terms in the comparison method of
   GRHApplications.Comparison and BinaryExceptional (Apache-2.0). -/
public import GRHDeep.BinaryGrid
public import GRHDeep.BinaryMass
public import GRHDeep.ExplicitBinary

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeep
noncomputable section
open GRHPillars GRHApplications Finset
open scoped Classical

namespace Weighted

theorem model_mass_nonneg (N : ℕ) (x : ℝ) : 0 ≤ modelMass N x :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem model_square_norm (N : ℕ) (x : ℝ) :
    ‖modelSquare N x‖ ≤ modelMass N x := by
  unfold modelSquare modelMass
  refine (norm_sum_le _ _).trans (sum_le_sum fun q _ => ?_)
  exact (norm_sum_le _ _).trans (sum_le_sum fun a _ => (norm_pow _ _).le)

theorem model_le_mass {N r b : ℕ} (x : ℝ) (hr : 1 ≤ r) (hu : r ≤ Nat.sqrt N)
    (hb : b ∈ residues r) : ‖model N r b x‖^2 ≤ modelMass N x := by
  refine le_trans (single_le_sum (f := fun a => ‖model N r a x‖^2)
    (fun _ _ => sq_nonneg _) hb) ?_
  exact single_le_sum (f := fun q => ∑ a ∈ residues q, ‖model N q a x‖^2)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_Icc.mpr ⟨hr,hu⟩)

theorem model_large_denominator {N r b : ℕ} (x : ℝ) (hn : 16 ≤ N)
    (hr : Nat.sqrt N < r) (hu : r ≤ 2 * Nat.sqrt N) (hb : b ∈ residues r) :
    ‖model N r b x‖^2 ≤ 40000 * (Nat.sqrt N : ℝ)^3 * Real.log (3 * (N:ℝ))^2 := by
  have hq : 4 ≤ Nat.sqrt N := Nat.le_sqrt.mpr hn
  have hq' : (1:ℝ) ≤ Nat.sqrt N := by exact_mod_cast (show 1 ≤ Nat.sqrt N by omega)
  have hq0 : (0:ℝ) < Nat.sqrt N := by linarith
  have hqn : r ≤ N := by
    exact hu.trans ((Nat.mul_le_mul_right _ (by omega : 2 ≤ Nat.sqrt N)).trans (Nat.sqrt_le N))
  have h1 : 1 ≤ N := by omega
  have hL := log_scale h1
  have hbnd : ‖linearSum N (x - b/r)‖ ≤ 6 * (N:ℝ) := by
    unfold linearSum
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (b := ∑ _n ∈ block N, (1:ℝ)) ?_ ?_
    · refine sum_le_sum fun n hh => ?_
      rw [norm_mul, Ar.norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (weight_mem hn hh).1]
      exact (weight_mem hn hh).2
    rw [sum_const, nsmul_eq_mul, mul_one]
    exact block_card h1
  have hcen := centre_bound (by omega : 1 ≤ r) hqn (mem_filter.mp hb).2
  calc
    _ ≤ (8 * Real.log (3 * (N:ℝ)) / Nat.sqrt N * (6 * (4 * (Nat.sqrt N : ℝ)^2)))^2 := by
      rw [model, norm_mul]
      apply pow_le_pow_left₀ (by positivity)
      exact mul_le_mul (hcen.trans (div_le_div_of_nonneg_left (by positivity)
        hq0 (Nat.cast_le.mpr hr.le))) (hbnd.trans
          (mul_le_mul_of_nonneg_left (Arc.scale h1) (by norm_num))) (norm_nonneg _) (by positivity)
    _ = 36864 * (Nat.sqrt N : ℝ)^2 * Real.log (3 * (N:ℝ))^2 := by field_simp; ring
    _ ≤ _ := by gcongr <;> norm_num

private theorem norm_sq_add (z w : ℂ) : ‖z+w‖^2 ≤ 2 * (‖z‖^2 + ‖w‖^2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le z w) 2).trans ?_
  nlinarith only [sq_nonneg (‖z‖ - ‖w‖)]

theorem pointwise (hg : PrimitiveGRH) :
    ∀ N : ℕ, 16 ≤ N → ∀ x : ℝ, ‖discrepancy N x‖^2 ≤
      5 * 10^52 * (Nat.sqrt N : ℝ)^3 * Real.log (3 * (N:ℝ))^2 * totalMass N x := by
  let D : ℝ := 6 * 10^51
  have hD : 0 < D := by unfold D; positivity
  intro N hn x
  let U := (Nat.sqrt N : ℝ)^3 * Real.log (3 * (N:ℝ))^2
  have hU : 0 ≤ U := by unfold U; positivity
  obtain ⟨r,b,k,hr,hu,hb,hx,ht⟩ := farey_model N hn x
  have he : ‖primeSum N x - model N r b x‖^2 ≤ D * U := by
    simpa only [U, D, mul_assoc] using arc_explicit hg N hn x r b k hr hu hb hx
  let M := if r ≤ Nat.sqrt N then model N r b x else 0
  have hm : ‖M‖^2 ≤ modelMass N x := by
    unfold M
    split
    · next h => exact model_le_mass x hr h hb
    · simpa using model_mass_nonneg N x
  have hR : ‖modelSquare N x - M^2‖ ≤ 10^8 * U := by
    have hid : M^2 = if r ≤ Nat.sqrt N then model N r b x ^ 2 else 0 := by
      unfold M
      split <;> simp
    rw [hid]
    refine ht.trans ?_
    unfold U
    rw [← mul_assoc]
  have hE : ‖primeSum N x - M‖^2 ≤ 2 * (D + 40000) * U := by
    unfold M
    split
    · exact he.trans (mul_le_mul_of_nonneg_right (by linarith) hU)
    · next h =>
      have hx' : ‖model N r b x‖^2 ≤ 40000 * U := by
        simpa only [U, mul_assoc] using model_large_denominator x hn (lt_of_not_ge h) hu hb
      rw [sub_zero]
      have hsum := norm_sq_add (primeSum N x - model N r b x) (model N r b x)
      rw [sub_add_cancel] at hsum
      linarith only [he, hx', hsum]
  refine (comparison_inequality hm (model_square_norm N x) hE hR).trans ?_
  rw [← add_mul, ← mul_assoc 4, mul_assoc (5 * 10^52)]
  have hn0 := model_mass_nonneg N x
  unfold totalMass
  gcongr ?_ * _ * _
  unfold D
  norm_num

theorem discrepancy_mean_square (hg : PrimitiveGRH) :
    ∀ N : ℕ, 16 ≤ N → (∫ x in (0:ℝ)..1, ‖discrepancy N x‖^2) ≤
      2 * 10^61 * Real.sqrt N * Real.log (3 * (N:ℝ))^3 * ((N:ℝ) / 2000)^2 := by
  let D : ℝ := 5 * 10^52
  have hD : 0 < D := by unfold D; positivity
  intro N hN
  let L := Real.log (3 * (N:ℝ))
  have hL : 1 ≤ L := log_scale (by omega)
  have hs : (Nat.sqrt N : ℝ)^3 ≤ Real.sqrt N * N := by
    have ht : (Nat.sqrt N : ℝ)^2 ≤ N := by exact_mod_cast Nat.le_sqrt'.mp le_rfl
    rw [show (Nat.sqrt N : ℝ)^3 = Nat.sqrt N * (Nat.sqrt N : ℝ)^2 by ring]
    exact mul_le_mul ((Real.le_sqrt (by positivity) (by positivity)).mpr ht) ht
      (sq_nonneg _) (Real.sqrt_nonneg _)
  let A := D * (Nat.sqrt N : ℝ)^3 * L^2
  have hA : 0 ≤ A := by unfold A; positivity
  calc
    _ ≤ ∫ x in (0:ℝ)..1, A * totalMass N x := by
      exact intervalIntegral.integral_mono_on zero_le_one
        (((discrepancy_cont N).norm.pow 2).intervalIntegrable _ _)
        (((total_cont N).const_mul A).intervalIntegrable _ _) (fun x _ => pointwise hg N hN x)
    _ ≤ A * (96 * N * L) := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (total_mass hN) hA
    _ ≤ D * (Real.sqrt N * N) * L^2 * (96 * N * L) := by
      unfold A
      gcongr
    _ = 384000000 * D * Real.sqrt N * L^3 * ((N:ℝ)/2000)^2 := by ring
    _ ≤ _ := by
      unfold L at *
      gcongr ?_ * _ * _ * _
      unfold D
      norm_num

theorem exceptional_block (hg : PrimitiveGRH) (N : ℕ) (hN : (10^38)^2 ≤ N) :
    ((exceptions (4*N) (8*N)).card : ℝ) ≤
      2 * 10^61 * Real.sqrt N * Real.log (3 * (N:ℝ)) ^ 3 := by
  have hn : 16 ≤ N := le_trans (by norm_num) hN
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  refine le_of_mul_le_mul_right (le_trans ?_ (discrepancy_mean_square hg N hn)) (by positivity)
  refine le_trans ?_ (coeff_bessel (exceptions (4*N) (8*N)) _ (discrepancy_cont N))
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun m hm => pow_le_pow_left₀ (by positivity) (coefficient N hN m hm) 2

end Weighted

/-- A quadratic taper and local Mellin averaging give a cubic logarithm. -/
theorem binary_goldbach_exceptional_three (hg : PrimitiveGRH) (X : ℕ) (hX : 8 ≤ X) :
    ((exceptions 4 X).card : ℝ) ≤ 10^62 * Real.sqrt X * Real.log (3 * (X:ℝ))^3 :=
  Binary.global_of_block 3 (by positivity) (by norm_num) (by norm_num)
    (Weighted.exceptional_block hg) X hX

end
end GRHDeep
