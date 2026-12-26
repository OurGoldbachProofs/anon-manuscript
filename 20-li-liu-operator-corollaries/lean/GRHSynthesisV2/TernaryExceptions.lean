module

/- Adapted from GRHSynthesis.TernaryExceptions and GRHCanon.TernaryExceptions (Apache-2.0).
   Adapts GRHDeep.BinaryThree, BinaryFarey, GRHApex.TernaryArc and
   GRHApplications.Comparison (Apache-2.0). -/
public import GRHSynthesisV2.TernaryPrime
public import GRHSynthesisV2.TernaryRankin

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHSynthesisV2.Ternary
noncomputable section
open GRHPillars GRHPillars.Sharp GRHDeep.Weighted Finset
open GRHApplications (residues exceptions coeff_bessel log_scale)
open scoped Classical

section
open GRHApplications (block block_card centre_bound)

theorem model_large_denominator {N r b : ℕ} (x : ℝ) (hn : 16 ≤ N)
    (hr : Nat.sqrt N < r) (hu : r ≤ 2 * Nat.sqrt N) (hb : b ∈ residues r) :
    ‖model N r b x‖^2 ≤ 40000 * (Nat.sqrt N : ℝ)^2 * Real.log (3 * (N:ℝ))^2 := by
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
          (mul_le_mul_of_nonneg_left (GRHApplications.Arc.scale h1) (by norm_num))) (norm_nonneg _) (by positivity)
    _ = 36864 * (Nat.sqrt N : ℝ)^2 * Real.log (3 * (N:ℝ))^2 := by field_simp; ring
    _ ≤ _ := by gcongr; norm_num


/-- The principal model and its complement divide the same energy budget. -/
theorem complement {N r b : ℕ} (x : ℝ) (hr : 1 ≤ r) (hb : b ∈ residues r) :
    let M := if r ≤ Nat.sqrt N then GRHDeep.Weighted.model N r b x else 0
    ‖GRHDeep.Weighted.modelSquare N x - M^2‖ + ‖M‖^2 ≤ GRHDeep.Weighted.modelMass N x := by
  intro M
  have hid : M^2 = if r ≤ Nat.sqrt N then GRHDeep.Weighted.model N r b x ^ 2 else 0 := by
    unfold M
    split <;> simp
  rw [hid, ← sum_remainder x hr hb]
  have ht : ‖M‖^2 = if r ≤ Nat.sqrt N then ‖GRHDeep.Weighted.model N r b x‖ ^ 2 else 0 := by
    unfold M
    split <;> simp
  rw [ht,← le_sub_iff_add_le]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (sum_le_sum fun q _ => norm_sum_le (residues q)
    (GRHDeep.Weighted.remainder N r b x q)) ?_
  have he (q a : ℕ) : ‖GRHDeep.Weighted.remainder N r b x q a‖ =
      ‖GRHDeep.Weighted.model N q a x‖^2 -
      (if q = r then (if a = b then ‖GRHDeep.Weighted.model N q a x‖^2 else 0) else 0) := by
    unfold GRHDeep.Weighted.remainder
    split_ifs <;> simp [norm_pow]
  simp only [he,sum_sub_distrib,sum_ite_irrel,sum_ite_eq',sum_const_zero,
    mem_Icc,hr,true_and,hb,↓reduceIte,GRHDeep.Weighted.modelMass,le_refl]

end

theorem comparison {S M A : ℂ} {B U : ℝ}
    (hm : ‖A - M^2‖ + ‖M‖^2 ≤ B) (he : ‖S-M‖^2 ≤ 721/20 * U)
    (hr : ‖A - M^2‖ ≤ 81/100*U) :
    ‖A - S^2‖^2 ≤ 73 * U * (‖S‖^2 + B) := by
  have hU : 0 ≤ U := by linarith only [hr,norm_nonneg (A-M^2)]
  have h1 : ‖A - M^2‖^2 ≤ 81/100 * U * ‖A - M^2‖ := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right hr (norm_nonneg _)
  have h2 : ‖M^2 - S^2‖^2 ≤ 721/10 * U * (‖S‖^2 + ‖M‖^2) := by
    rw [norm_sub_rev, sq_sub_sq, norm_mul, mul_pow,mul_comm]
    have hh : ‖S+M‖^2 ≤ 2 * (‖S‖^2+‖M‖^2) :=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
        (by linarith only [sq_nonneg (‖S‖-‖M‖)])
    exact (mul_le_mul he hh (sq_nonneg _) (by positivity)).trans_eq (by ring)
  rw [show A - S^2 = M^2 - S^2 + (A - M^2) by ring]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  linarith only [h1,h2,mul_le_mul_of_nonneg_left hm hU,
    sq_nonneg (‖M^2-S^2‖-89*‖A-M^2‖),
    mul_nonneg hU (norm_nonneg (A-M^2)),mul_nonneg hU (sq_nonneg ‖S‖),mul_nonneg hU (sq_nonneg ‖M‖)]

theorem pointwise (hg : PrimitiveGRH) (N : ℕ) (hBig : (591*10^10)^2 ≤ N) (x : ℝ) :
    ‖discrepancy N x‖^2 ≤
      73 * (Nat.sqrt N : ℝ)^3 * Real.log (3 * (N:ℝ))^4 * totalMass N x := by
  have hn : 16 ≤ N := le_trans (by norm_num) hBig
  have hL := log_minimum (x := N) (by exact_mod_cast hBig)
  let U := (Nat.sqrt N : ℝ)^3 * L N^4
  have hU : 0 ≤ U := by unfold U; positivity
  obtain ⟨r,b,k,hr,hu,hb,hx,_⟩ := farey_model N hn x
  have he := arc_explicit hg hBig x k hr hu hb hx
  let M := if r ≤ Nat.sqrt N then model N r b x else 0

  have hpay : 2880 * (Nat.sqrt N : ℝ)^3 * L N^2 ≤ 81/100 * U := by
    unfold U
    linarith only [mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 59903/1000) hL 2)
        (show 0 ≤ (Nat.sqrt N : ℝ)^3 * L N^2 by positivity),
        show 0 ≤ (Nat.sqrt N : ℝ)^3 * L N^2 by positivity]
  have hR : ‖modelSquare N x - M^2‖ ≤ 81/100 * U := by
    have hid : M^2 = if r ≤ Nat.sqrt N then model N r b x ^ 2 else 0 := by
      unfold M
      split <;> simp
    rw [hid, ← sum_remainder x hr hb]
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _
      (fun q hq => row_bound (Nat.sqrt_le_self N)
        (mem_Icc.mp hq).1 (mem_Icc.mp hq).2 hu hb hx)).trans ?_)
    rw [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    unfold L at hpay
    linarith only [hpay,hU]
  have hE : ‖primeSum N x - M‖^2 ≤ 721/20 * U := by
    unfold M
    split
    · exact he.trans (mul_le_mul_of_nonneg_right (by norm_num) hU)
    · next h =>
      have hx' : ‖model N r b x‖^2 ≤ 1/10^6 * U :=
        (model_large_denominator x hn (lt_of_not_ge h) hu hb).trans (lower_order hBig)
      rw [sub_zero]
      have hsum := lift_two he hx'
      rw [sub_add_cancel] at hsum
      exact hsum.trans (mul_le_mul_of_nonneg_right (by norm_num) hU)
  rw [mul_assoc (73:ℝ) _ (_^4)]
  exact comparison (complement x hr hb) hE hR

theorem discrepancy_mean_square (hg : PrimitiveGRH) :
    ∀ N : ℕ, (591*10^10)^2 ≤ N → (∫ x in (0:ℝ)..1, ‖discrepancy N x‖^2) ≤
      152 * Real.sqrt N * Real.log (3 * (N:ℝ))^5 * (11285/10000 * (N:ℝ))^2 := by
  let D : ℝ := 73
  have hD : 0 < D := by unfold D; positivity
  intro N hBig
  have hN : 16 ≤ N := le_trans (by norm_num) hBig
  let L := Real.log (3 * (N:ℝ))
  have hL : 1 ≤ L := log_scale (by omega)
  have hs : (Nat.sqrt N : ℝ)^3 ≤ Real.sqrt N * N := by
    have ht : (Nat.sqrt N : ℝ)^2 ≤ N := by exact_mod_cast Nat.le_sqrt'.mp le_rfl
    rw [show (Nat.sqrt N : ℝ)^3 = Nat.sqrt N * (Nat.sqrt N : ℝ)^2 by ring]
    exact mul_le_mul ((Real.le_sqrt (by positivity) (by positivity)).mpr ht) ht
      (sq_nonneg _) (Real.sqrt_nonneg _)
  let A := D * (Nat.sqrt N : ℝ)^3 * L^4
  have hA : 0 ≤ A := by unfold A; positivity
  calc
    _ ≤ ∫ x in (0:ℝ)..1, A * totalMass N x := by
      exact intervalIntegral.integral_mono_on zero_le_one
        (((discrepancy_cont N).norm.pow 2).intervalIntegrable _ _)
        (((total_cont N).const_mul A).intervalIntegrable _ _) (fun x _ => pointwise hg N hBig x)
    _ ≤ A * (53/20 * N * L) := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (total_mass hg hBig) hA
    _ ≤ D * (Real.sqrt N * N) * L^4 * (53/20 * N * L) := by
      unfold A
      gcongr
    _ = (53/20/(11285/10000)^2) * D * Real.sqrt N * L^5 * (11285/10000 * (N:ℝ))^2 := by ring
    _ ≤ _ := by
      unfold L at *
      gcongr ?_ * _ * _ * _
      unfold D
      norm_num

theorem exceptional_block (hg : PrimitiveGRH) (N : ℕ) (hN : (591*10^10)^2 ≤ N) :
    ((exceptions (6*N-7) (8*N)).card : ℝ) ≤
      152 * Real.sqrt N * Real.log (3 * (N:ℝ)) ^ 5 := by
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  refine le_of_mul_le_mul_right (le_trans ?_ (discrepancy_mean_square hg N hN)) (by positivity)
  refine le_trans ?_ (coeff_bessel (exceptions (6*N-7) (8*N)) _ (discrepancy_cont N))
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun m hm => pow_le_pow_left₀ (by positivity) (coefficient N (by omega) m hm) 2

/-- Use the independent mean square with two logarithms when it is stronger.
The Bessel step here uses the narrower interval and its better coefficient. -/
theorem discrepancy_cubic (hg : PrimitiveGRH) :
    ∀ N : ℕ, (591*10^10)^2 ≤ N → (∫ x in (0:ℝ)..1, ‖discrepancy N x‖^2) ≤
      11 * 10^52 * Real.sqrt N * Real.log (3 * (N:ℝ))^3 * (11285/10000 * (N:ℝ))^2 := by
  let D : ℝ := 5 * 10^52
  have hD : 0 < D := by unfold D; positivity
  intro N hBig
  have hN : 16 ≤ N := le_trans (by norm_num) hBig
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
        (((total_cont N).const_mul A).intervalIntegrable _ _) (fun x _ => GRHDeep.Weighted.pointwise hg N hN x)
    _ ≤ A * (53/20 * N * L) := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (total_mass hg hBig) hA
    _ ≤ D * (Real.sqrt N * N) * L^2 * (53/20 * N * L) := by
      unfold A
      gcongr
    _ = (53/20/(11285/10000)^2) * D * Real.sqrt N * L^3 * (11285/10000 * (N:ℝ))^2 := by ring
    _ ≤ _ := by
      unfold L at *
      gcongr ?_ * _ * _ * _
      unfold D
      norm_num

theorem exceptional_cubic (hg : PrimitiveGRH) (N : ℕ) (hN : (591*10^10)^2 ≤ N) :
    ((exceptions (6*N-7) (8*N)).card : ℝ) ≤
      11 * 10^52 * Real.sqrt N * Real.log (3 * (N:ℝ)) ^ 3 := by
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  refine le_of_mul_le_mul_right (le_trans ?_ (discrepancy_cubic hg N hN)) (by positivity)
  refine le_trans ?_ (coeff_bessel (exceptions (6*N-7) (8*N)) _ (discrepancy_cont N))
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun m hm => pow_le_pow_left₀ (by positivity) (coefficient N (by omega) m hm) 2

/-- Pointwise minimum of the direct quintic estimate and the cubic estimate. -/
theorem exceptional_envelope (hg : PrimitiveGRH) (N : ℕ) (hN : (591*10^10)^2 ≤ N) :
    ((exceptions (6*N-7) (8*N)).card : ℝ) ≤
      min (152 * Real.sqrt N * Real.log (3 * (N:ℝ)) ^ 5)
        (11 * 10^52 * Real.sqrt N * Real.log (3 * (N:ℝ)) ^ 3) :=
  le_min (exceptional_block hg N hN) (exceptional_cubic hg N hN)

end
end GRHSynthesisV2.Ternary
