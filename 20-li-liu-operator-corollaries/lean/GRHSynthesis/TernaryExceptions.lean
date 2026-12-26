module

/- Adapted from GRHCanon.TernaryExceptions (Apache-2.0).
   Adapts GRHDeep.BinaryThree, BinaryFarey, GRHApex.TernaryArc and
   GRHApplications.Comparison (Apache-2.0). -/
public import GRHSynthesis.TernaryPrime
public import GRHSynthesis.TernaryOverlap

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHSynthesis.Ternary
noncomputable section
open GRHPillars GRHPillars.Sharp GRHDeep.Weighted Finset
open GRHApplications (residues exceptions coeff_bessel log_scale)
open scoped Classical
open GRHCanon.Ternary (lift_two)

theorem comparison {S M A : ℂ} {B U : ℝ}
    (hm : ‖M‖^2 ≤ B) (ha : ‖A‖ ≤ B) (he : ‖S-M‖^2 ≤ 29500 * U)
    (hr : ‖A - M^2‖ ≤ U) :
    ‖A - S^2‖^2 ≤ 59800 * U * (‖S‖^2 + B) := by
  have hU := (norm_nonneg _).trans hr
  have hB := (norm_nonneg _).trans ha
  have h1 : ‖A - M^2‖^2 ≤ 2 * (U * (‖S‖^2 + B)) := by
    rw [sq, ← mul_assoc, mul_comm 2 U, mul_assoc]
    apply mul_le_mul hr _ (norm_nonneg _) hU
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow]
    linarith only [ha, hm, sq_nonneg ‖S‖]
  have h2 : ‖M^2 - S^2‖^2 ≤ 59000 * (U * (‖S‖^2 + B)) := by
    rw [norm_sub_rev, sq_sub_sq, norm_mul, mul_pow,mul_comm]
    have hh : ‖S+M‖^2 ≤ 2 * (‖S‖^2+B) :=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
        (by linarith only [hm,sq_nonneg (‖S‖-‖M‖)])
    exact (mul_le_mul he hh (sq_nonneg _) (by positivity)).trans_eq (by ring)
  rw [show A - S^2 = M^2 - S^2 + (A - M^2) by ring,mul_assoc]
  exact (lift_two h2 h1).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

theorem pointwise (hg : PrimitiveGRH) (N : ℕ) (hBig : 10^32 ≤ N) (x : ℝ) :
    ‖discrepancy N x‖^2 ≤
      59800 * (Nat.sqrt N : ℝ)^3 * Real.log (3 * (N:ℝ))^4 * totalMass N x := by
  have hn : 16 ≤ N := le_trans (by norm_num) hBig
  have hL := log_minimum (x := N) (by exact_mod_cast hBig)
  let U := (Nat.sqrt N : ℝ)^3 * L N^4
  have hU : 0 ≤ U := by unfold U; positivity
  obtain ⟨r,b,k,hr,hu,hb,hx,_⟩ := farey_model N hn x
  have he := arc_explicit hg hBig x k hr hu hb hx
  let M := if r ≤ Nat.sqrt N then model N r b x else 0
  have hm : ‖M‖^2 ≤ modelMass N x := by
    unfold M
    split
    · next h => exact model_le_mass x hr h hb
    · simpa using model_mass_nonneg N x
  have hpay : 40000 * (Nat.sqrt N : ℝ)^3 * L N^2 ≤ 8 * U := by
    unfold U
    linarith only [mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 72) hL 2)
        (show 0 ≤ (Nat.sqrt N : ℝ)^3 * L N^2 by positivity),
      show 0 ≤ (Nat.sqrt N : ℝ)^3 * L N^2 by positivity]
  have hR : ‖modelSquare N x - M^2‖ ≤ U := by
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
  have hE : ‖primeSum N x - M‖^2 ≤ 29500 * U := by
    unfold M
    split
    · exact he.trans (mul_le_mul_of_nonneg_right (by norm_num) hU)
    · next h =>
      have hx' : ‖model N r b x‖^2 ≤ 8 * U :=
        (model_large_denominator x hn (lt_of_not_ge h) hu hb).trans hpay
      rw [sub_zero]
      have hsum := lift_two he hx'
      rw [sub_add_cancel] at hsum
      exact hsum.trans (mul_le_mul_of_nonneg_right (by norm_num) hU)
  rw [mul_assoc (59800:ℝ) _ (_^4)]
  exact comparison hm (model_square_norm N x) hE hR

theorem discrepancy_mean_square (hg : PrimitiveGRH) :
    ∀ N : ℕ, 10^32 ≤ N → (∫ x in (0:ℝ)..1, ‖discrepancy N x‖^2) ≤
      165000 * Real.sqrt N * Real.log (3 * (N:ℝ))^5 * (49/50 * (N:ℝ))^2 := by
  let D : ℝ := 59800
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
    _ ≤ A * (66/25 * N * L) := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (total_mass hg hBig) hA
    _ ≤ D * (Real.sqrt N * N) * L^4 * (66/25 * N * L) := by
      unfold A
      gcongr
    _ = (66/25/(49/50)^2) * D * Real.sqrt N * L^5 * (49/50 * (N:ℝ))^2 := by ring
    _ ≤ _ := by
      unfold L at *
      gcongr ?_ * _ * _ * _
      unfold D
      norm_num

theorem exceptional_block (hg : PrimitiveGRH) (N : ℕ) (hN : 10^32 ≤ N) :
    ((exceptions (6*N-7) (8*N)).card : ℝ) ≤
      165000 * Real.sqrt N * Real.log (3 * (N:ℝ)) ^ 5 := by
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  refine le_of_mul_le_mul_right (le_trans ?_ (discrepancy_mean_square hg N hN)) (by positivity)
  refine le_trans ?_ (coeff_bessel (exceptions (6*N-7) (8*N)) _ (discrepancy_cont N))
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun m hm => pow_le_pow_left₀ (by positivity) (coefficient N (by omega) m hm) 2

end
end GRHSynthesis.Ternary
