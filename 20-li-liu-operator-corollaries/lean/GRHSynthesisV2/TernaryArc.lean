module

/- Adapted from GRHSynthesis.TernaryArc and GRHCanon.TernaryArc (Apache-2.0).
   Adapts GRHApex.TernaryArc, GRHDeep.BinaryGrid, BinaryFarey and
   BinaryThree (Apache-2.0). Cut the Mellin spectrum at 22N/(Qr). -/
public import GRHSynthesisV2.TernaryGrid
public import GRHCanon.TernaryArc

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHSynthesisV2.Ternary
noncomputable section
open GRHPillars GRHPillars.Sharp GRHDeep.Weighted Finset
open GRHApplications (residues)
open scoped Classical

variable {N r b : ℕ}

theorem log_minimum {x : ℝ} (hx : (591*(10:ℝ)^10)^2 ≤ x) : 59903/1000 ≤ L x := by
  have h : 9/10 * (2:ℝ)^85 ≤ x := le_trans (by norm_num) hx
  have he := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow] at he
  push_cast at he
  have ha := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 9/10)
  rw [L, Real.log_mul (by norm_num) (by linarith : x ≠ 0)]
  linarith only [he,ha,Real.log_two_gt_d9,Real.log_three_gt_d9]

theorem gridded (hg : PrimitiveGRH) (hN : (591*10^10)^2 ≤ N)
    (hr : 1 ≤ r) (hu : r ≤ 2 * Nat.sqrt N) (hb : b < r)
    {β : ℝ} (hβ : |β| ≤ 1 / (2 * (Nat.sqrt N : ℝ) * r)) :
    ‖GRHDeep.Weighted.grid N r b (taper N) β‖^2 ≤
      35 * (Nat.sqrt N : ℝ)^3 * L N^4 := by
  let Q : ℝ := Nat.sqrt N
  have hn : (591*(10:ℝ)^10)^2 ≤ N := by exact_mod_cast hN
  have hQ : 10^12 ≤ Q := by
    unfold Q; exact_mod_cast (Nat.le_sqrt'.mpr (by omega : (10^12)^2 ≤ N))
  have hp : 0 < Q := by linarith
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hu' : (r:ℝ) ≤ 2 * Q := by unfold Q; exact_mod_cast hu
  have hs : Q^2 ≤ N := by unfold Q; exact_mod_cast Nat.le_sqrt'.mp le_rfl
  have hn' : (N:ℝ) ≤ 1001/1000 * Q^2 := by
    have h : (N:ℝ) ≤ (Q+1)^2 := by unfold Q; exact_mod_cast (Nat.lt_succ_sqrt' N).le
    linarith only [h,hQ,sq_nonneg (Q-10^12)]
  have hQR : Q*r ≤ 2 * (N:ℝ) := by
    linarith only [mul_le_mul_of_nonneg_left hu' hp.le, hs]
  let T := 22 * (N:ℝ) / (Q*r)
  have hT : 11 ≤ T := by
    rw [show T = 22 * (N:ℝ) / (Q*r) from rfl, le_div_iff₀ (by positivity)]
    linarith only [hQR]
  have htu : 10^8*T ≤ 3*N := by
    unfold T
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    have h : 10^12 ≤ Q*r := hQ.trans (le_mul_of_one_le_right hp.le hr')
    linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) N),
      Nat.cast_nonneg (α := ℝ) N]
  have htr : (r:ℝ)*(2+T) ≤ 28*Q := by
    have h : r*T ≤ 23*Q := by
      unfold T
      field_simp
      linarith only [hn', sq_nonneg Q]
    linarith only [h,hu',hp]
  have htq : ((r:ℝ)*(2+T))^2 ≤ 1000 * (3*N) := by
    have ht : 0 < T := by linarith
    linarith only [pow_le_pow_left₀ (by positivity) htr 2,hs,sq_nonneg Q]
  have hq : (r:ℝ)^2 ≤ 3*(3*N) := by
    linarith only [pow_le_pow_left₀ (by positivity) hu' 2, hs,sq_nonneg Q]
  have hL := log_minimum hn
  have hL' : 61 ≤ L (3*N) := by
      rw [L, Real.log_mul (by norm_num) (by positivity)]
      change 61 ≤ Real.log 3 + L N
      linarith only [hL,Real.log_three_gt_d9]
  have ht : L (3*N) ≤ 51/50 * L N := by
    rw [L, Real.log_mul (by norm_num) (by positivity)]
    change Real.log 3 + L N ≤ _
    linarith only [hL,Real.log_three_lt_d9]
  let : NeZero r := ⟨by omega⟩
  have hval := grid hg (by omega : 10^8 ≤ N) hL' hq hT htu htq
    (hβ.trans_eq (by unfold T Q; field_simp; ring))
  refine (single_le_sum (f := fun a => ‖GRHDeep.Weighted.grid N r a (taper N) β‖^2)
    (fun _ _ => sq_nonneg _) (mem_range.mpr hb)).trans (hval.trans ?_)
  calc
    _ = 73/50 * 22 * L (3*N)^4 * (N:ℝ)^2 / Q := by unfold T; field_simp
    _ ≤ 73/50 * 22 * (51/50 * L N)^4 * (1001/1000 * Q^2)^2 / Q := by gcongr
    _ = 73/50 * 22 * (51/50)^4 * (1001/1000)^2 * Q^3 * L N^4 := by field_simp
    _ ≤ 35 * Q^3 * L N^4 := by gcongr; norm_num

theorem lift_two {z w : ℂ} {A B U : ℝ} (hz : ‖z‖^2 ≤ A * U) (hw : ‖w‖^2 ≤ B * U) :
    ‖z+w‖^2 ≤ (1001/1000*A + 1001*B) * U := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le z w) 2).trans ?_
  linarith only [hz,hw,sq_nonneg (‖z‖ - 1000*‖w‖)]

theorem lower_order {N : ℕ} (hn : (591*10^10)^2 ≤ N) :
    40000 * (Nat.sqrt N : ℝ)^2 * L N^2 ≤
      1/10^6 * ((Nat.sqrt N : ℝ)^3 * L N^4) := by
  have hQ : (10:ℝ)^12 ≤ Nat.sqrt N := by
    exact_mod_cast Nat.le_sqrt'.mpr (by omega : (10^12)^2 ≤ N)
  have hL := log_minimum (x := N) (by exact_mod_cast hn)
  have hs : 1 ≤ L N^2 := one_le_pow₀ (by linarith)
  have hx := mul_le_mul hQ hs zero_le_one (Nat.cast_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left hx
    (show 0 ≤ (Nat.sqrt N : ℝ)^2 * L N^2 by positivity),
    show 0 ≤ (Nat.sqrt N : ℝ)^2 * L N^2 by positivity]

theorem arc_explicit (hg : PrimitiveGRH) (hN : (591*10^10)^2 ≤ N) (α : ℝ) (k : ℤ)
    (hr : 1 ≤ r) (hu : r ≤ 2 * Nat.sqrt N) (hb : b ∈ residues r)
    (hβ : |α - (b:ℝ)/r - k| ≤ 1 / (2 * (Nat.sqrt N : ℝ) * r)) :
    ‖primeSum N α - model N r b α‖^2 ≤
      36 * ((Nat.sqrt N : ℝ)^3 * L N^4) := by
  have hG := gridded hg hN hr hu (mem_range.mp (mem_filter.mp hb).1) hβ
  rw [← grid_identity, mul_assoc] at hG
  have he : ‖primeSum N α - mangoldt N α‖^2 ≤ 1/10^6 * ((Nat.sqrt N : ℝ)^3 * L N^4) := by
    refine (power_error (by omega : 16 ≤ N) α).trans (le_trans ?_ (lower_order hN))
    unfold L; gcongr; norm_num
  have hl := lift_two hG he
  rw [add_comm, sub_add_sub_cancel] at hl
  exact hl.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

end
end GRHSynthesisV2.Ternary
