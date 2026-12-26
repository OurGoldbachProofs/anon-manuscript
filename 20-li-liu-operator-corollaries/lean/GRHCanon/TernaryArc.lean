module

/- Adapts GRHApex.TernaryArc, GRHDeep.BinaryGrid, BinaryFarey and
   BinaryThree (Apache-2.0). Cut the Mellin spectrum at 52N/(Qr). -/
public import GRHCanon.TernaryGrid

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHCanon.Ternary
noncomputable section
open GRHPillars GRHPillars.Sharp GRHDeep.Weighted Finset
open GRHApplications (residues)
open scoped Classical

variable {N r b : ℕ}

theorem log_minimum {x : ℝ} (hx : (10:ℝ)^36 ≤ x) : 82 ≤ L x := by
  have h10 : 2277/1000 ≤ Real.log 10 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 5/4)
    rw [show (10:ℝ) = (5/4)*2^3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    push_cast
    linarith only [h, Real.log_two_gt_d9]
  have hp : 0 < x := lt_of_lt_of_le (by positivity) hx
  have he := Real.log_le_log (by positivity) hx
  rw [Real.log_pow] at he
  push_cast at he
  rw [L, Real.log_mul (by norm_num) hp.ne']
  linarith only [he, h10, Real.log_three_gt_d9]

theorem gridded (hg : PrimitiveGRH) (hN : 10^36 ≤ N)
    (hr : 1 ≤ r) (hu : r ≤ 2 * Nat.sqrt N) (hb : b < r)
    {β : ℝ} (hβ : |β| ≤ 1 / (2 * (Nat.sqrt N : ℝ) * r)) :
    ‖GRHDeep.Weighted.grid N r b (taper N) β‖^2 ≤
      75000 * (Nat.sqrt N : ℝ)^3 * L N^4 := by
  let Q : ℝ := Nat.sqrt N
  have hn : (10:ℝ)^36 ≤ N := by exact_mod_cast hN
  have hQ : 1000 ≤ Q := by
    unfold Q; exact_mod_cast (Nat.le_sqrt'.mpr (by omega : 1000^2 ≤ N))
  have hp : 0 < Q := by linarith
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hu' : (r:ℝ) ≤ 2 * Q := by unfold Q; exact_mod_cast hu
  have hs : Q^2 ≤ N := by unfold Q; exact_mod_cast Nat.le_sqrt'.mp le_rfl
  have hn' : (N:ℝ) ≤ 51/50 * Q^2 := by
    have h : (N:ℝ) ≤ (Q+1)^2 := by unfold Q; exact_mod_cast (Nat.lt_succ_sqrt' N).le
    linarith only [h,hQ,sq_nonneg (Q-1000)]
  have hQR : Q*r ≤ 2 * (N:ℝ) := by
    linarith only [mul_le_mul_of_nonneg_left hu' hp.le, hs]
  let T := 52 * (N:ℝ) / (Q*r)
  have hT : 26 ≤ T := by
    rw [show T = 52 * (N:ℝ) / (Q*r) from rfl, le_div_iff₀ (by positivity)]
    linarith only [hQR]
  have htu : T ≤ 3*N := by
    unfold T
    rw [div_le_iff₀ (by positivity)]
    have h : 1000 ≤ Q*r := hQ.trans (le_mul_of_one_le_right hp.le hr')
    linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) N),
      Nat.cast_nonneg (α := ℝ) N]
  have htr : (r:ℝ)*(2+T) ≤ 60*Q := by
    have h : r*T ≤ 54*Q := by
      unfold T
      field_simp
      linarith only [hn', sq_nonneg Q]
    linarith only [h,hu',hp]
  have htq : ((r:ℝ)*(2+T))^2 ≤ 10000 * (3*N) := by
    have ht : 0 < T := by linarith
    linarith only [pow_le_pow_left₀ (by positivity) htr 2,hs,sq_nonneg Q]
  have hq : (r:ℝ)^2 ≤ 3*(3*N) := by
    linarith only [pow_le_pow_left₀ (by positivity) hu' 2, hs,sq_nonneg Q]
  have hL := log_minimum hn
  have hL' : 82 ≤ L (3*N) :=
    hL.trans (Real.log_le_log (by positivity) (by linarith : 3 * (N:ℝ) ≤ 3 * (3*N)))
  have ht : L (3*N) ≤ 51/50 * L N := by
    rw [L, Real.log_mul (by norm_num) (by positivity)]
    change Real.log 3 + L N ≤ _
    linarith only [hL,Real.log_three_lt_d9]
  let : NeZero r := ⟨by omega⟩
  have hval := grid hg (by omega : 10^6 ≤ N) hL' hq hT htu htq
    (hβ.trans_eq (by unfold T Q; field_simp; ring))
  refine (single_le_sum (f := fun a => ‖GRHDeep.Weighted.grid N r a (taper N) β‖^2)
    (fun _ _ => sq_nonneg _) (mem_range.mpr hb)).trans (hval.trans ?_)
  calc
    _ = 1270 * 52 * L (3*N)^4 * (N:ℝ)^2 / Q := by unfold T; field_simp
    _ ≤ 1270 * 52 * (51/50 * L N)^4 * (51/50 * Q^2)^2 / Q := by gcongr
    _ = 1270 * 52 * (51/50)^6 * Q^3 * L N^4 := by field_simp
    _ ≤ 75000 * Q^3 * L N^4 := by gcongr; norm_num

theorem lift_two {z w : ℂ} {A B U : ℝ} (hz : ‖z‖^2 ≤ A * U) (hw : ‖w‖^2 ≤ B * U) :
    ‖z+w‖^2 ≤ (101/100*A + 101*B) * U := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le z w) 2).trans ?_
  linarith only [hz,hw,sq_nonneg (‖z‖ - 100*‖w‖)]

theorem arc_explicit (hg : PrimitiveGRH) (hN : 10^36 ≤ N) (α : ℝ) (k : ℤ)
    (hr : 1 ≤ r) (hu : r ≤ 2 * Nat.sqrt N) (hb : b ∈ residues r)
    (hβ : |α - (b:ℝ)/r - k| ≤ 1 / (2 * (Nat.sqrt N : ℝ) * r)) :
    ‖primeSum N α - model N r b α‖^2 ≤
      76000 * ((Nat.sqrt N : ℝ)^3 * L N^4) := by
  have hG := gridded hg hN hr hu (mem_range.mp (mem_filter.mp hb).1) hβ
  rw [← grid_identity, mul_assoc] at hG
  have hQ : (1:ℝ) ≤ Nat.sqrt N := by
    exact_mod_cast Nat.sqrt_pos.mpr (show 0 < N by omega)
  have hL := log_minimum (x := N) (by exact_mod_cast hN)
  have he : ‖primeSum N α - mangoldt N α‖^2 ≤ 1 * ((Nat.sqrt N : ℝ)^3 * L N^4) := by
    refine (power_error (by omega : 16 ≤ N) α).trans ?_
    change 384 * _ * L N^2 ≤ _
    calc
      _ ≤ 384 * (Nat.sqrt N : ℝ)^3 * L N^2 := by gcongr; norm_num
      _ = (Nat.sqrt N : ℝ)^3 * (384 * L N^2) := by ring
      _ ≤ _ := by
        rw [one_mul]
        gcongr
        linarith only [mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 82) hL 2) (sq_nonneg (L N)),sq_nonneg (L N)]
  have hl := lift_two hG he
  rw [add_comm, sub_add_sub_cancel] at hl
  exact hl.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

end
end GRHCanon.Ternary
