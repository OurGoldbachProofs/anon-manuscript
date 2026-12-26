module

/- Adapted from GRHDeepExt.GoldbachArc and GRHApplications.ArcEnergy
   (Apache-2.0). Translate Sobolev at width 1/(40N) and retain the
   overlap of the two summation intervals in Bessel's inequality. -/
public import GRHApex.TernaryGrid
public import GRHApex.TernaryRankin
public import GRHDeepExt.GoldbachArc

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHApex.Ternary
noncomputable section
open GRHPillars GRHPillars.Sharp GRHApplications Finset
open scoped Classical

theorem log_minimum {x : ℝ} (hx : (10:ℝ)^58 ≤ x) : 132 ≤ L x := by
  have h10 : 2277/1000 ≤ Real.log 10 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 5/4)
    rw [show (10:ℝ) = (5/4)*2^3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    push_cast
    linarith only [h, Real.log_two_gt_d9]
  have hp : 0 < x := lt_of_lt_of_le (by positivity) hx
  have he := Real.log_le_log (by positivity) (hx.trans (by linarith : x ≤ 3*x))
  rw [Real.log_pow] at he
  push_cast at he
  unfold L
  linarith

theorem gridded (hg : PrimitiveGRH) {N r b : ℕ} {β : ℝ} (hN : 100 ≤ N) (hQbig : 100 ≤ N.sqrt)
    (hl0 : 132 ≤ L N)
    (hr : 1 ≤ r) (hu : r ≤ 2 * Nat.sqrt N) (hb : b < r)
    (hβ : |β| ≤ 1 / (2 * (Nat.sqrt N : ℝ) * r)) :
    ‖gridSum N (6*N) r b β‖ ^ 2 ≤
      24300000000 * (Nat.sqrt N : ℝ)^3 * Real.log (3 * (N:ℝ))^6 := by
  have hQ : (4:ℝ) ≤ Nat.sqrt N := by
    exact_mod_cast (Nat.le_sqrt.mpr (le_trans (by norm_num) hN) : 4 ≤ Nat.sqrt N)
  have hn : (100:ℝ) ≤ N := by exact_mod_cast hN
  have hQp : (0:ℝ) < Nat.sqrt N := by linarith
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hrp : (0:ℝ) < r := by linarith
  have hQR : (Nat.sqrt N : ℝ)*r ≤ 2 * (N:ℝ) := by
    have ha : (r:ℝ) ≤ 2 * Nat.sqrt N := by exact_mod_cast hu
    have hs : (Nat.sqrt N : ℝ)*Nat.sqrt N ≤ N := by exact_mod_cast Nat.sqrt_le N
    linarith only [mul_le_mul_of_nonneg_left ha hQp.le, hs]
  have hδ : 1 / (4 * (N:ℝ)) ≤ 1 / (2 * (Nat.sqrt N : ℝ) * r) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  let Δ := 11 / (20 * (Nat.sqrt N : ℝ) * r)
  have hδ' : |β| + 1 / (10 * (4 * (N:ℝ))) ≤ Δ := by
    refine (add_le_add hβ (show 1 / (10 * (4 * (N:ℝ))) ≤ 1/(20*(Nat.sqrt N:ℝ)*r) from
      one_div_le_one_div_of_le (by positivity) (by linarith only [hQR]))).trans_eq ?_
    unfold Δ
    field_simp
    ring
  have hΔ : 1 / (4 * (N:ℝ)) ≤ Δ := by
    refine hδ.trans ?_
    unfold Δ
    field_simp
    norm_num
  have hδu : Δ ≤ 1/2 := by
    unfold Δ
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hQ,hr']
  have hrx : (r:ℝ) ≤ 4 * N := by
    exact_mod_cast (show r ≤ 4 * N by have := Nat.sqrt_le_self N; omega)
  have hL' : 132 ≤ L (4 * N) :=
    hl0.trans (Real.log_le_log (by positivity) (by linarith : 3 * (N:ℝ) ≤ 3 * (4*N)))
  have hgrid := grid hg (4*N) (by linarith) hL' N (6*N) r (by linarith) (by push_cast; linarith)
    hr hrx Δ hΔ hδu
  have hd : ContDiff ℝ 1 (gridSum N (6*N) r b) := by
    unfold gridSum phase
    have hc : ContDiff ℝ 1 ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
    simp only [Complex.ofReal_mul]
    fun_prop
  have hn' (a : ℕ) : 0 ≤ ∫ t in -Δ..Δ, Ar.energy (10 * (4 * N)) (gridSum N (6*N) r a) t :=
    intervalIntegral.integral_nonneg (neg_le_self (le_trans (by positivity) hΔ))
      (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
  refine (Arc.energy_translate hd (by positivity) hδ' ((single_le_sum (f := fun a =>
    ∫ t in -Δ..Δ, Ar.energy (10 * (4 * N)) (gridSum N (6*N) r a) t)
    (fun a _ => hn' a) (mem_range.mpr hb)).trans hgrid)).trans ?_
  let C : ℝ := 108000000
  have hC : 0 < C := by unfold C; positivity
  have hl : 0 ≤ Real.log (3 * (4 * (N:ℝ))) := Real.log_nonneg (by linarith)
  calc
    _ = 176 * C * (N:ℝ)^2 * Real.log (3 * (4 * N : ℝ))^6 / Nat.sqrt N := by
      unfold C Δ L
      field_simp
      ring
    _ ≤ 176 * C * ((103/100) * (Nat.sqrt N : ℝ)^2)^2 * ((103/100) * Real.log (3 * (N:ℝ)))^6 /
        Nat.sqrt N := by
      have hs : (N:ℝ) ≤ 103/100 * (Nat.sqrt N : ℝ)^2 := by
        have h100 : (100:ℝ) ≤ N.sqrt := by exact_mod_cast hQbig
        have hs1 : (N:ℝ) ≤ ((Nat.sqrt N : ℝ)+1)^2 := by exact_mod_cast (Nat.lt_succ_sqrt' N).le
        nlinarith only [hs1,h100,sq_nonneg ((N.sqrt:ℝ)-100)]
      have ht : Real.log (3*(4*(N:ℝ))) ≤ 103/100 * Real.log (3*(N:ℝ)) := by
        rw [show 3*(4*(N:ℝ)) = 4*(3*(N:ℝ)) by ring,Real.log_mul (by norm_num) (by positivity)]
        unfold L at hl0
        linarith only [hl0, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
      gcongr
    _ = (176 * (103/100)^8) * C * (Nat.sqrt N : ℝ)^3 * Real.log (3 * (N:ℝ))^6 := by
      field_simp
    _ ≤ _ := by unfold C; gcongr; norm_num

/-- The error on a single Dirichlet arc, including the omitted prime powers. -/
theorem arc_explicit (hg : PrimitiveGRH) :
    ∀ N : ℕ, (10^29)^2 ≤ N → ∀ (α : ℝ) (r b : ℕ) (k : ℤ),
      1 ≤ r → r ≤ 2 * Nat.sqrt N → b ∈ residues r →
      |α - (b:ℝ)/r - k| ≤ 1 / (2 * (Nat.sqrt N : ℝ) * r) →
      ‖primeSum N α - model N r b α‖^2 ≤
        27 * 10^9 * (Nat.sqrt N : ℝ)^3 * Real.log (3 * (N:ℝ))^6 := by
  intro N hBig α r b k hr hu hb hβ
  have hN : 16 ≤ N := le_trans (by norm_num) hBig
  have hQbig : 100 ≤ N.sqrt := Nat.le_sqrt'.mpr (le_trans (by norm_num) hBig)
  have hlarge : (10:ℝ)^58 ≤ N := by
    exact_mod_cast (le_trans (by norm_num : 10^58 ≤ (10^29:ℕ)^2) hBig)
  have hlg := log_minimum hlarge
  have hn : (16:ℝ) ≤ N := by exact_mod_cast hN
  have hG := gridded hg (N := N) (le_trans (by norm_num) hBig) hQbig hlg hr hu
    (mem_range.mp (mem_filter.mp hb).1) hβ
  rw [← Arc.grid_identity] at hG
  refine (pow_le_pow_left₀ (norm_nonneg _)
    (norm_sub_le_norm_sub_add_norm_sub _ (Arc.mangoldt N α) _) 2).trans ?_
  have h0 : 0 ≤ (Nat.sqrt N : ℝ)^3 * Real.log (3 * (N:ℝ))^6 := by positivity
  have he := (Arc.power_error hN α).trans (show _ ≤ 384 * ((Nat.sqrt N : ℝ)^3 *
      Real.log (3 * (N:ℝ))^6) by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (GRHDeepExt.Ternary.old_four hN) (by norm_num))
  nlinarith only [h0, hG, he, sq_nonneg
    (10 * ‖primeSum N α - Arc.mangoldt N α‖ - ‖Arc.mangoldt N α - model N r b α‖)]

private theorem norm_sq_add (z w : ℂ) : ‖z+w‖^2 ≤ 11/10 * ‖z‖^2 + 11 * ‖w‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le z w) 2).trans ?_
  nlinarith only [sq_nonneg (‖z‖ - 10 * ‖w‖)]

theorem pointwise (hg : PrimitiveGRH) :
    ∀ N : ℕ, (10^29)^2 ≤ N → ∀ x : ℝ, ‖discrepancy N x‖^2 ≤
      12 * 10^10 * (Nat.sqrt N : ℝ)^3 * Real.log (3 * (N:ℝ))^6 * totalMass N x := by
  let D : ℝ := 27 * 10^9
  have hD : 0 < D := by unfold D; positivity
  intro N hBig x
  have hn : 16 ≤ N := le_trans (by norm_num) hBig
  let U := (Nat.sqrt N : ℝ)^3 * Real.log (3 * (N:ℝ))^6
  have hU : 0 ≤ U := by unfold U; positivity
  obtain ⟨r,b,k,hr,hu,hb,hx,ht⟩ := farey_model N hn x
  have he : ‖primeSum N x - model N r b x‖^2 ≤ D * U := by
    simpa only [U, D, mul_assoc] using arc_explicit hg N hBig x r b k hr hu hb hx
  let M := if r ≤ Nat.sqrt N then model N r b x else 0
  have hm : ‖M‖^2 ≤ modelMass N x := by
    unfold M
    split
    · next h => exact model_le_mass x hr h hb
    · simpa using model_mass_nonneg N x
  have hR : ‖modelSquare N x - M^2‖ ≤ 100000 * U := by
    have hid : M^2 = if r ≤ Nat.sqrt N then model N r b x ^ 2 else 0 := by
      unfold M
      split <;> simp
    rw [hid]
    refine ht.trans ?_
    unfold U
    rw [← mul_assoc]
    have h1 := log_scale (show 1 ≤ N by omega)
    gcongr
    norm_num
  have hE : ‖primeSum N x - M‖^2 ≤ (11/10 * D + 11 * 40000) * U := by
    unfold M
    split
    · exact he.trans (mul_le_mul_of_nonneg_right (by linarith) hU)
    · next h =>
      have hx' : ‖model N r b x‖^2 ≤ 40000 * U := by
        refine (model_large_denominator x hn (lt_of_not_ge h) hu hb).trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (GRHDeepExt.Ternary.old_four hn) (by norm_num)
      rw [sub_zero]
      have hsum := norm_sq_add (primeSum N x - model N r b x) (model N r b x)
      rw [sub_add_cancel] at hsum
      linarith only [he, hx', hsum]
  refine (comparison_inequality hm (model_square_norm N x) hE hR).trans ?_
  rw [← add_mul, ← mul_assoc 4, mul_assoc (12 * 10^10)]
  have hn0 := model_mass_nonneg N x
  unfold totalMass
  gcongr ?_ * _ * _
  unfold D
  norm_num

theorem discrepancy_mean_square (hg : PrimitiveGRH) :
    ∀ N : ℕ, (10^29)^2 ≤ N → (∫ x in (0:ℝ)..1, ‖discrepancy N x‖^2) ≤
      85 * 10^10 * Real.sqrt N * Real.log (3 * (N:ℝ))^7 * (15/4 * (N:ℝ))^2 := by
  let D : ℝ := 12 * 10^10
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
  let A := D * (Nat.sqrt N : ℝ)^3 * L^6
  have hA : 0 ≤ A := by unfold A; positivity
  calc
    _ ≤ ∫ x in (0:ℝ)..1, A * totalMass N x := by
      exact intervalIntegral.integral_mono_on zero_le_one
        (((discrepancy_cont N).norm.pow 2).intervalIntegrable _ _)
        (((total_cont N).const_mul A).intervalIntegrable _ _) (fun x _ => pointwise hg N hBig x)
    _ ≤ A * (96 * N * L) := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (total_mass hN) hA
    _ ≤ D * (Real.sqrt N * N) * L^6 * (96 * N * L) := by
      unfold A
      gcongr
    _ = (512/75) * D * Real.sqrt N * L^7 * (15/4 * (N:ℝ))^2 := by ring
    _ ≤ _ := by
      unfold L at *
      gcongr ?_ * _ * _ * _
      unfold D
      norm_num

theorem exceptional_block (hg : PrimitiveGRH) (N : ℕ) (hN : (10^29)^2 ≤ N) :
    ((exceptions (6*N-7) (8*N)).card : ℝ) ≤
      85 * 10^10 * Real.sqrt N * Real.log (3 * (N:ℝ)) ^ 7 := by
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  refine le_of_mul_le_mul_right (le_trans ?_ (discrepancy_mean_square hg N hN)) (by positivity)
  refine le_trans ?_ (coeff_bessel (exceptions (6*N-7) (8*N)) _ (discrepancy_cont N))
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun m hm => pow_le_pow_left₀ (by positivity) (coefficient N hN m hm) 2

end
end GRHApex.Ternary
