module

/- Adapted from GRHApplications.ArcEnergy, Comparison and GRHDeep.BinaryArc,
   ExplicitBinary (Apache-2.0). Here the large block permits a much closer
   estimate of both the floor of the square root and the logarithm. -/
public import GRHDeepExt.GoldbachGrid
public import GRHDeep.ExplicitBinary

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeepExt.Ternary
noncomputable section
open GRHPillars GRHPillars.Sharp GRHApplications Finset
open scoped Classical

theorem log_minimum {x : ℝ} (hx : (10:ℝ)^76 ≤ x) : 150 ≤ L x := by
  have h10 : 2 ≤ Real.log 10 := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 2^3) (by norm_num : (2:ℝ)^3 ≤ 10)
    rw [Real.log_pow] at h
    push_cast at h
    linarith [Real.log_two_gt_d9]
  have hp : 0 < x := lt_of_lt_of_le (by positivity) hx
  have he := Real.log_le_log (by positivity) (hx.trans (by linarith : x ≤ 3*x))
  rw [Real.log_pow] at he
  push_cast at he
  unfold L
  linarith

theorem old_four {N : ℕ} (hN : 16 ≤ N) :
    (Nat.sqrt N : ℝ)^3 * Real.log (3 * (N:ℝ))^4 ≤
      (Nat.sqrt N : ℝ)^3 * Real.log (3 * (N:ℝ))^6 :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (log_scale (by omega)) (by decide)) (by positivity)

theorem gridded {N r b : ℕ} {β C : ℝ} (hN : 16 ≤ N) (hQbig : 100 ≤ N.sqrt)
    (hl0 : 150 ≤ L N) (hC : 0 < C)
    (g : Grid (4 * N) (C * Real.log (3 * (4 * N)) ^ 6))
    (hr : 1 ≤ r) (hu : r ≤ 2 * Nat.sqrt N) (hb : b < r)
    (hβ : |β| ≤ 1 / (2 * (Nat.sqrt N : ℝ) * r)) :
    ‖gridSum N (6*N) r b β‖ ^ 2 ≤
      41 * C * (Nat.sqrt N : ℝ)^3 * Real.log (3 * (N:ℝ))^6 := by
  have hQ : (4:ℝ) ≤ Nat.sqrt N := by
    exact_mod_cast (Nat.le_sqrt.mpr hN : 4 ≤ Nat.sqrt N)
  have hn : (16:ℝ) ≤ N := by exact_mod_cast hN
  have hQp : (0:ℝ) < Nat.sqrt N := by linarith
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hrp : (0:ℝ) < r := by linarith
  have hQR : (Nat.sqrt N : ℝ)*r ≤ 2 * (N:ℝ) := by
    have ha : (r:ℝ) ≤ 2 * Nat.sqrt N := by exact_mod_cast hu
    have hs : (Nat.sqrt N : ℝ)*Nat.sqrt N ≤ N := by exact_mod_cast Nat.sqrt_le N
    linarith only [mul_le_mul_of_nonneg_left ha hQp.le, hs]
  have hδ : 1 / (4 * (N:ℝ)) ≤ 1 / (2 * (Nat.sqrt N : ℝ) * r) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hδ' : |β| + 1 / (4 * (N:ℝ)) ≤ 1 / ((Nat.sqrt N : ℝ) * r) := by
    refine (add_le_add hβ hδ).trans_eq ?_
    field_simp
    ring
  have hδu : 1 / ((Nat.sqrt N : ℝ) * r) ≤ 1/2 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith only [hQ, hr'])
  have hrx : (r:ℝ) ≤ 4 * N := by
    exact_mod_cast (show r ≤ 4 * N by have := Nat.sqrt_le_self N; omega)
  refine (Arc.grid_arc g (by positivity) (by linarith)
    (by push_cast; linarith) hr hrx hb hδ' hδu).trans ?_
  have hl : 0 ≤ Real.log (3 * (4 * (N:ℝ))) := Real.log_nonneg (by linarith)
  calc
    _ = 32 * C * (N:ℝ)^2 * Real.log (3 * (4 * N : ℝ))^6 / Nat.sqrt N := by
      field_simp
      ring
    _ ≤ 32 * C * ((103/100) * (Nat.sqrt N : ℝ)^2)^2 * ((103/100) * Real.log (3 * (N:ℝ)))^6 /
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
    _ = (32 * (103/100)^8) * C * (Nat.sqrt N : ℝ)^3 * Real.log (3 * (N:ℝ))^6 := by
      field_simp
    _ ≤ _ := by gcongr; norm_num

/-- The error on a single Dirichlet arc, including the omitted prime powers. -/
theorem arc_explicit (hg : PrimitiveGRH) :
    ∀ N : ℕ, (10^38)^2 ≤ N → ∀ (α : ℝ) (r b : ℕ) (k : ℤ),
      1 ≤ r → r ≤ 2 * Nat.sqrt N → b ∈ residues r →
      |α - (b:ℝ)/r - k| ≤ 1 / (2 * (Nat.sqrt N : ℝ) * r) →
      ‖primeSum N α - model N r b α‖^2 ≤
        5 * 10^18 * (Nat.sqrt N : ℝ)^3 * Real.log (3 * (N:ℝ))^6 := by
  intro N hBig α r b k hr hu hb hβ
  have hN : 16 ≤ N := le_trans (by norm_num) hBig
  have hQbig : 100 ≤ N.sqrt := Nat.le_sqrt'.mpr (le_trans (by norm_num) hBig)
  have hlarge : (10:ℝ)^76 ≤ N := by
    exact_mod_cast (le_trans (by norm_num : 10^76 ≤ (10^38:ℕ)^2) hBig)
  have hlg := log_minimum hlarge
  have hn : (16:ℝ) ≤ N := by exact_mod_cast hN
  have hG := gridded hN hQbig hlg (by positivity : (0:ℝ) < 11 * 10^16)
    (grid hg (4 * N) (by linarith) (log_minimum (hlarge.trans (by linarith)))) hr hu
    (mem_range.mp (mem_filter.mp hb).1) hβ
  rw [← Arc.grid_identity] at hG
  refine (pow_le_pow_left₀ (norm_nonneg _)
    (norm_sub_le_norm_sub_add_norm_sub _ (Arc.mangoldt N α) _) 2).trans ?_
  have h0 : 0 ≤ (Nat.sqrt N : ℝ)^3 * Real.log (3 * (N:ℝ))^6 := by positivity
  have he := (Arc.power_error hN α).trans (show _ ≤ 384 * ((Nat.sqrt N : ℝ)^3 *
      Real.log (3 * (N:ℝ))^6) by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (old_four hN) (by norm_num))
  nlinarith only [h0, hG, he, sq_nonneg
    (10 * ‖primeSum N α - Arc.mangoldt N α‖ - ‖Arc.mangoldt N α - model N r b α‖)]

private theorem norm_sq_add (z w : ℂ) : ‖z+w‖^2 ≤ 11/10 * ‖z‖^2 + 11 * ‖w‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le z w) 2).trans ?_
  nlinarith only [sq_nonneg (‖z‖ - 10 * ‖w‖)]

theorem pointwise (hg : PrimitiveGRH) :
    ∀ N : ℕ, (10^38)^2 ≤ N → ∀ x : ℝ, ‖discrepancy N x‖^2 ≤
      23 * 10^18 * (Nat.sqrt N : ℝ)^3 * Real.log (3 * (N:ℝ))^6 * totalMass N x := by
  let D : ℝ := 5 * 10^18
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
        exact mul_le_mul_of_nonneg_left (old_four hn) (by norm_num)
      rw [sub_zero]
      have hsum := norm_sq_add (primeSum N x - model N r b x) (model N r b x)
      rw [sub_add_cancel] at hsum
      linarith only [he, hx', hsum]
  refine (comparison_inequality hm (model_square_norm N x) hE hR).trans ?_
  rw [← add_mul, ← mul_assoc 4, mul_assoc (23 * 10^18)]
  have hn0 := model_mass_nonneg N x
  unfold totalMass
  gcongr ?_ * _ * _
  unfold D
  norm_num

theorem discrepancy_mean_square (hg : PrimitiveGRH) :
    ∀ N : ℕ, (10^38)^2 ≤ N → (∫ x in (0:ℝ)..1, ‖discrepancy N x‖^2) ≤
      9 * 10^21 * Real.sqrt N * Real.log (3 * (N:ℝ))^7 * ((N:ℝ) / 2)^2 := by
  let D : ℝ := 23 * 10^18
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
    _ = 384 * D * Real.sqrt N * L^7 * ((N:ℝ)/2)^2 := by ring
    _ ≤ _ := by
      unfold L at *
      gcongr ?_ * _ * _ * _
      unfold D
      norm_num

theorem exceptional_block (hg : PrimitiveGRH) (N : ℕ) (hN : (10^38)^2 ≤ N) :
    ((exceptions (4*N) (8*N)).card : ℝ) ≤
      9 * 10^21 * Real.sqrt N * Real.log (3 * (N:ℝ)) ^ 7 := by
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  refine le_of_mul_le_mul_right (le_trans ?_ (discrepancy_mean_square hg N hN)) (by positivity)
  refine le_trans ?_ (coeff_bessel (exceptions (4*N) (8*N)) _ (discrepancy_cont N))
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun m hm => pow_le_pow_left₀ (by positivity) (GRHDeep.Binary.coefficient N hN m hm) 2

end
end GRHDeepExt.Ternary
