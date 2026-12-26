module

/- Constants carried through GRHPillars.GridTask, CoDerivative, ArGrid and
   GRHApplications.Arc, Comparison, BinaryExceptional (Apache-2.0). -/
public import GRHDeep.BinarySpectrum
public import GRHApplications.BinaryExceptional

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeep.Binary
noncomputable section
open GRHPillars GRHPillars.Sharp GRHApplications Finset
open scoped Classical

theorem char_value (hg : PrimitiveGRH) (X : ℝ) (hX : 8 ≤ X)
    (l r q : ℕ) [NeZero q] (hl : X/4 ≤ l) (hr : (r:ℝ) ≤ 2*X) (hq : (q:ℝ) ≤ X)
    (χ : DirichletCharacter ℂ q) (Δ : ℝ) (hd : 1/X ≤ Δ) (hu : Δ ≤ 1/2) :
    (∫ β in -Δ..Δ, ‖charPoly χ l r β‖^2) ≤ 15 * 10^32 * Real.log (3*X)^4 * X * Δ := by
  have hx : 0 < X := by linarith
  have hd' : 0 < Δ := lt_of_lt_of_le (by positivity) hd
  by_cases hlr : l ≤ r
  · have hT : 1 ≤ X*Δ := by rw [mul_comm]; exact (div_le_iff₀ hx).mp hd
    have htu : X*Δ ≤ X := mul_le_of_le_one_right hx.le (by linarith)
    obtain ⟨G,D,hp⟩ := explicit_profile hg X (X*Δ) hX hT htu q hq χ
    refine (sharp_interval hX hd' hl hr hlr hp).trans ?_
    unfold budget amplitude L
    rw [mul_pow, ← pow_mul, ← mul_assoc, ← mul_assoc, show 2*2 = 4 by rfl]
    gcongr ?_ * _ * _ * _
    norm_num
  · simp only [charPoly, Finset.Icc_eq_empty_of_lt (lt_of_not_ge hlr), Finset.sum_empty,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      intervalIntegral.integral_zero]
    positivity

open GRHPillars.Derivative in
theorem char_energy (hg : PrimitiveGRH) (X : ℝ) (hX : 8 ≤ X)
    (l r q : ℕ) [NeZero q] (hl : X/4 ≤ l) (hr : (r:ℝ) ≤ 2*X) (hq : (q:ℝ) ≤ X)
    (χ : DirichletCharacter ℂ q) (Δ : ℝ) (hlo : 1/X ≤ Δ) (hhi : Δ ≤ 1/2) :
    (∫ β in -Δ..Δ, Ar.energy X (charPoly χ l r) β) ≤ 4 * 10^35 * Real.log (3*X)^4 * X * Δ := by
  unfold Ar.energy
  let C : ℝ := 15 * 10^32
  have hC : 0 < C := by unfold C; positivity
  have hx : 0 < X := by linarith
  have hd : 0 ≤ Δ := le_trans (by positivity) hlo
  have hsum := char_value hg X hX l r q hl hr hq χ Δ hlo hhi
  have hder := integral_d χ l r (K := C * Real.log (3*X)^4 * X * Δ) hx hr hd (by positivity)
    (fun j => char_value hg X hX _ r q (hl.trans (Nat.cast_le.mpr (le_max_left l (j+1)))) hr hq χ Δ hlo hhi)
  rw [intervalIntegral.integral_add ((continuous_sq χ l r).intervalIntegrable _ _)
    ((continuous_d χ l r X).intervalIntegrable _ _)]
  have hpi : (4 * Real.pi)^2 ≤ 256 := by
    exact (pow_le_pow_left₀ (by positivity)
      (show 4 * Real.pi ≤ 16 by linarith [Real.pi_lt_four]) 2).trans (by norm_num)
  refine (add_le_add hsum hder).trans ?_
  rw [← one_add_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  gcongr ?_ * _ * _ * _
  linarith only [hpi]

open GRHPillars.Ar in
theorem grid_explicit (hg : PrimitiveGRH) (X : ℝ) (hX : 8 ≤ X) :
    Grid X (10^36 * Real.log (3*X)^4) := by
  intro l r q hl hr hq hqx Δ hΔ hu
  let : NeZero q := ⟨Nat.ne_of_gt hq⟩
  have hx : 0 < X := by linarith
  have hd : 0 ≤ Δ := le_trans (by positivity) hΔ
  have hb := integrate_energy (range q) (fun a => energy X (gridSum l r q a))
    (fun χ : DirichletCharacter ℂ q => energy X (charPoly χ l r))
    (fun _ => energy_cont _ _ _) (fun _ => energy_cont _ _ _) hd (by positivity)
    (grid_pointwise (l := l) hX hr hqx)
    (fun χ => char_energy hg X hX l r q hl hr hqx χ Δ hΔ hu)
  rw [DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q] at hb
  refine hb.trans ((combine hX hd q (4 * 10^35)).trans ?_)
  gcongr
  norm_num

/-- The error on a single Dirichlet arc, including the omitted prime powers. -/
theorem arc_explicit (hg : PrimitiveGRH) :
    ∀ N : ℕ, 16 ≤ N → ∀ (α : ℝ) (r b : ℕ) (k : ℤ),
      1 ≤ r → r ≤ 2 * Nat.sqrt N → b ∈ residues r →
      |α - (b:ℝ)/r - k| ≤ 1 / (2 * (Nat.sqrt N : ℝ) * r) →
      ‖primeSum N α - model N r b α‖^2 ≤
        2 * 10^40 * (Nat.sqrt N : ℝ)^3 * Real.log (3 * (N:ℝ))^4 := by
  intro N hN α r b k hr hu hb hβ
  have hn : (16:ℝ) ≤ N := by exact_mod_cast hN
  have hG := Arc.gridded hN (by positivity : (0:ℝ) < 10^36) (grid_explicit hg (4 * N) (by linarith)) hr hu
    (mem_range.mp (mem_filter.mp hb).1) hβ
  rw [← Arc.grid_identity] at hG
  refine (pow_le_pow_left₀ (norm_nonneg _)
    (norm_sub_le_norm_sub_add_norm_sub _ (Arc.mangoldt N α) _) 2).trans ?_
  have h0 : 0 ≤ (Nat.sqrt N : ℝ)^3 * Real.log (3 * (N:ℝ))^4 := by positivity
  nlinarith only [h0, hG, Arc.power_error hN α, sq_nonneg
    (‖primeSum N α - Arc.mangoldt N α‖ - ‖Arc.mangoldt N α - model N r b α‖)]

private theorem norm_sq_add (z w : ℂ) : ‖z+w‖^2 ≤ 2 * (‖z‖^2 + ‖w‖^2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le z w) 2).trans ?_
  nlinarith only [sq_nonneg (‖z‖ - ‖w‖)]

theorem pointwise (hg : PrimitiveGRH) :
    ∀ N : ℕ, 16 ≤ N → ∀ x : ℝ, ‖discrepancy N x‖^2 ≤
      2 * 10^41 * (Nat.sqrt N : ℝ)^3 * Real.log (3 * (N:ℝ))^4 * totalMass N x := by
  let D : ℝ := 2 * 10^40
  have hD : 0 < D := by unfold D; positivity
  intro N hn x
  let U := (Nat.sqrt N : ℝ)^3 * Real.log (3 * (N:ℝ))^4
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
  rw [← add_mul, ← mul_assoc 4, mul_assoc (2 * 10^41)]
  have hn0 := model_mass_nonneg N x
  unfold totalMass
  gcongr ?_ * _ * _
  unfold D
  norm_num

theorem discrepancy_mean_square (hg : PrimitiveGRH) :
    ∀ N : ℕ, 16 ≤ N → (∫ x in (0:ℝ)..1, ‖discrepancy N x‖^2) ≤
      10^44 * Real.sqrt N * Real.log (3 * (N:ℝ))^5 * ((N:ℝ) / 2)^2 := by
  let D : ℝ := 2 * 10^41
  have hD : 0 < D := by unfold D; positivity
  intro N hN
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
        (((total_cont N).const_mul A).intervalIntegrable _ _) (fun x _ => pointwise hg N hN x)
    _ ≤ A * (96 * N * L) := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (total_mass hN) hA
    _ ≤ D * (Real.sqrt N * N) * L^4 * (96 * N * L) := by
      unfold A
      gcongr
    _ = 384 * D * Real.sqrt N * L^5 * ((N:ℝ)/2)^2 := by ring
    _ ≤ _ := by
      unfold L at *
      gcongr ?_ * _ * _ * _
      unfold D
      norm_num

end
end GRHDeep.Binary
