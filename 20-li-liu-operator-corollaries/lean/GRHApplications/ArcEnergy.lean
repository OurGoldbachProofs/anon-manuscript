module

public import GRHPillars.GridEndpoint
public import GRHApplications.Totient

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHApplications.Arc
noncomputable section
open Finset GRHPillars GRHPillars.Ar MeasureTheory Filter

/-- Translate the Sobolev estimate inside the prescribed grid interval. -/
theorem energy_translate {P : ℝ → ℂ} (hd : ContDiff ℝ 1 P)
    {X Δ β C : ℝ} (hx : 0 < X) (hβ : |β| + 1/X ≤ Δ)
    (h : (∫ t in -Δ..Δ, energy X P t) ≤ C) :
    ‖P β‖^2 ≤ 2 * C * X := by
  let F := fun t => P (t + β)
  have hf : ContDiff ℝ 1 F := hd.comp (contDiff_id.add contDiff_const)
  have he : Continuous (energy X P) :=
    (hd.continuous.norm.pow 2).add (((hd.continuous_deriv le_rfl).div_const _).norm.pow 2)
  have hi : (∫ t in -(1/X)..1/X, energy X F t) ≤ C := by
    have hshift (t : ℝ) : energy X F t = energy X P (t + β) := by
      rw [energy, energy, show F = fun t => P (t + β) from rfl, deriv_comp_add_const]
    simp_rw [hshift]
    rw [intervalIntegral.integral_comp_add_right]
    have hn : 0 ≤ᵐ[volume.restrict (Set.Ioc (-Δ) Δ)] energy X P :=
      Eventually.of_forall fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
    exact (intervalIntegral.integral_mono_interval
      (by linarith only [hβ, neg_le_abs β])
      (by linarith only [show (0:ℝ) < 1/X by positivity])
      (by linarith only [hβ, le_abs_self β]) hn (he.intervalIntegrable _ _)).trans h
  simpa only [F, zero_add] using energy_at_zero hf hx hi

/-- One nonnegative summand of the grid accounts for the whole short arc
around a fixed rational, including the normalized derivative. -/
theorem grid_arc {l u r b : ℕ} {X Δ β C : ℝ} (g : Grid X C)
    (hx : 0 < X) (hl : X/4 ≤ l) (hu : (u:ℝ) ≤ 2*X)
    (hr : 1 ≤ r) (hrx : (r:ℝ) ≤ X) (hb : b < r)
    (hβ : |β| + 1/X ≤ Δ) (hΔ : Δ ≤ 1/2) :
    ‖gridSum l u r b β‖ ^ 2 ≤ 2 * (C*r*X*Δ) * X := by
  have hδ : 1/X ≤ Δ := by linarith only [hβ, abs_nonneg β]
  have hδ0 : 0 ≤ Δ := (by positivity : 0 ≤ 1/X).trans hδ
  have hd : ContDiff ℝ 1 (gridSum l u r b) := by
    unfold gridSum phase
    have hc : ContDiff ℝ 1 ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
    simp only [Complex.ofReal_mul]
    fun_prop
  have hn (a : ℕ) : 0 ≤ ∫ t in -Δ..Δ, energy X (gridSum l u r a) t :=
    intervalIntegral.integral_nonneg (neg_le_self hδ0)
      (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
  exact energy_translate hd hx hβ ((single_le_sum (f := fun a =>
    ∫ t in -Δ..Δ, energy X (gridSum l u r a) t)
    (fun a _ => hn a) (mem_range.mpr hb)).trans (g l u r hl hu hr hrx Δ hδ hΔ))

theorem scale {N : ℕ} (hN : 1 ≤ N) :
    (N:ℝ) ≤ 4 * (Nat.sqrt N : ℝ)^2 := by
  have hQ : 1 ≤ Nat.sqrt N := Nat.sqrt_pos.mpr hN
  calc
    (N:ℝ) ≤ ((Nat.sqrt N : ℝ)+1)^2 := by exact_mod_cast (Nat.lt_succ_sqrt' N).le
    _ ≤ (2 * (Nat.sqrt N : ℝ))^2 := by
      gcongr
      linarith only [show (1:ℝ) ≤ Nat.sqrt N by exact_mod_cast hQ]
    _ = _ := by ring

theorem log_bound {N : ℕ} (hN : 16 ≤ N) :
    Real.log (3 * (4 * (N:ℝ))) ≤ 2 * Real.log (3 * (N:ℝ)) := by
  have h : (16:ℝ) ≤ N := by exact_mod_cast hN
  have hh : 3 * (4 * (N:ℝ)) ≤ (3 * (N:ℝ))^2 := by nlinarith only [h]
  simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log (by positivity) hh

/-- The square-root cutoff permits a common outer radius 1/(Qr), even at
the largest admissible denominator r = 2Q. -/
theorem gridded {N r b : ℕ} {β C : ℝ} (hN : 16 ≤ N) (hC : 0 < C)
    (g : Grid (4 * N) (C * Real.log (3 * (4 * N)) ^ 4))
    (hr : 1 ≤ r) (hu : r ≤ 2 * Nat.sqrt N) (hb : b < r)
    (hβ : |β| ≤ 1 / (2 * (Nat.sqrt N : ℝ) * r)) :
    ‖gridSum N (6*N) r b β‖ ^ 2 ≤
      8192 * C * (Nat.sqrt N : ℝ)^3 * Real.log (3 * (N:ℝ))^4 := by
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
  refine (grid_arc g (by positivity) (by linarith)
    (by push_cast; linarith) hr hrx hb hδ' hδu).trans ?_
  have hl : 0 ≤ Real.log (3 * (4 * (N:ℝ))) := Real.log_nonneg (by linarith)
  calc
    _ = 32 * C * (N:ℝ)^2 * Real.log (3 * (4 * N : ℝ))^4 / Nat.sqrt N := by
      field_simp
      ring
    _ ≤ 32 * C * (4 * (Nat.sqrt N : ℝ)^2)^2 * (2 * Real.log (3 * (N:ℝ)))^4 /
        Nat.sqrt N := by
      have hs := scale (show 1 ≤ N by omega)
      have ht := log_bound hN
      gcongr
    _ = _ := by field_simp; ring

end
end GRHApplications.Arc
