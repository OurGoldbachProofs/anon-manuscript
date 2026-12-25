module

/- Ported from GRHClassical (Apache-2.0) with new module paths and namespace. -/

public import GRHPillars.CoShift
public import GRHPillars.Statements

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHPillars.Zeta
noncomputable section
open Complex Filter MeasureTheory Set Metric
open scoped Topology Classical

/-- Apply the maximum principle to a logarithm divided by a fixed power.
The integer can be chosen independently of the ordinate. -/
theorem annulus {J : ℂ → ℂ} {r b R A B : ℝ} (hr : 0 < r) (hrb : r ≤ b) (hb : b ≤ R)
    (ha : 0 ≤ A) (hB : 0 ≤ B) (hd : DifferentiableOn ℂ J (closedBall 0 R))
    (hi : ∀ w : ℂ, ‖w‖ ≤ r → ‖J w‖ ≤ A) (ho : ∀ w : ℂ, ‖w‖ ≤ R → ‖J w‖ ≤ B)
    (n : ℕ) {w : ℂ} (hw : ‖w‖ ≤ b) :
    ‖J w‖ ≤ A * (b/r)^n + B * (b/R)^n := by
  have hb0 := hr.trans_le hrb
  have hR := hb0.trans_le hb
  by_cases h : ‖w‖ ≤ r
  · exact (hi _ h).trans ((le_mul_of_one_le_right ha
      (one_le_pow₀ ((one_le_div hr).mpr hrb))).trans (le_add_of_nonneg_right (by positivity)))
  let U : Set ℂ := closedBall 0 R ∩ (ball 0 r)ᶜ
  have hcl : closure U = U := (isClosed_closedBall.inter isOpen_ball.isClosed_compl).closure_eq
  have hne (z : ℂ) (hz : z ∈ U) : z ≠ 0 := by
    intro e
    exact hz.2 (e.symm ▸ mem_ball_self hr : z ∈ ball 0 r)
  have hf : DiffContOnCl ℂ (fun z : ℂ => J z / z ^ n) U := by
    apply DifferentiableOn.diffContOnCl
    rw [hcl]
    exact (hd.mono inter_subset_left).div (differentiableOn_id.pow n)
      fun z hz => pow_ne_zero _ (hne z hz)
  have hbd (z : ℂ) (hz : z ∈ frontier U) :
      ‖J z / z ^ n‖ ≤ A / r ^ n + B / R ^ n := by
    rw [norm_div, norm_pow]
    rcases frontier_inter_subset (closedBall (0 : ℂ) R) (ball 0 r)ᶜ hz with hz' | hz'
    · have he := mem_sphere_zero_iff_norm.mp (frontier_closedBall_subset_sphere hz'.1)
      rw [he]
      exact (div_le_div_of_nonneg_right (ho z he.le) (by positivity)).trans
        (le_add_of_nonneg_left (by positivity))
    · have hk := hz'.2
      rw [frontier_compl] at hk
      have he := mem_sphere_zero_iff_norm.mp (frontier_ball_subset_sphere hk)
      rw [he]
      exact (div_le_div_of_nonneg_right (hi z he.le) (by positivity)).trans
        (le_add_of_nonneg_right (by positivity))
  have hm : w ∈ U := ⟨mem_closedBall_zero_iff.mpr (hw.trans hb), fun e =>
    h (mem_ball_zero_iff.mp e).le⟩
  have hp := norm_le_of_forall_mem_frontier_norm_le
    (isBounded_closedBall.subset inter_subset_left) hf hbd (subset_closure hm)
  rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (norm_pos_iff.mpr (hne w hm)) n)] at hp
  refine hp.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw n)
    (by positivity : 0 ≤ A / r ^ n + B / R ^ n)).trans_eq ?_)
  rw [div_pow, div_pow]
  ring

/-- Borel–Carathéodory on two disks followed by the annulus estimate. -/
theorem small_log {b ε M : ℝ} (hb : 1 ≤ b) (hb' : b < 3/2) (he : 0 < ε) (hM : 0 < M) :
    ∃ D : ℝ, ∀ (J : ℂ → ℂ) (T : ℝ), 0 < T → J 0 = 0 →
      DifferentiableOn ℂ J (ball 0 (3/2)) →
      (∀ z : ℂ, ‖z‖ < 1/2 → (J z).re ≤ M) →
      (∀ z : ℂ, ‖z‖ < 3/2 → (J z).re ≤ 20*T) →
      ∀ w : ℂ, ‖w‖ ≤ b → ‖J w‖ ≤ D + T*ε := by
  obtain ⟨R, hbR, hR⟩ := exists_between hb'
  have hr : 0 < R := by linarith
  let H := 60 / (3/2 - R)
  have hH : 0 < H := div_pos (by norm_num) (by linarith)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos he hH) ((div_lt_one hr).mpr hbR)
  refine ⟨2*M*(b/(1/4))^n, ?_⟩
  intro J T hT h0 hd hi ho w hw
  have hd' : DifferentiableOn ℂ J (closedBall 0 R) :=
    hd.mono (closedBall_subset_ball hR)
  have hi' (z : ℂ) (hz : ‖z‖ ≤ 1/4) : ‖J z‖ ≤ 2*M := by
    refine (borelCaratheodory_zero hM (hd.mono (ball_subset_ball (by norm_num : (1:ℝ)/2 ≤ 3/2)))
      (fun y hy => hi y (mem_ball_zero_iff.mp hy)) (by norm_num)
      (mem_ball_zero_iff.mpr (show ‖z‖ < 1/2 by linarith)) h0).trans ?_
    rw [div_le_iff₀ (by linarith : 0 < 1/2 - ‖z‖)]
    gcongr
    linarith
  have ho' (z : ℂ) (hz : ‖z‖ ≤ R) : ‖J z‖ ≤ H*T := by
    refine (borelCaratheodory_zero (by positivity : 0 < 20*T) hd
      (fun y hy => ho y (mem_ball_zero_iff.mp hy)) (by norm_num)
      (mem_ball_zero_iff.mpr (hz.trans_lt hR)) h0).trans ?_
    rw [show H*T = 2*(20*T)*(3/2) / (3/2-R) by unfold H; ring]
    exact div_le_div₀ (by positivity) (by gcongr; linarith) (by linarith) (by linarith)
  refine (annulus (by norm_num : (0:ℝ) < 1/4) (by linarith) hbR.le (by positivity)
    (by positivity) hd' hi' ho' n hw).trans ?_
  rw [mul_comm H, mul_assoc T]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ((lt_div_iff₀' hH).mp hn).le hT.le)

end
end GRHPillars.Zeta
