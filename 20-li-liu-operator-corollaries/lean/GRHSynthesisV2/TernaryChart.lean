module

public import GRHSynthesisV2.TernaryPole
public import GRHSynthesisV2.TernaryGrowth

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHSynthesisV2.Ternary
noncomputable section
open Complex Metric Set GRHPillars GRHPillars.Sharp GRHPillars.Contour
open scoped Topology
set_option maxHeartbeats 1600000


variable {q : ℕ} [NeZero q] {a : ℝ}

lemma pull_deriv (χ : DirichletCharacter ℂ q) {s : ℂ}
    (h : 59/40 ≤ ‖s-center a+2‖) (hz : ‖coord a s‖ ≤ 467/1000)
    (hs : regularizedL χ s ≠ 0) :
    ‖logDeriv (regularizedL χ) s‖ ≤ jac a s * ‖logDeriv (pulled χ a) (coord a s)‖ + 2 := by
  let u := s-center a+2
  have hu : 0 < ‖u‖ := by unfold u; linarith
  have hn := norm_pos_iff.mp hu
  have hk : 0 < k := by norm_num [k]
  have hk0 := ofReal_ne_zero.mpr hk.ne'
  have hc : HasDerivAt (coord a) (2 / ((k:ℂ) * u^2)) s := by
    have h1 := (hasDerivAt_id' s).sub_const (center a)
    convert h1.div ((h1.add_const 2).const_mul (k:ℂ)) (mul_ne_zero hk0 hn) using 1
    · rfl
    change _ = (_ - _) / ((k:ℂ)*u)^2
    field_simp
    ring
  have hp := (pulled_analytic χ a (coord a s)
    (mem_closedBall_zero_iff.mpr (hz.trans (by norm_num)))).differentiableAt
  have hh : regularizedL χ (center a) ≠ 0 := norm_pos_iff.mp (by linarith [(anchor_size χ a).1])
  let j := fun w : ℂ => w-center a+2
  have hj : HasDerivAt j 1 s := ((hasDerivAt_id' s).sub_const _).add_const _
  have ht : (pulled χ a ∘ coord a) =ᶠ[𝓝 s]
      (fun w => ((2:ℂ)/j w)^2 * regularizedL χ w) / (fun _ => regularizedL χ (center a)) := by
    filter_upwards [hj.continuousAt.eventually_ne (show j s ≠ 0 from hn)] with w hw
    simp only [Function.comp_apply, pulled, (draw_coord a hw).1,(draw_coord a hw).2,
      Pi.div_apply, j]
  have hlog : logDeriv (pulled χ a ∘ coord a) s =
      logDeriv (fun w => ((2:ℂ)/j w)^2 * regularizedL χ w) s := by
    rw [logDeriv_apply,ht.deriv_eq,ht.eq_of_nhds,logDeriv_apply]
    rw [show (fun w => ((2:ℂ)/j w)^2 * regularizedL χ w) /
        (fun _ => regularizedL χ (center a)) =
        (fun w => ((2:ℂ)/j w)^2 * regularizedL χ w / regularizedL χ (center a)) by rfl,
        deriv_div_const,div_div_div_cancel_right₀ hh]
  have hjn : j s ≠ 0 := hn
  have hd : HasDerivAt (fun w => (2:ℂ)/j w) ((0*j s-2*1)/(j s)^2) s :=
    (hasDerivAt_const s (2:ℂ)).div hj hjn
  have hd' : (2:ℂ)/j s ≠ 0 := div_ne_zero (by norm_num) hjn
  change logDeriv (pulled χ a ∘ coord a) s = logDeriv ((fun w => ((2:ℂ)/j w)^2) * regularizedL χ) s at hlog
  rw [logDeriv_comp hp hc.differentiableAt, hc.deriv, logDeriv_mul (f := fun w => ((2:ℂ)/j w)^2) (g := regularizedL χ) s (pow_ne_zero 2 hd') hs
    (hd.pow 2).differentiableAt (analytic_regularizedL χ s (mem_univ _)).differentiableAt,
    logDeriv_fun_pow hd.differentiableAt, logDeriv_apply (fun w => (2:ℂ)/j w),hd.deriv] at hlog
  have he : logDeriv (regularizedL χ) s =
      (2 / ((k:ℂ)*u^2)) * logDeriv (pulled χ a) (coord a s) + 2/u := by
    rw [mul_comm (2 / ((k:ℂ)*u^2)), hlog]
    change _ = (↑(2:ℕ) : ℂ) * ((0 * u - 2 * 1) / u^2 / (2/u)) + _ + 2/u
    push_cast
    field_simp
    ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_div,norm_mul,Complex.norm_of_nonneg hk.le,norm_pow,
    Complex.norm_ofNat,norm_div,Complex.norm_ofNat]
  exact add_le_add le_rfl ((div_le_iff₀ hu).mpr (by unfold u; linarith))

end
end GRHSynthesisV2.Ternary
