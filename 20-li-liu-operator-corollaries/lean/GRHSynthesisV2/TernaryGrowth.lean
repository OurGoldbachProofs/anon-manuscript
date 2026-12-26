module

public import GRHPillars.OneComparison
public import GRHSynthesisV2.TernaryMap

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHSynthesisV2.Ternary
noncomputable section

open Complex Metric Set GRHPillars GRHPillars.Sharp GRHPillars.Contour DirichletCharacter
open scoped Topology ComplexOrder
set_option maxHeartbeats 1600000

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (a : ℝ)

def cap (q : ℕ) (a : ℝ) : ℝ := 2^22 * (q:ℝ) * (2+|a|)

theorem cap_min (q : ℕ) [NeZero q] : 2^22 ≤ cap q a := by
  have h : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  unfold cap
  exact le_trans (le_mul_of_one_le_right (by norm_num) h)
    (le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg a]))

theorem anchor_inv : ‖(χ.LFunction (center a))⁻¹‖ ≤ 50 := by
  let x := (41:ℝ)/40
  have hs : 1 < (center a).re := by norm_num [center]
  have hx : 1 < (x:ℂ).re := by norm_num [x]
  have he : x ≤ (center a).re := by simp [x,center]
  rw [χ.LFunction_eq_LSeries hs,inv_eq_of_mul_eq_one_right (LSeries.mul_mu_eq_one χ hs)]
  refine le_trans (b := ‖LSeries 1 x‖) ?_ ?_
  · refine AtOne.comparison he (χ.LSeriesSummable_mul
      (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs))
      (LSeriesSummable_one_iff.mpr hx)
      (fun _ => zero_le_one) ?_
    intro n
    rw [Pi.mul_apply, Pi.one_apply, norm_mul, norm_one]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (by
      norm_cast
      exact ArithmeticFunction.abs_moebius_le_one)
  have h := DirichletGrowth.LFunctionTrivChar₁_eq_remainderMellin (q := 1)
    (show 0 < (x:ℂ).re by linarith)
  have hn : (x:ℂ) ≠ 1 := by norm_num [x]
  rw [LSeries_one_eq_riemannZeta hx]
  rw [LFunctionTrivChar₁, Function.update_of_ne hn, LFunctionTrivChar,
    LFunction_modOne_eq] at h
  have hb := DirichletGrowth.norm_remainderMellin_le (1 : DirichletCharacter ℂ 1)
    (show 0 < (x:ℂ).re by linarith)
  have he' := (congrArg norm h).trans_le (norm_add_le _ _)
  simp only [norm_mul, ← ofReal_one, ← ofReal_sub,norm_real,Real.norm_eq_abs] at he'
  have ha := DirichletGrowth.norm_charMean_le_one (1 : DirichletCharacter ℂ 1)
  norm_num [x] at hb he' ⊢
  linarith only [he',ha,hb]

theorem anchor_size :
    1 ≤ 2000 * ‖regularizedL χ (center a)‖ ∧
    ‖poleFactor χ (center a)‖ ≤ 50 * ‖regularizedL χ (center a)‖ := by
  have hs : 1 < (center a).re := by norm_num [center]
  have he : center a ≠ 1 := fun e => by rw [e,one_re] at hs; linarith
  have hn := norm_pos_iff.mpr (χ.LFunction_ne_zero_of_one_le_re (.inr he) hs.le)
  have h := anchor_inv χ a
  rw [norm_inv,inv_le_iff_one_le_mul₀ hn] at h
  have hl : 1/40 ≤ ‖poleFactor χ (center a)‖ := by
    unfold poleFactor
    split
    · refine le_trans ?_ (re_le_norm _)
      norm_num [center]
    · norm_num
  rw [regularized_eq χ (.inr he),norm_mul]
  have hh := mul_le_mul_of_nonneg_left h (norm_nonneg (poleFactor χ (center a)))
  constructor <;> linarith only [hh,hl]

def pulled (z : ℂ) := den z ^ 2 * regularizedL χ (draw a z) / regularizedL χ (center a)

lemma pulled_zero : pulled χ a 0 = 1 := by
  have hn := norm_pos_iff.mp (show 0 < ‖regularizedL χ (center a)‖ by
    linarith only [(anchor_size χ a).1])
  simp [pulled,draw,den,hn]

lemma pulled_analytic : AnalyticOnNhd ℂ (pulled χ a) (closedBall 0 1) := by
  intro z hz
  have hd : AnalyticAt ℂ den z := analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
  have h : AnalyticAt ℂ (draw a) z :=
    analyticAt_const.add (analyticAt_const.div hd (den_ne (mem_closedBall_zero_iff.mp hz)))
  exact ((hd.pow 2).mul ((analytic_regularizedL χ _ (mem_univ _)).comp h)).div_const

theorem pulled_le (z : ℂ) (hz : z ∈ sphere 0 1) : ‖pulled χ a z‖ ≤ cap q a := by
  have hz1 := (mem_sphere_zero_iff_norm.mp hz).le
  have hd := den_le hz1
  have hdz := den_ne hz1
  let w := draw a z
  let H := 2+|a|
  let C := ‖regularizedL χ (center a)‖
  obtain ⟨hl,hp⟩ := anchor_size χ a
  have hc : 0 < C := by unfold C; linarith only [hl]
  have hq : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hr : 1/40 ≤ w.re := draw_re a hz1
  have hH : 2 ≤ H := le_add_of_nonneg_right (abs_nonneg _)
  have hw : ‖den z‖ * ‖w‖ ≤ 3 * H := by
    have h : ‖center a-2‖ ≤ H := by
      rw [center,add_sub_right_comm,show (41:ℂ)/40-2 = -(39/40) by norm_num]
      refine (norm_add_le _ _).trans ?_
      norm_num [H,norm_div, norm_real,Real.norm_eq_abs]
    rw [← norm_mul,show den z * w = den z * (center a - 2) + 2 by
      unfold w draw; field_simp]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_ofNat]
    linarith only [h,hH,mul_le_mul_of_nonneg_right hd (norm_nonneg (center a-2))]
  have hf : ‖den z‖ * ‖poleFactor χ w‖ ≤ 10000 * C := by
    by_cases hh : χ = 1
    · simp only [poleFactor,hh,ite_true] at hp ⊢
      rw [← norm_mul,show den z * (w-1) = den z * (center a-1) + 2 * ((k:ℂ) * z) by
        unfold w draw; field_simp; unfold den; ring]
      have h := norm_add_le (den z * (center a-1)) (2 * ((k:ℂ) * z))
      rw [norm_mul,norm_mul,Complex.norm_ofNat,norm_mul,Complex.norm_of_nonneg
        (by norm_num [k] : 0 ≤ k)] at h
      unfold k at h ⊢
      subst χ
      unfold C
      linarith only [hp,hl,hz1,h,mul_le_mul_of_nonneg_right hd (norm_nonneg (center a-1))]
    simp only [poleFactor,hh,ite_false,norm_one,mul_one]
    unfold C; linarith only [hl,hd]
  have hrm : ‖DirichletGrowth.remainderMellin χ w‖ ≤ 120 * (q:ℝ) := by
    refine (DirichletGrowth.norm_remainderMellin_le χ (by linarith : 0 < w.re)).trans ?_
    rw [div_le_iff₀ (by linarith)]
    linarith only [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) q)]
  have he : regularizedL χ w = poleFactor χ w * w * DirichletGrowth.remainderMellin χ w +
      w * DirichletGrowth.charMean χ := by
    have hw0 : 0 < w.re := by linarith
    by_cases hχ : χ = 1
    · simp only [ regularizedL, poleFactor,hχ,ite_true]
      exact DirichletGrowth.LFunctionTrivChar₁_eq_remainderMellin hw0
    simp only [regularizedL,poleFactor, hχ, ite_false, DirichletGrowth.charMean_eq,
      mul_zero, add_zero, one_mul]
    exact DirichletGrowth.LFunction_eq_remainderMellin χ hχ hw0
  rw [pulled,norm_div,div_le_iff₀ hc,norm_mul,norm_pow,he]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (sq_nonneg _)).trans ?_
  simp only [norm_mul]
  have hq' := le_mul_of_one_le_right hc.le hq
  have hc' : ‖den z‖ ≤ 4000*C*q := by unfold C at *; linarith only [hd,hl,hq']
  calc
    _ = (‖den z‖ * ‖w‖) * (‖den z‖ * ‖poleFactor χ w‖ * ‖DirichletGrowth.remainderMellin χ w‖ +
        ‖den z‖ * ‖DirichletGrowth.charMean χ‖) := by ring
    _ ≤ (3*H) * (10000*C*(120*q) + 4000*C*q * 1) := by
      have h := DirichletGrowth.norm_charMean_le_one χ
      gcongr
    _ ≤ _ := by
      change _ ≤ 2^22 * (q:ℝ) * H * C
      linarith only [show 0 ≤ q * H * C by positivity]

end
end GRHSynthesisV2.Ternary
