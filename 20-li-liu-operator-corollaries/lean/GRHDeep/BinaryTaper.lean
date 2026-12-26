module

/- The twice-used taper, and an endpoint-free form of the argument in
   GRHPillars.Abel (Apache-2.0). -/
public import GRHDeep.BinaryWeight

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHDeep.Weighted
noncomputable section
open GRHPillars GRHPillars.Sharp GRHApplications MeasureTheory Set

variable {N : ℕ} {v d G D : ℝ → ℂ}

structure Taper (N : ℕ) (v d : ℝ → ℂ) : Prop where
  diff : ∀ x : ℝ, HasDerivAt v (d x) x
  cont : Continuous d
  left : v N = 0
  right : v (6*N) = 0
  bound : ∀ x ∈ Icc (N:ℝ) (6*N), ‖v x‖ ≤ 16
  slope : ∀ x ∈ Icc (N:ℝ) (6*N), ‖d x‖ ≤ 16/N

theorem Taper.continuous (p : Taper N v d) : Continuous v :=
  continuous_iff_continuousAt.mpr fun x => (p.diff x).continuousAt

def taper (N : ℕ) (x : ℝ) : ℂ := weight N x
def slope (N : ℕ) (x : ℝ) : ℂ := ↑((7*N-2*x)/(10*(N:ℝ)^2) : ℝ)
def scale (N : ℕ) : ℂ := 2 * Real.pi * Complex.I / (4 * (N:ℂ))
def tangent (N : ℕ) (x : ℝ) : ℂ := taper N x * (scale N * x)
def tangentSlope (N : ℕ) (x : ℝ) : ℂ := slope N x * (scale N * x) + taper N x * scale N

theorem taper_bound (hN : 16 ≤ N) {x : ℝ} (hx : x ∈ Icc (N:ℝ) (6*N)) :
    ‖taper N x‖ ≤ 1 := by
  obtain ⟨h,h'⟩ := weight_range hN hx.1 hx.2
  rwa [taper, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h]

theorem slope_bound (hN : 16 ≤ N) {x : ℝ} (hx : x ∈ Icc (N:ℝ) (6*N)) :
    ‖slope N x‖ ≤ 1/N := by
  have hn : (16:ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : (0:ℝ) < N := by linarith
  rw [slope, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 10*(N:ℝ)^2)]
  field_simp
  rw [abs_le]
  constructor <;> linarith [hx.1,hx.2]

theorem base_taper (hN : 16 ≤ N) : Taper N (taper N) (slope N) := by
  refine ⟨?_, by unfold slope; fun_prop, ?_, ?_, ?_, ?_⟩
  · intro x
    have h := (((hasDerivAt_id' x).sub_const (N:ℝ)).mul
      ((hasDerivAt_id' x).const_sub (6*(N:ℝ)))).div_const (10*(N:ℝ)^2)
    have he : 1 * (6*(N:ℝ)-x) + (x-N) * -1 = 7*N - 2*x := by ring
    rw [he] at h
    exact h.ofReal_comp
  · simp [taper, weight]
  · simp [taper, weight]
  · intro x hx
    exact (taper_bound hN hx).trans (by norm_num)
  · intro x hx
    exact (slope_bound hN hx).trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))

theorem scale_bound (hN : 16 ≤ N) : ‖scale N‖ ≤ 2/N := by
  have hn : (16:ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : (0:ℝ) < N := by linarith
  rw [scale, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_I,
    Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  norm_num
  field_simp
  linarith [Real.pi_lt_four]

theorem derivative_taper (hN : 16 ≤ N) : Taper N (tangent N) (tangentSlope N) := by
  have p := base_taper hN
  have hn : (16:ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : (0:ℝ) < N := by linarith
  have hm (x : ℝ) (hx : x ∈ Icc (N:ℝ) (6*N)) : ‖scale N * (x:ℂ)‖ ≤ 12 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hn0.trans_le hx.1)]
    exact (mul_le_mul (scale_bound hN) hx.2 (hn0.le.trans hx.1) (by positivity)).trans_eq
      (by field_simp; norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have hh := ((hasDerivAt_id' x).ofReal_comp).const_mul (scale N)
    rw [Complex.ofReal_one, mul_one] at hh
    exact (p.diff x).mul hh
  · unfold tangentSlope
    exact (p.cont.mul (continuous_const.mul Complex.continuous_ofReal)).add
      (p.continuous.mul_const _)
  · rw [tangent, p.left, zero_mul]
  · rw [tangent, p.right, zero_mul]
  · intro x hx
    rw [tangent, norm_mul]
    exact (mul_le_mul (taper_bound hN hx) (hm x hx) (norm_nonneg _) (by norm_num)).trans
      (by norm_num)
  · intro x hx
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul (taper _ _)]
    refine (add_le_add
      (mul_le_mul (slope_bound hN hx) (hm x hx) (norm_nonneg _) (by positivity))
      (mul_le_mul (taper_bound hN hx) (scale_bound hN) (norm_nonneg _) (by norm_num))).trans ?_
    field_simp
    norm_num

def weightedPoly (N : ℕ) (v : ℝ → ℂ) (w : ℕ → ℂ) (β : ℝ) : ℂ :=
  ∑ n ∈ block N, w n * (v n * phase (n*β))

theorem tapered_sum (p : Taper N v d) (w : ℕ → ℂ)
    (hd : ∀ x ∈ Icc (N:ℝ) (6*N), HasDerivAt G (D x) x)
    (hc : ContinuousOn D (Icc (N:ℝ) (6*N))) (β : ℝ) :
    weightedPoly N v w β =
      arc N (6*N) (v*D) β - arc N (6*N) (d*(cumul w-G)) β -
        rate β * arc N (6*N) (v*(cumul w-G)) β := by
  let f := fun x => phase (x*β) * v x
  let df := fun x => rate β * phase (x*β) * v x + phase (x*β) * d x
  have hf : Continuous f := (wave_cont β).mul p.continuous
  have hdf : Continuous df :=
    (((wave_cont β).const_mul _).mul p.continuous).add ((wave_cont β).mul p.cont)
  have hder (x : ℝ) : HasDerivAt f (df x) x := (wave_diff β x).mul (p.diff x)
  have he : deriv f = df := funext fun x => (hder x).deriv
  have hab : (N:ℝ) ≤ 6*N := by linarith [(Nat.cast_nonneg (α := ℝ) N)]
  have hl : f N = 0 := by simp [f, p.left]
  have hu : f (6*N) = 0 := by simp [f, p.right]
  have ha := sum_mul_eq_sub_sub_integral_mul w (f := f) (Nat.cast_nonneg N) hab
    (fun x _ => (hder x).differentiableAt) (he.symm ▸ hdf.continuousOn.integrableOn_Icc)
  rw [he, hu, hl, zero_mul, zero_mul, sub_zero, zero_sub, Nat.floor_natCast,
    show (6:ℝ)*N = ↑(6*N:ℕ) by push_cast; rfl, Nat.floor_natCast,
    Nat.cast_mul, Nat.cast_ofNat] at ha
  have hpoly : weightedPoly N v w β = -(∫ x in Ioc (N:ℝ) (6*N), df x * cumul w x) := by
    rw [weightedPoly, block, Finset.Icc_eq_cons_Ioc (show N ≤ 6*N by omega), Finset.sum_cons,
      p.left, zero_mul, mul_zero, zero_add]
    exact (Finset.sum_congr rfl (fun n _ => by unfold f; ring)).trans ha
  have hG : ContinuousOn G (Icc (N:ℝ) (6*N)) :=
    fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have hparts := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt
    (u' := df) (v' := D) (a := (N:ℝ)) (b := 6*N)
    hf.continuousOn ((uIcc_of_le hab).symm ▸ hG)
    (fun x _ => hder x)
    (fun x hx => hd x (by rw [min_eq_left hab, max_eq_right hab] at hx
                          exact Ioo_subset_Icc_self hx))
    (hdf.intervalIntegrable _ _)
    (ContinuousOn.intervalIntegrable ((uIcc_of_le hab).symm ▸ hc))
  rw [intervalIntegral.integral_of_le hab, hu, hl, zero_mul, zero_mul, sub_zero] at hparts
  have ie := (cumul_int w (b := 6*(N:ℝ)) (Nat.cast_nonneg N)).sub
    (hG.integrableOn_Icc (μ := volume))
  have iv (u : ℝ → ℂ) (hu : Continuous u) :
      IntegrableOn (fun x => phase (x*β) * (u*(cumul w-G)) x) (Ioc (N:ℝ) (6*N)) := by
    refine (IntegrableOn.continuousOn_mul (wave_cont β).continuousOn ?_
      (isCompact_Icc (a := (N:ℝ)) (b := 6*N))).mono_set Ioc_subset_Icc_self
    exact IntegrableOn.continuousOn_mul hu.continuousOn ie isCompact_Icc
  have idv : IntegrableOn (fun x => phase (x*β) * (v*D) x) (Ioc (N:ℝ) (6*N)) :=
    ((wave_cont β).continuousOn.mul (p.continuous.continuousOn.mul hc)).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have ip := ((hdf.continuousOn.mul hG).add (hf.continuousOn.mul hc)).integrableOn_Icc
    (μ := volume)
  have ia := IntegrableOn.continuousOn_mul hdf.continuousOn
    (cumul_int w (b := 6*(N:ℝ)) (Nat.cast_nonneg N)) isCompact_Icc
  rw [hpoly, ← zero_add (-(∫ x in Ioc (N:ℝ) (6*N), df x * cumul w x)),
    ← hparts, arc, arc, arc, ← integral_const_mul, ← integral_sub idv (iv d p.cont),
    ← integral_sub (f := fun x => phase (x*β) * (v*D) x - phase (x*β) * (d*(cumul w-G)) x)
      (idv.sub (iv d p.cont)) ((iv v p.continuous).const_mul (rate β)),
    ← integral_neg, ← integral_add (f := fun x => df x * G x + f x * D x)
      (g := fun x => -(df x * cumul w x)) (ip.mono_set Ioc_subset_Icc_self) (ia.mono_set Ioc_subset_Icc_self).neg]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
    simp only [f,df,Pi.mul_apply,Pi.sub_apply]; ring)

end
end GRHDeep.Weighted
