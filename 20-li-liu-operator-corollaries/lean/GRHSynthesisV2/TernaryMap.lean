module

public import GRHSynthesisV2.TernaryDisk

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHSynthesisV2.Ternary
noncomputable section

open Complex Metric Set GRHPillars GRHPillars.Sharp GRHPillars.Contour
open scoped Topology
set_option maxHeartbeats 1200000

/-- Map a closed disk strictly inside the half plane Re(s) > 1/40. -/
def k : ℝ := 999/1000
def center (a : ℝ) : ℂ := 41/40 + a * I
def den (z : ℂ) := 1 - (k:ℂ)*z
def draw (a : ℝ) (z : ℂ) := center a - 2 + 2/den z
def coord (a : ℝ) (s : ℂ) := (s-center a)/((k:ℂ)*(s-center a+2))

lemma den_ne {z : ℂ} (hz : ‖z‖ ≤ 1) : den z ≠ 0 := by
  refine sub_ne_zero.mpr fun he => ?_
  have h := congrArg norm he
  rw [norm_one,norm_mul,Complex.norm_of_nonneg (by norm_num [k] : 0 ≤ k)] at h
  unfold k at h
  linarith

lemma den_le {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖den z‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one,norm_mul,Complex.norm_of_nonneg (by norm_num [k] : 0 ≤ k)]
  unfold k
  linarith

lemma draw_re (a : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) : 1/40 ≤ (draw a z).re := by
  have he : ‖1-den z‖ ≤ 1 := by
    rw [den,sub_sub_cancel,norm_mul,Complex.norm_of_nonneg (by norm_num [k] : 0 ≤ k)]
    unfold k; linarith
  rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one,Complex.sq_norm,normSq_apply,
    sub_re,sub_im,one_re,one_im] at he
  have hp := normSq_pos.mpr (den_ne hz)
  have h : 1 ≤ (2 / den z).re := by
    rw [div_re, re_ofNat, im_ofNat,zero_mul,zero_div,add_zero,le_div_iff₀ hp,normSq_apply]
    linarith only [he]
  simp [draw,center]
  linarith

lemma draw_coord (a : ℝ) {s : ℂ} (h : s-center a+2 ≠ 0) :
    den (coord a s) = 2/(s-center a+2) ∧ draw a (coord a s) = s := by
  have hk : (k:ℂ) ≠ 0 := by norm_num [k]
  have he : den (coord a s) = 2/(s-center a+2) := by
    unfold coord den; field_simp; ring
  rw [draw,he]
  constructor
  · rfl
  · field_simp
    ring

lemma coord_draw (a : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) : coord a (draw a z) = z := by
  have hd := den_ne hz
  have hk : (k:ℂ) ≠ 0 := by norm_num [k]
  rw [coord,draw,show center a - 2 + 2 / den z - center a + 2 = 2/den z by ring]
  field_simp
  unfold den
  ring

lemma coord_bound {a t d : ℝ} (ht : |t-a| ≤ 1/2) (hd : 0 < d) (hu : d ≤ 1/8) :
    59/40 ≤ ‖Osc.point d t - center a + 2‖ ∧ ‖coord a (Osc.point d t)‖ ≤ 467/1000 := by
  have h : 59/40 ≤ ‖Osc.point d t - center a + 2‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    simp [Osc.point,center]; linarith
  refine ⟨h,?_⟩
  have hk : 0 < k := by norm_num [k]
  rw [coord,norm_div,norm_mul,Complex.norm_of_nonneg hk.le,div_le_iff₀
    (mul_pos hk (by linarith)),← sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow,mul_pow,
    Complex.sq_norm,Complex.sq_norm,normSq_apply,normSq_apply]
  have ht' := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at ht'
  simp [Osc.point,center,k]
  linarith only [ht',hd,mul_nonneg hd.le (sub_nonneg.mpr hu)]

end
end GRHSynthesisV2.Ternary
