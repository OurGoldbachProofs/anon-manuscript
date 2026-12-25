module

/- The kernel estimates below adapt GRHPillars.Spectrum and OscKernel (Apache-2.0)
   to a unit relative smoothing width, independent of the contour shift. -/

public import GRHPillars.PrimeEstimates

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHApplications.Smooth
noncomputable section
open Complex GRHPillars GRHPillars.Sharp
variable {X : ℝ}

def kernel (X t : ℝ) : ℂ := perron 1 1 ((line X : ℂ) + t * I)

lemma wide_bounds (hX : 8 ≤ X) (t : ℝ) :
    let u := 1+|t|
    let s := (line X : ℂ) + t*I
    ‖perron 1 1 s‖ * u ≤ 6 ∧
    ‖perron 1 1 s‖ * u * u ≤ 45 := by
  intro u s
  have hs : s.re = line X := by simp [s]
  have hr : 0 < s.re := by linarith [(line_mem hX).1]
  have hw : (0:ℝ) < 1 ∧ (1:ℝ) ≤ 1 := ⟨zero_lt_one,le_rfl⟩
  have hu : 0 < u := by unfold u; positivity
  have hd : u ≤ 3*‖s‖ ∧ u ≤ 3*‖s+1‖ := denom hX t
  have hn : 0 < ‖s‖ := by linarith [hd.1]
  have hn' : 0 < ‖s+1‖ := by linarith [hd.2]
  have hb : 1 ≤ 1+(1:ℝ) := by linarith [hw.1]
  have he := (line_mem hX).2
  constructor
  · have h : ‖perron 1 1 s‖ * ‖s‖ ≤ 2 := by
      refine ((le_div_iff₀ hn).mp (Perron.norm_kernel_le (by norm_num) hw.1 hr)).trans ?_
      refine (Real.rpow_le_rpow_of_exponent_le hb (by linarith : s.re ≤ 1)).trans ?_
      rw [Real.rpow_one]; linarith [hw.2]
    exact (mul_le_mul_of_nonneg_left hd.1 (norm_nonneg _)).trans (by linarith)
  · have h : ‖perron 1 1 s‖ * ((1:ℝ) * ‖s‖ * ‖s+1‖) ≤ 5 := by
      refine ((le_div_iff₀ (mul_pos (mul_pos hw.1 hn) hn')).mp
        (Perron.norm_kernel_le_tail (by norm_num) hw.1)).trans ?_
      rw [Real.one_rpow]
      have hk := Real.rpow_le_rpow_of_exponent_le hb (by linarith : s.re+1 ≤ 2)
      rw [Real.rpow_two] at hk
      nlinarith only [hk, hb, hw.2]

    calc
      _ ≤ ‖perron 1 1 s‖ * (3*‖s‖) * (3*‖s+1‖) := by gcongr; exact hd.1; exact hd.2
      _ = ‖perron 1 1 s‖ * ((1:ℝ) * ‖s‖ * ‖s+1‖) * 9 := by
        ring
      _ ≤ 5*9 := by gcongr
      _ = _ := by ring

theorem wide_variation {X : ℝ} (hX : 8 ≤ X) (t : ℝ) :
    ‖perron 1 1 ((line X : ℂ) + ((t+gap X : ℝ):ℂ)*I) -
      perron 1 1 ((line X : ℂ) + t*I)‖ * (1+|t|)^2 ≤ 448 * gap X := by
  let w : ℝ := 1
  let d := gap X
  let u := 1 + |t|
  let s := (line X : ℂ) + t*I
  let z := (line X : ℂ) + ((t+d : ℝ):ℂ)*I
  have hw : 0 < w := zero_lt_one
  have hw' : w ≤ 1 := le_rfl
  have hd : 0 < d := gap_pos hX
  have hd' : d ≤ 1/4 := gap_le hX
  have hu : 0 < u := by unfold u; positivity
  have hl := line_mem hX
  have hs : s.re = line X := by simp [s]
  have hz : z.re = line X := by simp [z]
  have he : z = s + d * I := by simp [z, s, add_mul, add_assoc]
  have hdiff : ‖z - s‖ = d := by
    rw [he, add_sub_cancel_left, norm_mul, norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hd]
  have hs' : ‖s‖ ≤ u := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < line X)]
    unfold u
    linarith
  have hz' : ‖z + s + 1‖ ≤ 4 * u := by
    have ha : 1 ≤ u := le_add_of_nonneg_right (abs_nonneg _)
    have hb : ‖z‖ ≤ ‖s‖ + d := by
      rw [← hdiff]
      simpa only [add_sub_cancel] using norm_add_le s (z - s)
    linarith [norm_add_le (z+s) 1, norm_add_le z s, norm_one (α := ℂ)]
  have hlower : u ≤ 4*‖z‖ ∧ u ≤ 4*‖z+1‖ := by
    have hh : |t| ≤ |t+d| + d := by
      simpa only [add_sub_cancel_right, abs_of_pos hd] using abs_sub (t+d) d
    have ha := re_le_norm z
    have hb := re_le_norm (z+1)
    rw [hz] at ha
    rw [add_re, one_re, hz] at hb
    obtain ⟨h₁,h₂⟩ := denom hX (t+d)
    change 1 + |t+d| ≤ 3*‖z‖ at h₁
    change 1 + |t+d| ≤ 3*‖z+1‖ at h₂
    unfold u
    constructor <;> linarith
  have ha : ‖((1+w : ℝ):ℂ)^(z+1) - ((1+w : ℝ):ℂ)^(s+1)‖ ≤ 4 * (d*w) := by
    rw [he]
    exact numerator_variation hw hw' hd (by linarith)
  have hb : ‖perron 1 w s * (w:ℂ) * (z-s) * (z+s+1)‖ ≤ 24 * (d*w) := by
    rw [norm_mul, norm_mul, norm_mul, hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw]
    have hm : ‖perron 1 w s‖ * u ≤ 6 := (wide_bounds hX t).1
    calc
      _ ≤ ‖perron 1 w s‖ * w * d * (4*u) := by gcongr
      _ = (‖perron 1 w s‖ * u) * (4 * (d*w)) := by ring
      _ ≤ 6 * (4 * (d*w)) := by gcongr
      _ = _ := by ring
  have hc : ‖perron 1 w z - perron 1 w s‖ * (w * ‖z‖ * ‖z+1‖) ≤ 28 * (d*w) := by
    have h := norm_sub_le (((1+w : ℝ):ℂ)^(z+1) - ((1+w : ℝ):ℂ)^(s+1))
      (perron 1 w s * (w:ℂ) * (z-s) * (z+s+1))
    rw [← kernel_difference hw (by linarith) (by linarith), norm_mul,
      norm_mul (↑w * z) (z+1), norm_mul (w:ℂ) z, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hw] at h
    exact h.trans (by linarith)
  change ‖perron 1 w z - perron 1 w s‖ * u^2 ≤ 448 * d
  apply le_of_mul_le_mul_right _ hw
  calc
    _ ≤ ‖perron 1 w z - perron 1 w s‖ * ((4*‖z‖)*(4*‖z+1‖)) * w := by
      rw [sq]; gcongr; exact hlower.1; exact hlower.2
    _ = 16 * (‖perron 1 w z - perron 1 w s‖ * (w * ‖z‖ * ‖z+1‖)) := by ring
    _ ≤ 16 * (28 * (d*w)) := by gcongr
    _ = _ := by ring

theorem to_envelope {a t k b : ℝ} (ht : t ∈ Set.Icc (a-1/8) (a+1/8)) (hk : 0 ≤ k)
    (h : k * (1+|t|)^2 ≤ b) : k ≤ 4 * b * envelope 8 a := by
  refine near_decay (le_refl _) ht hk ?_
  rw [mul_assoc]
  rw [sq] at h
  exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.rpow_le_self_of_one_le (le_add_of_nonneg_right (abs_nonneg t) : 1 ≤ 1 + |t|)
      (by linarith [gap_le (le_refl (8:ℝ))] : 2*gap 8 ≤ 1)) (by positivity)) hk) h

end
end GRHApplications.Smooth
