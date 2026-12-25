module

/- Ported from GRHClassical (Apache-2.0) with new module paths and namespace. -/

/- Adapted from CentralZeroDensity (Apache-2.0). Changed namespace and imports. -/

public import GRHPillars.Interfaces
public import GRHPillars.CoKernel

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHPillars
noncomputable section
namespace Sharp

open MeasureTheory Complex Set
open scoped Classical

/-- Shift, relative ramp width and amplitude are uniform in the numerator. -/
def L (X : ℝ) := Real.log (3*X)
def gap (X : ℝ) := (4 * L X)⁻¹
def line (X : ℝ) := 1/2 + gap X
def width (X : ℝ) := (4*X)⁻¹
def amplitude (C X : ℝ) := (100000*C+1) * L X ^ 2

variable {X C : ℝ}

lemma one_L (hX : 8 ≤ X) : 1 ≤ L X := by
  unfold L
  exact (Real.le_log_iff_exp_le (by linarith : 0 < 3*X)).2
    (Real.exp_one_lt_three.le.trans (by linarith))

lemma gap_pos (hX : 8 ≤ X) : 0 < gap X :=
  inv_pos.mpr (mul_pos (by norm_num) (zero_lt_one.trans_le (one_L hX)))

lemma gap_le (hX : 8 ≤ X) : gap X ≤ 1/4 :=
  (inv_le_comm₀ (by linarith [one_L hX]) (by norm_num)).2 (by norm_num; linarith [one_L hX])

lemma line_mem (hX : 8 ≤ X) : 1/2 < line X ∧ line X ≤ 3/4 := by
  unfold line
  constructor <;> linarith [gap_le hX, gap_pos hX]

lemma shift_cost (hX : 8 ≤ X) : (3*X)^(2*gap X) ≤ 3 := by
  have hL : 0 < L X := by linarith [one_L hX]
  rw [Real.rpow_def_of_pos (by linarith : 0 < 3*X)]
  change Real.exp (L X * (2*gap X)) ≤ 3
  apply le_trans _ Real.exp_one_lt_three.le
  rw [Real.exp_le_exp, gap]
  field_simp
  linarith

lemma shift_cost' (hX : 8 ≤ X) : X^(2*gap X) ≤ 3 :=
  le_trans (Real.rpow_le_rpow (by linarith : 0 ≤ X) (by linarith : X ≤ 3*X)
    (by linarith [gap_pos hX])) (shift_cost hX)

lemma line_cost (hX : 8 ≤ X) : X^(2*line X) ≤ 100*X := by
  rw [show 2*line X = 2*gap X + 1 by unfold line; ring, Real.rpow_add_one (by linarith : X ≠ 0)]
  exact mul_le_mul_of_nonneg_right ((shift_cost' hX).trans (by norm_num)) (by linarith)

lemma amp_ge (hC : 0 < C) (hX : 8 ≤ X) : L X ≤ amplitude C X := by
  calc
    _ ≤ L X ^ 2 := by nlinarith only [one_L hX]
    _ ≤ _ := le_mul_of_one_le_left (sq_nonneg _) (by linarith)

lemma amp_pos (hC : 0 < C) (hX : 8 ≤ X) : 0 < amplitude C X :=
  zero_lt_one.trans_le ((one_L hX).trans (amp_ge hC hX))

lemma width_ok (hX : 8 ≤ X) : 0 < width X ∧ width X ≤ 1 := by
  unfold width
  exact ⟨inv_pos.mpr (by linarith), inv_le_one_of_one_le₀ (by linarith)⟩

lemma log_cost (hX : 8 ≤ X) {q : ℕ} [NeZero q] (hq : (q:ℝ) ≤ X) (t : ℝ) :
    Real.log (2 * (q:ℝ) * (2 + |t|)) ≤ 12 * L X * (1 + |t|)^(gap X) := by
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_neZero q
  have hx : 0 < X := by linarith
  have hd := gap_pos hX
  have hu : 0 < 1 + |t| := by positivity
  have hm : 2 * (q:ℝ) * (2 + |t|) ≤ (3*X)^2 * (1 + |t|) := by
    calc
      _ ≤ 2 * X * (2 * (1 + |t|)) := by gcongr; linarith [abs_nonneg t]
      _ ≤ _ := by rw [← mul_assoc]; gcongr; nlinarith only [hX]
  refine (Real.log_le_log (by positivity) hm).trans ((Real.log_le_rpow_div (by positivity) hd).trans ?_)
  rw [Real.mul_rpow (by positivity) hu.le, ← Real.rpow_natCast_mul (by positivity : 0 ≤ 3*X)]
  norm_num
  calc
    _ ≤ 3 * (1 + |t|)^(gap X) / gap X := by gcongr; exact shift_cost hX
    _ = _ := by rw [div_eq_mul_inv, show (gap X)⁻¹ = 4 * L X by simp [gap]]; ring

lemma denom (hX : 8 ≤ X) (t : ℝ) :
    1+|t| ≤ 3*‖(line X : ℂ) + t*I‖ ∧ 1+|t| ≤ 3*‖(line X : ℂ) + t*I + 1‖ := by
  constructor
  · have h := re_le_norm ((line X : ℂ) + t*I)
    have k := abs_im_le_norm ((line X : ℂ) + t*I)
    simp at h k
    linarith [(line_mem hX).1]
  · have h := re_le_norm ((line X : ℂ) + t*I + 1)
    have k := abs_im_le_norm ((line X : ℂ) + t*I + 1)
    simp at h k
    linarith [(line_mem hX).1]

lemma ramp_bounds (hX : 8 ≤ X) (t : ℝ) :
    let u := 1+|t|
    let s := (line X : ℂ) + t*I
    ‖perron 1 (width X) s‖ * u ≤ 6 ∧
    ‖perron 1 (width X) s‖ * u * u ≤ 180*X := by
  intro u s
  have hs : s.re = line X := by simp [s]
  have hr : 0 < s.re := by linarith [(line_mem hX).1]
  have hw := width_ok hX
  have hu : 0 < u := by unfold u; positivity
  have hd : u ≤ 3*‖s‖ ∧ u ≤ 3*‖s+1‖ := denom hX t
  have hn : 0 < ‖s‖ := by linarith [hd.1]
  have hn' : 0 < ‖s+1‖ := by linarith [hd.2]
  have hb : 1 ≤ 1+width X := by linarith [hw.1]
  have he := (line_mem hX).2
  constructor
  · have h : ‖perron 1 (width X) s‖ * ‖s‖ ≤ 2 := by
      refine ((le_div_iff₀ hn).mp (Perron.norm_kernel_le (by norm_num) hw.1 hr)).trans ?_
      refine (Real.rpow_le_rpow_of_exponent_le hb (by linarith : s.re ≤ 1)).trans ?_
      rw [Real.rpow_one]; linarith [hw.2]
    exact (mul_le_mul_of_nonneg_left hd.1 (norm_nonneg _)).trans (by linarith)
  · have h : ‖perron 1 (width X) s‖ * (width X * ‖s‖ * ‖s+1‖) ≤ 5 := by
      refine ((le_div_iff₀ (mul_pos (mul_pos hw.1 hn) hn')).mp
        (Perron.norm_kernel_le_tail (by norm_num) hw.1)).trans ?_
      rw [Real.one_rpow]
      have hk := Real.rpow_le_rpow_of_exponent_le hb (by linarith : s.re+1 ≤ 2)
      rw [Real.rpow_two] at hk
      nlinarith only [hk, hb, hw.2]
    have hx : 0 < X := by linarith
    calc
      _ ≤ ‖perron 1 (width X) s‖ * (3*‖s‖) * (3*‖s+1‖) := by gcongr; exact hd.1; exact hd.2
      _ = ‖perron 1 (width X) s‖ * (width X * ‖s‖ * ‖s+1‖) * (36*X) := by
        unfold width; field_simp; ring
      _ ≤ 5*(36*X) := by gcongr
      _ = _ := by ring


lemma ramp_decay (hX : 8 ≤ X) (t : ℝ) :
    ‖perron 1 (width X) ((line X : ℂ) + t*I)‖ * (1+|t|) * (1+|t|)^(2*gap X) ≤ 540 := by
  let u := 1+|t|
  let z := perron 1 (width X) ((line X : ℂ) + t*I)
  change ‖z‖ * u * u^(2*gap X) ≤ _
  have hu : 0 < u := by unfold u; positivity
  have hx : 0 < X := by linarith
  obtain ⟨ha,hb⟩ := ramp_bounds hX t
  by_cases h : u ≤ X
  · have hpow := (Real.rpow_le_rpow hu.le h (by linarith [gap_pos hX] : 0 ≤ 2*gap X)).trans
      (shift_cost' hX)
    exact (mul_le_mul ha hpow (by positivity) (by norm_num)).trans (by norm_num)
  · have hv : 1 ≤ u/X := (one_le_div hx).2 (le_of_not_ge h)
    have hpow : u^(2*gap X) ≤ 3 * (u/X) := by
      calc
        _ = X^(2*gap X) * (u/X)^(2*gap X) := by
          rw [← Real.mul_rpow hx.le (by positivity), mul_div_cancel₀ _ hx.ne']
        _ ≤ _ := by
          refine mul_le_mul (shift_cost' hX) ?_ (by positivity) (by norm_num)
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le hv (by linarith [gap_le hX] : 2*gap X ≤ 1)
    refine (mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ ‖z‖ * u)).trans ?_
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hx]
    change ‖z‖ * u * u ≤ 180 * X at hb
    linarith only [hb]

def spec (X : ℝ) (B : ℝ → ℂ) (t : ℝ) :=
  B t * perron 1 (width X) ((line X : ℂ) + t*I)

def tailWeight (d t : ℝ) := (1+|t|)^(-1-d)

lemma norm_spec {q : ℕ} [NeZero q] (hC : 0 < C) (hX : 8 ≤ X) (hq : (q:ℝ) ≤ X)
    {B : ℝ → ℂ} (hb : ∀ t : ℝ, ‖B t‖ ≤ C * Real.log (2 * (q:ℝ) * (2 + |t|)) *
      (1 + (line X-1/2)⁻¹)) (t : ℝ) :
    ‖spec X B t‖ ≤ amplitude C X * tailWeight (gap X) t := by
  let u := 1 + |t|
  let k := ‖perron 1 (width X) ((line X : ℂ) + t*I)‖
  have hu : 0 < u := by unfold u; positivity
  have hL := one_L hX
  have hg := gap_pos hX
  have hk : k * u * u^(2*gap X) ≤ 540 := ramp_decay hX t
  have hB : ‖B t‖ ≤ C * (12*L X*u^(gap X)) * (5*L X) := by
    refine (hb t).trans ?_
    have e : 1 + (line X - 1/2)⁻¹ = 1 + 4 * L X := by simp [line, gap]
    rw [e]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (log_cost hX hq t) hC.le) (by linarith)
      (by positivity) (by positivity)
  rw [spec, norm_mul, tailWeight, show -1-gap X = -(1+gap X) by ring,
    Real.rpow_neg hu.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  change ‖B t‖ * k * u^(1+gap X) ≤ _
  have hk0 : 0 ≤ k := norm_nonneg _
  calc
    _ ≤ C * (12*L X*u^(gap X)) * (5*L X) * k * u^(1+gap X) := by gcongr
    _ = 60*C*L X^2 * (k*u*u^(2*gap X)) := by
      rw [Real.rpow_add hu, Real.rpow_one, two_mul, Real.rpow_add hu]; ring
    _ ≤ 60*C*L X^2 * 540 := by gcongr
    _ ≤ _ := by unfold amplitude; nlinarith only [sq_nonneg (L X), mul_nonneg hC.le (sq_nonneg (L X))]

lemma tail_mass {d : ℝ} (hd : 0 < d) : (∫ t, tailWeight d t) = 2 / d := by
  have he : (∫ t in Ioi (0:ℝ), (1+t)^(-1-d)) = (∫ t in Ioi (1:ℝ), t^(-1-d)) := by
    let f := (Ioi (1:ℝ)).indicator (fun t : ℝ => t^(-1-d))
    have hi := integral_add_left_eq_self (μ := volume) f 1
    have h (x : ℝ) : f (1+x) = (Ioi (0:ℝ)).indicator (fun t => (1+t)^(-1-d)) x := by
      simp [f, indicator, Set.mem_Ioi]
    simp_rw [h] at hi
    unfold f at hi
    rwa [integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Ioi] at hi
  unfold tailWeight
  rw [integral_comp_abs (f := fun t : ℝ => (1+t)^(-1-d)), he,
    integral_Ioi_rpow_of_lt (by linarith) (by norm_num), Real.one_rpow,
    show -1-d+1 = -d by ring]
  ring

lemma tail_integrable {d : ℝ} (hd : 0 < d) : Integrable (tailWeight d) := by
  by_contra h
  exact (by positivity : 0 < 2/d).ne' ((tail_mass hd).symm.trans (integral_undef h))

lemma cont_spec (hX : 8 ≤ X) {B : ℝ → ℂ} (hb : Continuous B) : Continuous (spec X B) := by
  have hw := (width_ok hX).1
  apply hb.mul
  refine continuous_iff_continuousAt.mpr fun t =>
    (Perron.kernel_analytic (by norm_num : (0:ℝ) < 1) hw ((line X : ℂ)+t*I)
      (by simp; linarith [(line_mem hX).1])).continuousAt.comp
        (f := fun u : ℝ => (line X : ℂ)+u*I) (by fun_prop)

/-- A single integrable spectral envelope also controls all truncated inverses. -/
theorem spectrum_estimates {A : ℝ → ℂ} (hC : 0 < C) (hX : 8 ≤ X)
    (hA : AEStronglyMeasurable A volume)
    (hs : ∀ t : ℝ, ‖A t‖ ≤ amplitude C X * tailWeight (gap X) t) :
    Integrable A ∧ (∫ t, ‖A t‖) ≤ 8 * amplitude C X * L X ∧
    ∀ t : ℝ, ‖A t‖ ≤ amplitude C X / (1+|t|) := by
  have hw := (tail_integrable (gap_pos hX)).const_mul (amplitude C X)
  have hi := hw.mono' hA (Filter.Eventually.of_forall hs)
  refine ⟨hi, (integral_mono hi.norm hw hs).trans_eq ?_, fun t => (hs t).trans ?_⟩
  · rw [integral_const_mul, tail_mass (gap_pos hX), div_eq_mul_inv, gap, inv_inv]; ring
  · rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (amp_pos hC hX).le
    simpa only [Real.rpow_neg_one, tailWeight] using
      Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (abs_nonneg t) : 1 ≤ 1+|t|)
        (by linarith [gap_pos hX] : -1-gap X ≤ -1)

end Sharp
end
end GRHPillars
