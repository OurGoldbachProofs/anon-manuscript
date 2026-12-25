module

/- Ported from GRHClassical (Apache-2.0) with new module paths and namespace. -/

/- Adapted from CentralZeroDensity (Apache-2.0). Changed namespace and imports. -/

public import GRHPillars.Spectrum
public import GRHPillars.MeSynthesis

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHPillars
noncomputable section
namespace Sharp

open MeasureTheory Complex Set
open scoped Classical

open ArithmeticFunction

variable {X C x h : ℝ} {q : ℕ}

/-- This cumulative sum includes zero, as in Abel's formula in Mathlib. -/
def cumul (a : ℕ → ℂ) (x : ℝ) : ℂ := ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, a n

lemma scale_perron (hx : 0 < x) (hh : 0 < h) (s : ℂ) :
    perron x (x*h) s = perron 1 h s * (x:ℂ)^s := by
  unfold perron
  rw [show x + x*h = x*(1+h) by ring, ofReal_mul, ofReal_mul,
    mul_cpow_ofReal_nonneg hx.le (by positivity), ofReal_one, one_cpow,
    cpow_add _ _ (ofReal_ne_zero.mpr hx.ne'), cpow_one]
  rw [show (x:ℂ)*h*s*(s+1) = x*((h:ℂ)*s*(s+1)) by ring,
      show (x:ℂ)^s*x*((1+h:ℝ):ℂ)^(s+1) - (x:ℂ)^s*x =
        (x:ℂ)*((((1+h:ℝ):ℂ)^(s+1)-1)*(x:ℂ)^s) by ring,
      mul_div_mul_left _ _ (ofReal_ne_zero.mpr hx.ne'), div_mul_eq_mul_div]

lemma ramp_eq (x h t : ℝ) : ramp x h t = Perron.cutoff x h t := by
  simp [ramp, Perron.cutoff, Perron.triangle]

def twist (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ := χ n * (vonMangoldt n : ℂ)

lemma smooth_eq (χ : DirichletCharacter ℂ q) (hx : 0 ≤ x) (hh : 0 < h) (hu : h ≤ 1) :
    (∑' n, twist χ n * ramp x h n) =
      cumul (twist χ) x + twist χ (⌊x⌋₊+1) * ramp x h (⌊x⌋₊+1 : ℕ) := by
  rw [tsum_eq_sum (s := Finset.Icc 0 (⌊x⌋₊+1)), Finset.sum_Icc_succ_top (Nat.zero_le _)]
  · congr 1
    refine Finset.sum_congr rfl (fun n hn => ?_)
    have hn' := (Nat.cast_le (α := ℝ)).mpr (Finset.mem_Icc.mp hn).2
    rw [ramp_eq, Perron.cutoff_eq_one hh (hn'.trans (Nat.floor_le hx)), mul_one]
  · intro n hn
    have k : (⌊x⌋₊:ℝ) + 1 + 1 ≤ n := by
      simp only [Finset.mem_Icc, Nat.zero_le, true_and, not_le] at hn
      exact_mod_cast hn
    rw [ramp_eq, Perron.cutoff_eq_zero hh.le (by linarith [Nat.lt_floor_add_one x]), mul_zero]

lemma smooth_cost (χ : DirichletCharacter ℂ q) (hX : 8 ≤ X)
    (hx : 1 ≤ x) (hx' : x ≤ 2*X) (hh : 0 < h) :
    ‖twist χ (⌊x⌋₊+1) * ramp x h (⌊x⌋₊+1 : ℕ)‖ ≤ L X := by
  have hn : (⌊x⌋₊:ℝ) + 1 ≤ 3*X := by linarith [Nat.floor_le (by linarith : 0 ≤ x)]
  rw [norm_mul, ramp_eq]
  refine (mul_le_of_le_one_right (norm_nonneg _) (Perron.norm_cutoff_le_one _ hh _)).trans ?_
  rw [twist, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
  refine (mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _)).trans
    (vonMangoldt_le_log.trans (Real.log_le_log (by positivity) ?_))
  push_cast
  exact hn

variable [NeZero q]

lemma cumul_eq (χ : DirichletCharacter ℂ q) (x : ℝ) :
    cumul (charCoeff χ) x = cumul (twist χ) x -
      (if χ = 1 then (1:ℂ) else 0) * ((⌊x⌋₊ : ℂ)+1) := by
  simp [cumul, charCoeff, Finset.sum_sub_distrib, twist, Nat.card_Icc, mul_comm]

lemma centre_cost (χ : DirichletCharacter ℂ q) (hx : 0 ≤ x)
    (hh : 0 < h) (hu : h ≤ 1) :
    ‖(if χ = 1 then (1:ℂ) else 0) * (((x + h/2 : ℝ):ℂ) - ((⌊x⌋₊:ℂ)+1))‖ ≤ 1 := by
  by_cases hχ : χ = 1
  · simp only [hχ, ↓reduceIte, one_mul]
    rw [show (⌊x⌋₊:ℂ)+1 = ((⌊x⌋₊+1 : ℝ):ℂ) by push_cast; rfl,
      ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [Nat.floor_le hx, Nat.lt_floor_add_one x]
  · simp [hχ]

lemma smooth_residual (χ : DirichletCharacter ℂ q) (hX : 8 ≤ X)
    (hx : 1 ≤ x) (hx' : x ≤ 2*X) (hh : 0 < h) (hu : h ≤ 1) {z : ℂ}
    (he : (∑' n, twist χ n * ramp x h n) =
      (if χ = 1 then (1:ℂ) else 0) * ((x + h/2 : ℝ):ℂ) + z) :
    ‖cumul (charCoeff χ) x - z‖ ≤ 2 * L X := by
  have hx0 : 0 ≤ x := by linarith
  rw [smooth_eq χ hx0 hh hu] at he
  rw [cumul_eq, show cumul (twist χ) x - (if χ = 1 then (1:ℂ) else 0) * ((⌊x⌋₊ : ℂ)+1) - z =
      (if χ = 1 then (1:ℂ) else 0) * (((x + h/2 : ℝ):ℂ) - ((⌊x⌋₊:ℂ)+1)) -
      twist χ (⌊x⌋₊+1) * ramp x h (⌊x⌋₊+1 : ℕ) by
        linear_combination he]
  exact (norm_sub_le _ _).trans ((add_le_add (centre_cost χ hx0 hh hu)
    (smooth_cost χ hX hx hx' hh)).trans (by linarith [one_L hX]))

/-- A uniform spectral description of every sharp prefix on the common scale. -/
theorem spectrum_of_shift (hb : ShiftBound) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ), 8 ≤ X → ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ X →
    ∀ χ : DirichletCharacter ℂ q, ∃ A : ℝ → ℂ,
      Integrable A ∧ (∫ t, ‖A t‖) ≤ 8 * amplitude C X * L X ∧
      (∀ t : ℝ, ‖A t‖ ≤ amplitude C X / (1+|t|)) ∧
      ∀ x ∈ Icc (X/8) (2*X), ‖cumul (charCoeff χ) x - synth (line X) A x‖ ≤ 2 * L X := by
  obtain ⟨C,hC,hb⟩ := hb
  refine ⟨C,hC,?_⟩
  intro X hX q _ hq χ
  obtain ⟨B,hbc,hbn,he⟩ := hb q χ (line X) (line_mem hX).1 (line_mem hX).2
  obtain ⟨hi,hm,hn⟩ := spectrum_estimates hC hX (cont_spec hX hbc).aestronglyMeasurable
    (norm_spec hC hX hq hbn)
  refine ⟨spec X B,hi,hm,hn,?_⟩
  intro x hx
  have hx1 : 1 ≤ x := by linarith [hx.1]
  have hx0 : 0 < x := by linarith
  have hw := (width_ok hX).1
  have hu : x*width X ≤ 1 := by
    rw [width, ← div_eq_mul_inv, div_le_iff₀ (by linarith : 0 < 4*X)]
    linarith [hx.2]
  have hh := mul_pos hx0 hw
  apply smooth_residual χ hX hx1 hx.2 hh hu
  unfold twist synth spec
  simp_rw [he x (x*width X) hx1 hh, scale_perron hx0 hw, mul_assoc]

lemma norm_synth {A : ℝ → ℂ} (hX : 8 ≤ X) (hx : x ∈ Icc (X/8) (2*X)) :
    ‖synth (line X) A x‖ ≤ (∫ t, ‖A t‖) * x^(line X) := by
  have hx0 : 0 < x := by linarith [hx.1]
  have hπ : ‖(1/(2 * Real.pi) : ℝ)‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
    linarith [Real.pi_gt_three]
  rw [synth, norm_smul]
  refine (mul_le_of_le_one_left (norm_nonneg _) hπ).trans
    ((norm_integral_le_integral_norm _).trans_eq ?_)
  rw [← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun t => ?_))
  simp [norm_cpow_eq_rpow_re_of_pos hx0]

lemma pow_cost (hX : 8 ≤ X) (hx : x ∈ Icc (X/8) (2*X)) :
    (x^(line X))^2 ≤ 200*X := by
  have hx0 : 0 < x := by linarith [hx.1]
  have hxp : 0 < X := by linarith
  have hc : 0 ≤ 2*line X := by linarith [(line_mem hX).1]
  rw [← Real.rpow_mul_natCast hx0.le, Nat.cast_ofNat, mul_comm]
  calc
    _ ≤ (2*X)^(2*line X) := Real.rpow_le_rpow hx0.le hx.2 hc
    _ = (2*X) * (2*X)^(2*gap X) := by
      rw [show 2*line X = 1 + 2*gap X by unfold line; ring, Real.rpow_add (by positivity),
        Real.rpow_one]
    _ ≤ (2*X)*3 := by
      gcongr
      exact (Real.rpow_le_rpow (by positivity : 0 ≤ 2*X) (by linarith : 2*X ≤ 3*X)
        (by linarith [gap_pos hX])).trans (shift_cost hX)
    _ ≤ _ := by linarith

end Sharp
end
end GRHPillars
