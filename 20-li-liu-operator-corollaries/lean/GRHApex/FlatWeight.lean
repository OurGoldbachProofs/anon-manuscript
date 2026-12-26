module

/- The tangent estimates adapt GRHDeep.BinaryTaper (Apache-2.0).
   A difference of two smooth cutoffs has zero endpoints on a short block. -/
public import GRHDeep.BinaryTaper

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHApex.Flat
noncomputable section
open GRHDeep.Weighted Set Filter
open scoped Topology

def squarePart (t : ℝ) : ℝ := max t 0 ^ 2

theorem squarePart_deriv (t : ℝ) :
    HasDerivAt squarePart (2 * max t 0) t := by
  have hleft (x : ℝ) (hx : x ≤ 0) : squarePart x = 0 := by
    simp [squarePart, max_eq_right hx]
  have hright (x : ℝ) (hx : 0 ≤ x) : squarePart x = x*x := by
    rw [squarePart, max_eq_left hx, sq]
  have hmul (x : ℝ) : HasDerivAt (fun y : ℝ => y*y) (2*x) x :=
    ((hasDerivAt_id' x).mul (hasDerivAt_id' x)).congr_deriv (by ring)
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [max_eq_right ht.le, mul_zero]
    refine (hasDerivAt_const _ 0).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds ht] with x hx using hleft x hx.le
  · rw [max_self]
    have hl : HasDerivWithinAt squarePart (2*0) (Iic 0) 0 := by
      rw [mul_zero]
      exact (hasDerivAt_const _ 0).hasDerivWithinAt.congr_of_mem hleft le_rfl
    have hr : HasDerivWithinAt squarePart (2*0) (Ici 0) 0 :=
      (hmul 0).hasDerivWithinAt.congr_of_mem hright le_rfl
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hl.union hr
  · rw [max_eq_left ht.le]
    refine (hmul t).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds ht] with x hx using hright x hx.le

/-- A quadratic spline, constant on each side of [1,2]. -/
def cutoff (t : ℝ) : ℝ :=
  1 - 2 * (squarePart (t-1) - 2 * squarePart (t-3/2) + squarePart (t-2))

def cutoffSlope (t : ℝ) : ℝ :=
  -4 * (max (t-1) 0 - 2 * max (t-3/2) 0 + max (t-2) 0)

theorem cutoff_deriv (t : ℝ) : HasDerivAt cutoff (cutoffSlope t) t := by
  have hs (a : ℝ) : HasDerivAt (fun x => squarePart (x-a)) (2*max (t-a) 0) t := by
    exact ((squarePart_deriv _).comp t ((hasDerivAt_id' t).sub_const a)).congr_deriv
      (mul_one _)
  refine (((((hs 1).sub ((hs (3/2)).const_mul 2)).add (hs 2)).const_mul 2).const_sub 1).congr_deriv ?_
  unfold cutoffSlope
  ring

theorem cutoff_slope_bounds (t : ℝ) : -2 ≤ cutoffSlope t ∧ cutoffSlope t ≤ 0 := by
  unfold cutoffSlope
  simp only [max_def]
  split_ifs <;> constructor <;> linarith

theorem cutoff_anti : Antitone cutoff :=
  antitone_of_hasDerivAt_nonpos cutoff_deriv fun x => (cutoff_slope_bounds x).2

theorem cutoff_one {t : ℝ} (ht : t ≤ 1) : cutoff t = 1 := by
  simp [cutoff,squarePart,max_eq_right (sub_nonpos.mpr ht),
    max_eq_right (by linarith : t-3/2 ≤ 0),max_eq_right (by linarith : t-2 ≤ 0)]

theorem cutoff_zero {t : ℝ} (ht : 2 ≤ t) : cutoff t = 0 := by
  simp only [cutoff,squarePart,max_eq_left (by linarith : 0 ≤ t-1),
    max_eq_left (by linarith : 0 ≤ t-3/2),max_eq_left (sub_nonneg.mpr ht)]
  ring

variable {j N : ℕ}

def weight (N : ℕ) (x : ℝ) : ℝ := cutoff (x/N)

def weightSlope (N : ℕ) (x : ℝ) : ℝ := cutoffSlope (x/N) / N

theorem weight_one (hN : 1 ≤ N) {x : ℝ} (hx : x ≤ N) : weight N x = 1 :=
  cutoff_one ((div_le_one (by positivity : (0:ℝ) < N)).mpr hx)

theorem weight_zero (hN : 1 ≤ N) {x : ℝ} (hx : 2*(N:ℝ) ≤ x) : weight N x = 0 :=
  cutoff_zero ((le_div_iff₀ (by positivity : (0:ℝ) < N)).mpr hx)

theorem weight_anti (hN : 1 ≤ N) : Antitone (weight N) := by
  intro x y h
  exact cutoff_anti (div_le_div_of_nonneg_right h (by positivity))

theorem weight_mem (hN : 1 ≤ N) (x : ℝ) : 0 ≤ weight N x ∧ weight N x ≤ 1 := by
  constructor
  · rcases le_total x (2*N) with hx | hx
    · exact (weight_zero hN le_rfl).symm.le.trans (weight_anti hN hx)
    · exact (weight_zero hN hx).ge
  · rcases le_total x (N:ℝ) with hx | hx
    · exact (weight_one hN hx).le
    · exact (weight_anti hN hx).trans (weight_one hN le_rfl).le

theorem weight_mono (hj : 1 ≤ j) (hl : j ≤ N) (x : ℝ) : weight j x ≤ weight N x := by
  by_cases hx : x ≤ 0
  · rw [weight_one hj (by linarith [Nat.cast_nonneg (α := ℝ) j]),
      weight_one (hj.trans hl) (by linarith [Nat.cast_nonneg (α := ℝ) N])]
  exact cutoff_anti (div_le_div_of_nonneg_left (not_le.mp hx).le (by positivity)
    (Nat.cast_le.mpr hl))

theorem weight_deriv (N : ℕ) (x : ℝ) : HasDerivAt (weight N) (weightSlope N x) x := by
  refine ((cutoff_deriv _).comp x ((hasDerivAt_id' x).div_const (N:ℝ))).congr_deriv ?_
  rw [weightSlope, ← mul_div_assoc, mul_one]

theorem weight_slope_bound (N : ℕ) (x : ℝ) : |weightSlope N x| ≤ 2/N := by
  rw [weightSlope, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  obtain ⟨hl,hu⟩ := cutoff_slope_bounds (x/N)
  exact abs_le.mpr ⟨hl, by linarith⟩

def bump (j N : ℕ) (x : ℝ) : ℂ := ↑(weight N x - weight j x)

def bumpSlope (j N : ℕ) (x : ℝ) : ℂ := ↑(weightSlope N x - weightSlope j x)

def tangent (j N : ℕ) (x : ℝ) : ℂ := bump j N x * (scale j * x) / 10

theorem bump_bound (hj : 1 ≤ j) (hl : j ≤ N) (x : ℝ) : ‖bump j N x‖ ≤ 1 := by
  rw [bump, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (weight_mono hj hl x))]
  exact (sub_le_self _ (weight_mem hj x).1).trans (weight_mem (hj.trans hl) x).2

theorem bump_slope_bound (hj : 1 ≤ j) (hl : j ≤ N) (x : ℝ) : ‖bumpSlope j N x‖ ≤ 4/j := by
  rw [bumpSlope, Complex.norm_real, Real.norm_eq_abs]
  refine (abs_sub _ _).trans ((add_le_add (weight_slope_bound N x) (weight_slope_bound j x)).trans ?_)
  have he : (2:ℝ)/N ≤ 2/j := div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (Nat.cast_le.mpr hl)
  exact (add_le_add he le_rfl).trans_eq (by ring)

theorem bump_taper (hj : 16 ≤ j) (hl : j ≤ N) (hu : N ≤ 3*j) :
    Taper j (bump j N) (bumpSlope j N) := by
  have hj' : 1 ≤ j := by omega
  have hN := hj'.trans hl
  refine ⟨fun x => ((weight_deriv N x).sub (weight_deriv j x)).ofReal_comp,
    by unfold bumpSlope weightSlope cutoffSlope; fun_prop, ?_, ?_, ?_, ?_⟩
  · rw [bump, weight_one hN (Nat.cast_le.mpr hl), weight_one hj' le_rfl,
      sub_self, Complex.ofReal_zero]
  · have hn : (N:ℝ) ≤ 3*j := by exact_mod_cast hu
    rw [bump, weight_zero hN (by linarith), weight_zero hj' (by linarith [Nat.cast_nonneg (α := ℝ) j]),
      sub_self, Complex.ofReal_zero]
  · exact fun x _ => (bump_bound hj' hl x).trans (by norm_num)
  · exact fun x _ => (bump_slope_bound hj' hl x).trans
      (div_le_div_of_nonneg_right (by norm_num) (by positivity))

theorem base_taper (hj : 16 ≤ j) (hl : j ≤ N) (hu : N ≤ 3*j) :
    ∃ d, Taper j (bump j N) d := ⟨_,bump_taper hj hl hu⟩

theorem derivative_taper (hj : 16 ≤ j) (hl : j ≤ N) (hu : N ≤ 3*j) :
    ∃ d, Taper j (tangent j N) d := by
  have p := bump_taper hj hl hu
  have hj' : 1 ≤ j := by omega
  have hj0 : (0:ℝ) < j := by positivity
  have hm (x : ℝ) (hx : x ∈ Icc (j:ℝ) (6*j)) : ‖scale j * (x:ℂ)‖ ≤ 12 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hj0.trans_le hx.1)]
    exact (mul_le_mul (scale_bound hj) hx.2 (hj0.le.trans hx.1) (by positivity)).trans_eq
      (by field_simp; norm_num)
  refine ⟨fun x => (bumpSlope j N x * (scale j * x) + bump j N x * scale j) / 10,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have hh := ((hasDerivAt_id' x).ofReal_comp).const_mul (scale j)
    rw [Complex.ofReal_one, mul_one] at hh
    exact ((p.diff x).mul hh).div_const _
  · exact ((p.cont.mul (continuous_const.mul Complex.continuous_ofReal)).add
      (p.continuous.mul_const _)).div_const _
  · rw [tangent, p.left, zero_mul, zero_div]
  · rw [tangent, p.right, zero_mul, zero_div]
  · intro x hx
    rw [tangent, norm_div, norm_mul]
    rw [show ‖(10 : ℂ)‖ = 10 by norm_num]
    exact (div_le_div_of_nonneg_right
      (mul_le_mul (bump_bound hj' hl x) (hm x hx) (norm_nonneg _) (by norm_num))
      (by norm_num : (0:ℝ) ≤ 10)).trans (by norm_num : (1:ℝ) * 12 / 10 ≤ 16)
  · intro x hx
    rw [norm_div]
    norm_num
    refine (div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num : (0:ℝ) ≤ 10)).trans ?_
    rw [norm_mul, norm_mul (bump _ _ _)]
    refine (div_le_div_of_nonneg_right (add_le_add
      (mul_le_mul (bump_slope_bound hj' hl x) (hm x hx) (norm_nonneg _) (by positivity))
      (mul_le_mul (bump_bound hj' hl x) (scale_bound hj) (norm_nonneg _) (by norm_num)))
      (by norm_num : (0:ℝ) ≤ 10)).trans ?_
    field_simp
    norm_num

end
end GRHApex.Flat
