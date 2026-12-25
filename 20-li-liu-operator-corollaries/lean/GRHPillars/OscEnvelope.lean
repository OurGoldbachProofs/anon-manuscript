module

/- Ported from GRHClassical (Apache-2.0) with new module paths and namespace. -/

public import GRHPillars.OscLocal
public import GRHPillars.OscKernel
public import GRHPillars.OscWeight
public import GRHPillars.CoShift

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GRHPillars.Sharp
noncomputable section
open Complex Filter MeasureTheory Set Metric
open scoped Topology Classical

open Contour
variable {X Y a t : ℝ} {q : ℕ} [NeZero q]

def pointConstant := logControlConstant + 4

theorem point_pos : 0 < pointConstant := by
  unfold pointConstant
  linarith [explicit_log_control.1]

def B (χ : DirichletCharacter ℂ q) (X t : ℝ) : ℂ :=
  contourLog χ ((line X:ℂ) + t*I)

def K (X t : ℝ) : ℂ := perron 1 (width X) ((line X:ℂ) + t*I)

theorem gap_eighth (hX : 8 ≤ X) : gap X ≤ 1/8 := by
  have hL : 2 ≤ L X := by
    have he := Real.exp_one_lt_three
    have he2 : Real.exp 2 ≤ 3*X := by
      rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos 1]
    exact (Real.le_log_iff_exp_le (by linarith)).mpr he2
  rw [gap, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

theorem cont_B (hg : PrimitiveGRH) (χ : DirichletCharacter ℂ q) (hX : 8 ≤ X) :
    Continuous (B χ X) := continuous_contour χ (all_of_primitive hg) (line_mem hX).1 (line_mem hX).2

theorem bound_B (hg : PrimitiveGRH) (χ : DirichletCharacter ℂ q) (hX : 8 ≤ X) (t : ℝ) :
    ‖B χ X t‖ ≤ pointConstant * logHeight q t * (1 + (line X - 1/2)⁻¹) :=
  contour_line_bound χ (all_of_primitive hg) explicit_log_control.2
    (line_mem hX).1 (line_mem hX).2 t

theorem int_spec (hg : PrimitiveGRH) (χ : DirichletCharacter ℂ q) (hX : 8 ≤ X) :
    Integrable (spec X (B χ X)) := by
  have hd : 0 < line X - 1/2 := sub_pos.mpr (line_mem hX).1
  have hp := point_pos
  apply line_integrable (q := q) (A := pointConstant * (1 + (line X-1/2)⁻¹))
    (line_mem hX).1 (by norm_num : (0:ℝ) < 1) (width_ok hX).1 (by positivity)
    (cont_B hg χ hX)
  intro t
  rw [mul_right_comm]
  exact bound_B hg χ hX t

/-- Separate the conductor from the smoothing scale. -/
theorem log_conductor (hX : 8 ≤ X) (hY : X ≤ Y) (hq : (q:ℝ) ≤ Y) (a : ℝ) :
    logHeight q a ≤ 13 * L Y * (1+|a|)^(gap X) := by
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_neZero q
  have h₁ := log_cost (q := 1) hX (by simp; linarith) a
  have h₂ : L X ≤ L Y := Real.log_le_log (by linarith) (by linarith : 3*X ≤ 3*Y)
  have h₃ : Real.log q ≤ L Y := Real.log_le_log hq0 (by linarith : (q:ℝ) ≤ 3*Y)
  have h₄ := Real.one_le_rpow (le_add_of_nonneg_right (abs_nonneg a) : 1 ≤ 1 + |a|) (gap_pos hX).le
  unfold logHeight
  rw [show 2 * (q:ℝ) * (2 + |a|) = (q:ℝ) * (2 * ((1:ℕ):ℝ) * (2 + |a|)) by push_cast; ring,
    Real.log_mul hq0.ne' (by positivity)]
  refine (add_le_add h₃ h₁).trans ?_
  have h₅ : 0 < L Y := zero_lt_one.trans_le ((one_L hX).trans h₂)
  nlinarith only [le_mul_of_one_le_right h₅.le h₄,
    mul_le_mul_of_nonneg_right h₂ (zero_le_one.trans h₄)]

theorem nearby_height (hX : 8 ≤ X) (ht : t ∈ Icc (a-1/8) (a+1/8)) :
    logHeight q (t + gap X) ≤ 2 * logHeight q a := by
  have hd := gap_eighth hX
  have hd' := gap_pos hX
  have h : |t + gap X| ≤ |a| + 1 := abs_le.mpr
    ⟨by linarith [ht.1,neg_le_abs a],by linarith [ht.2,le_abs_self a]⟩
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_neZero q
  have hb : 2 * (q:ℝ) * (2 + |t + gap X|) ≤ 2 * (2 * (q:ℝ) * (2 + |a|)) := by
    rw [mul_left_comm (2 : ℝ) (2 * (q:ℝ))]
    gcongr
    linarith [abs_nonneg a]
  refine (Real.log_le_log (by positivity) hb).trans ?_
  rw [Real.log_mul (by norm_num) (by positivity)]
  change Real.log 2 + logHeight q a ≤ _
  linarith [logHeight_ge_one q a, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem shifted_bound (hg : PrimitiveGRH) (χ : DirichletCharacter ℂ q) (hX : 8 ≤ X)
    (ht : t ∈ Icc (a-1/8) (a+1/8)) :
    ‖B χ X (t + gap X)‖ * gap X ≤ 4 * pointConstant * logHeight q a := by
  have hp := point_pos
  have hd := gap_pos hX
  have ha := zero_lt_one.trans_le (logHeight_ge_one q a)
  calc
    _ ≤ pointConstant * logHeight q (t+gap X) * (1 + (line X-1/2)⁻¹) * gap X :=
      mul_le_mul_of_nonneg_right (bound_B hg χ hX _) hd.le
    _ = pointConstant * logHeight q (t+gap X) * (gap X + 1) := by
      rw [line, add_sub_cancel_left, mul_assoc, add_mul, inv_mul_cancel₀ hd.ne', one_mul]
    _ ≤ pointConstant * (2 * logHeight q a) * 2 := by
      gcongr
      · exact nearby_height hX ht
      · linarith [gap_le hX]
    _ = _ := by ring

def envelope (X a : ℝ) := (1 + |a|) ^ (-(1 + 2 * gap X))

theorem env_pos (X a : ℝ) : 0 < envelope X a := Real.rpow_pos_of_pos (by positivity) _

theorem near_decay (hX : 8 ≤ X) (ht : t ∈ Icc (a-1/8) (a+1/8)) {k b : ℝ}
    (hk : 0 ≤ k) (h : k * (1 + |t|) * (1 + |t|) ^ (2*gap X) ≤ b) :
    k ≤ 4 * b * envelope X a := by
  have hu : 1 + |a| ≤ 2 * (1 + |t|) := by
    have : |a| ≤ |t| + 1 := abs_le.mpr
      ⟨by linarith [ht.2,neg_le_abs t], by linarith [ht.1,le_abs_self t]⟩
    linarith [abs_nonneg t]
  rw [envelope,Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have hd := gap_pos hX
  have he : (2:ℝ)^(1+2*gap X) ≤ 4 := (Real.rpow_le_rpow_of_exponent_le
    (by norm_num : (1:ℝ) ≤ 2) (by linarith [gap_le hX] : 1+2*gap X ≤ 2)).trans
      (by rw [Real.rpow_two]; norm_num)
  calc
    _ ≤ k * (2 * (1 + |t|)) ^ (1 + 2 * gap X) := by gcongr
    _ = (2:ℝ)^(1+2*gap X) * (k * (1+|t|) * (1+|t|)^(2*gap X)) := by
      rw [Real.mul_rpow (by norm_num) (by positivity),
        Real.rpow_add (by positivity : 0 < 1+|t|), Real.rpow_one]
      ring
    _ ≤ 4 * b := mul_le_mul he h (by positivity) (by norm_num)

theorem env_height (hX : 8 ≤ X) (hY : X ≤ Y) (hq : (q:ℝ) ≤ Y) (a : ℝ) :
    logHeight q a * envelope X a ≤ 13 * L Y * tailWeight (gap X) a := by
  refine (mul_le_mul_of_nonneg_right (log_conductor hX hY hq a) (env_pos X a).le).trans_eq ?_
  rw [envelope, tailWeight, mul_assoc, ← Real.rpow_add (by positivity : 0 < 1+|a|)]
  ring_nf

end
end GRHPillars.Sharp
