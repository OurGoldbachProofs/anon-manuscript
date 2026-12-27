module
public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace LehmerHedgehogAndHankelSystems

/-- Two weighted arithmetic-geometric mean certificates on either side
of the sixth roots of unity. -/
lemma envelope_amgm {x y z a b c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : 13*(a*x) + b*y + 18*(c*z) = 32)
    (ht : 1 ≤ 1200000 * (a^13 * b * c^18)) :
    x^13 * y * z^18 ≤ 1200000 := by
  have e (u : ℝ) : u ≤ Real.exp (u-1) := by simpa using Real.add_one_le_exp (u-1)
  have e' : (a*x)^13 * (b*y) * (c*z)^18 ≤
      Real.exp (a*x-1)^13 * Real.exp (b*y-1) * Real.exp (c*z-1)^18 := by
    gcongr <;> apply e
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add] at e'
  norm_num at e'
  rw [show 13*(a*x-1)+(b*y-1)+18*(c*z-1) = 0 by linarith only [h], Real.exp_zero] at e'
  apply le_of_mul_le_mul_right _ (show 0 < a^13*b*c^18 by positivity)
  refine le_trans ?_ ht
  convert e' using 1
  ring

lemma envelope_real (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 4) :
    x^13 * (4-x) * |x-3|^18 ≤ 1200000 := by
  rcases le_total x 3 with h | h
  · rw [abs_of_nonpos (by linarith : x-3 ≤ 0), neg_sub]
    exact envelope_amgm (a := 95/117) (b := 1/3) (c := 46/81)
      hx (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
      (by ring) (by norm_num)
  rw [abs_of_nonneg (by linarith : 0 ≤ x-3)]
  exact envelope_amgm (a := 10/39) (b := 22) (c := 28/27)
    hx (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
    (by ring) (by norm_num)

def envelope (z : ℂ) : ℂ := (z+1)^4 * (z-1) * (z^3+1)^9

lemma envelope_circle (z : ℂ) (hz : ‖z‖ = 1) : ‖envelope z‖^2 ≤ 1200000 := by
  let x := ‖z+1‖^2
  have hs : x + ‖z-1‖^2 = 4 := by
    have e := parallelogram_law_with_norm ℂ z 1
    norm_num [hz] at e
    exact e
  have hx : x = 2 + 2*z.re := by
    unfold x
    rw [Complex.sq_norm, Complex.normSq_add, Complex.normSq_eq_norm_sq, hz]
    simp
    ring
  have hz' : z * (starRingEnd ℂ) z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  have hb : z^2 - z + 1 = z * (↑(x-3) : ℂ) := by
    have e : (↑(x-3) : ℂ) = z + (starRingEnd ℂ) z - 1 := by
      rw [hx, Complex.add_conj]
      push_cast
      ring
    rw [e]
    linear_combination -hz'
  have hf : ‖z^3+1‖^2 = x * |x-3|^2 := by
    rw [show z^3+1 = (z+1)*(z^2-z+1) by ring, hb, norm_mul, norm_mul, hz,
      Complex.norm_real, Real.norm_eq_abs, one_mul, mul_pow]
  rw [envelope, norm_mul, norm_mul, norm_pow, norm_pow, mul_pow, mul_pow,
    ← pow_mul, Nat.mul_comm 4 2, pow_mul, ← pow_mul ‖z^3+1‖, Nat.mul_comm 9 2, pow_mul, hf]
  change x^4 * ‖z-1‖^2 * (x * |x-3|^2)^9 ≤ _
  rw [show ‖z-1‖^2 = 4-x by linarith only [hs]]
  convert envelope_real x (sq_nonneg _) (by linarith only [hs, sq_nonneg ‖z-1‖]) using 1
  ring

lemma envelope_disk {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖envelope z‖^2 ≤ 1200000 := by
  rw [← norm_pow]
  have hd : Differentiable ℂ (fun w : ℂ => envelope w ^ 2) := by unfold envelope; fun_prop
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.closedBall (0 : ℂ) 1)
    Metric.isBounded_closedBall hd.diffContOnCl
  · intro w hw
    rw [frontier_closedBall _ one_ne_zero, Metric.mem_sphere, dist_zero_right] at hw
    rw [norm_pow]
    exact envelope_circle w hw
  · exact subset_closure (by simpa [Metric.mem_closedBall] using hz)

lemma envelope_reciprocal {z : ℂ} (hz : z ≠ 0) :
    envelope z = -(z^32 * envelope z⁻¹) := by
  unfold envelope
  rw [show z^32 = z^4 * z * (z^3)^9 by ring, inv_pow]
  have a : z*(z⁻¹+1) = z+1 := by rw [mul_add, mul_inv_cancel₀ hz, mul_one, add_comm]
  have b : z*(z⁻¹-1) = -(z-1) := by rw [mul_sub, mul_inv_cancel₀ hz, mul_one, neg_sub]
  have c : z^3*((z^3)⁻¹+1) = z^3+1 := by
    rw [mul_add, mul_inv_cancel₀ (pow_ne_zero _ hz), mul_one, add_comm]
  calc
    _ = -((z*(z⁻¹+1))^4 * (z*(z⁻¹-1)) * (z^3*((z^3)⁻¹+1))^9) := by rw [a,b,c]; ring
    _ = _ := by ring

theorem envelope_global (z : ℂ) : ‖envelope z‖^2 ≤ 1200000 * max 1 ‖z‖ ^ 64 := by
  rcases le_total ‖z‖ 1 with h | h
  · rw [max_eq_left h, one_pow, mul_one]
    exact envelope_disk h
  have hn : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le h)
  have he := envelope_disk (z := z⁻¹) (by rw [norm_inv]; exact inv_le_one_of_one_le₀ h)
  rw [envelope_reciprocal hn, norm_neg, norm_mul, norm_pow, mul_pow, ← pow_mul, max_eq_right h,
    mul_comm]
  exact mul_le_mul_of_nonneg_right he (by positivity)

#print axioms envelope_amgm
#print axioms envelope_real
#print axioms envelope_circle
#print axioms envelope_disk
#print axioms envelope_reciprocal
#print axioms envelope_global

end LehmerHedgehogAndHankelSystems

