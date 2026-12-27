module
public import EffectiveRothLehmerAndPisot.PlaceFactors

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace EffectiveRothLehmerAndPisot

open Real Polynomial

noncomputable def coeffCost (Q : ℂ[X]) : ℝ :=
  1 + ∑ i ∈ Finset.range (Q.natDegree+1), ‖Q.coeff i‖

lemma coeffCost_pos (Q : ℂ[X]) : 0 < coeffCost Q := by
  unfold coeffCost
  positivity

lemma eval_majorant {Q : ℂ[X]} {x : ℂ} {R : ℝ} {d : ℕ}
    (hd : Q.natDegree ≤ d) (hr : 1 ≤ R) (hx : ‖x‖ ≤ R) :
    ‖Q.eval x‖ ≤ coeffCost Q * R^d := by
  rw [eval_eq_sum_range]
  refine (norm_sum_le _ _).trans ?_
  unfold coeffCost
  rw [add_mul, Finset.sum_mul]
  apply le_add_of_nonneg_of_le (by positivity)
  refine Finset.sum_le_sum fun i hi => ?_
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) hx i).trans
    (pow_le_pow_right₀ hr ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hd))) (norm_nonneg _)

lemma arch_factor {P Q : ℂ[X]} {α x : ℂ} {p q H : ℝ} {d : ℕ}
    (split : P = (X - C α) * Q) (hd : Q.natDegree ≤ d) (hq : 0 < q)
    (hp : |p| ≤ H) (hqH : q ≤ H) (hx : ‖x‖ ≤ H / q) :
    |p| * q * q ^ d * ‖P.eval x‖ ≤ H ^ (d+2) * coeffCost Q * ‖α-x‖ := by
  have hH := hq.trans_le hqH
  rw [split, eval_mul, eval_sub, eval_X, eval_C, norm_mul, norm_sub_rev]
  calc
    _ ≤ H * H * q ^ d * (‖α-x‖ * (coeffCost Q * (H/q)^d)) := by
      have := coeffCost_pos Q
      gcongr
      exact eval_majorant hd ((one_le_div hq).mpr hqH) hx
    _ = _ := by rw [div_pow, pow_add]; field_simp

lemma complex_height {x α : ℂ} {p q : ℝ} (hq : 0 < q)
    (hx : ‖x‖ = |p| / q) (h : ‖α - x‖ < 1) :
    max |p| q ≤ (1 + ‖α‖) * q := by
  have ht := norm_sub_le (α-x) α
  rw [sub_right_comm, sub_self, zero_sub, norm_neg, hx] at ht
  exact max_le ((div_le_iff₀ hq).mp (by linarith)) (by nlinarith [norm_nonneg α])

theorem nonreal_separation (α : ℂ) (x : ℝ) : |α.im| ≤ ‖α - x‖ := by
  simpa using Complex.abs_im_le_norm (α - x)

lemma contact_log {F H V B : ℝ} {d : ℕ} (hf : 0 < F) (hH : 0 < H)
    (hv : 0 < V) (hb : 0 < B) (factor : F ≤ H^(d+2) * B * V) :
    -log V ≤ (d+2 : ℝ) * log H - log F + log B := by
  have h := log_le_log hf factor
  rw [log_mul (by positivity) hv.ne', log_mul (by positivity) hb.ne', log_pow] at h
  push_cast at h
  linarith

theorem arch_ridout {d : ℕ} {η : ℝ} (D : MarkedLine d η)
    (hh : ∀ y, 0 ≤ D.height y) (he : 0 ≤ η) {y : ℚ} (hy : y ≠ 0)
    (hn : 0 ≤ D.truncated y) {P Q : ℂ[X]} {α x : ℂ} {p q H W : ℝ}
    (split : P = (X - C α) * Q) (hd : Q.natDegree ≤ d) (hq : 0 < q)
    (hp : |p| ≤ H) (hqH : q ≤ H) (hx : ‖x‖ ≤ H/q) (hhx : D.height y = log H)
    (hw : 0 < W) (contact : exp (D.full y) ≤ |p| * q * q^d * ‖P.eval x‖ * W) :
    exp (-(exceptionCost D + log (coeffCost Q))) * H ^ (-(2 + η)) ≤ ‖α-x‖ * W := by
  have hH := hq.trans_le hqH
  have fac := contact.trans (mul_le_mul_of_nonneg_right (arch_factor split hd hq hp hqH hx) hw.le)
  rw [mul_assoc (H ^ (d+2) * coeffCost Q)] at fac
  have hv := pos_of_mul_pos_right ((exp_pos _).trans_le fac)
    (mul_nonneg (pow_nonneg hH.le _) (coeffCost_pos Q).le)
  apply ridout_lower D hh he hy hn hH hhx hv
  have hc := contact_log (exp_pos _) hH hv (coeffCost_pos Q) fac
  rw [log_exp, ← hhx] at hc
  exact hc

lemma local_factor {K : Type*} [NormedField K] {P Q : K[X]} {α x : K}
    {q U : ℝ} {d : ℕ} (split : P = (X - C α) * Q)
    (bound : q^d * ‖Q.eval x‖ ≤ U) :
    q^d * ‖P.eval x‖ ≤ U * ‖α - x‖ := by
  rw [split, eval_mul, eval_sub, eval_X, eval_C, norm_mul, norm_sub_rev, mul_comm ‖α - x‖,
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right bound (norm_nonneg _)

theorem finite_ridout {K : Type*} [NormedField K] {d : ℕ} {η : ℝ} (D : MarkedLine d η)
    (hh : ∀ y, 0 ≤ D.height y) (he : 0 ≤ η) {y : ℚ} (hy : y ≠ 0)
    (hn : 0 ≤ D.truncated y) {P Q : K[X]} {α x : K} {H W U A t : ℝ}
    (split : P = (X - C α) * Q) (hH : 0 < H) (hhx : D.height y = log H)
    (hw : 0 < W) (hu : 0 < U) (ha : 0 < A) (bound : t^d * ‖Q.eval x‖ ≤ U)
    (contact : exp (D.full y) ≤ H^(d+2) * A * (t^d * ‖P.eval x‖) * W) :
    exp (-(exceptionCost D + log (A * U))) * H ^ (-(2 + η)) ≤ ‖α-x‖ * W := by
  have fac : exp (D.full y) ≤ H^(d+2) * (A * U) * (‖α-x‖ * W) := by
    apply contact.trans
    have step := local_factor (d := d) split bound
    calc
      _ ≤ H^(d+2) * A * (U * ‖α-x‖) * W := by gcongr
      _ = _ := by ring
  have hv := pos_of_mul_pos_right ((exp_pos _).trans_le fac) (by positivity)
  apply ridout_lower D hh he hy hn hH hhx hv
  have hc := contact_log (exp_pos _) hH hv (mul_pos ha hu) fac
  rw [log_exp, ← hhx] at hc
  exact hc

#print axioms coeffCost_pos
#print axioms eval_majorant
#print axioms arch_factor
#print axioms complex_height
#print axioms nonreal_separation
#print axioms contact_log
#print axioms arch_ridout
#print axioms local_factor
#print axioms finite_ridout

end EffectiveRothLehmerAndPisot
