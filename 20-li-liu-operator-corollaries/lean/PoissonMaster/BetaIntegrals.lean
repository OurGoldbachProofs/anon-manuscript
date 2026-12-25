import PoissonMaster.Kernel
open intervalIntegral Finset
namespace PoissonMaster
noncomputable section

def betaIntegral (p r : ℝ) (l : ℕ) : ℝ :=
  ∫ s in (0:ℝ)..r, s ^ (p-1) * (r-s)^l

theorem betaIntegralStep (p r : ℝ) (hp : 0 < p) (hr : 0 ≤ r) (l : ℕ) :
    betaIntegral p r (l+1) = (l+1 : ℝ) * betaIntegral (p+1) r l / p := by
  have ib := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a := 0) (b := r)
    (u := fun s => (r-s)^(l+1)) (v := fun s => s ^ p)
    (u' := fun s => -(l+1 : ℝ)*(r-s)^l) (v' := fun s => p*s^(p-1))
    (by fun_prop) (Real.continuous_rpow_const hp.le).continuousOn
    (fun x _ => by
      convert ((hasDerivAt_id' x).const_sub r).pow (l+1) using 1
      simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
      ring)
    (fun x hx => by
      rw [min_eq_left hr, max_eq_right hr] at hx
      simpa using (hasDerivAt_id' x).rpow_const (p := p) (Or.inl hx.1.ne'))
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    ((intervalIntegrable_rpow' (by linarith : -1 < p-1)).const_mul p)
  simp only [sub_self, zero_pow (Nat.succ_ne_zero l), zero_mul, Real.zero_rpow hp.ne',
    mul_zero, sub_zero, zero_sub] at ib
  have left (s : ℝ) : (r-s)^(l+1)*(p*s^(p-1)) = p*(s^(p-1)*(r-s)^(l+1)) := by ring
  have right (s : ℝ) : -(l+1 : ℝ)*(r-s)^l*s^p = -(l+1 : ℝ)*(s^p*(r-s)^l) := by ring
  simp_rw [left, right, integral_const_mul] at ib
  unfold betaIntegral
  rw [add_sub_cancel_right, eq_div_iff hp.ne', mul_comm _ p, ib]
  ring

theorem betaIntegralProduct (p r : ℝ) (hp : 0 < p) (hr : 0 ≤ r) (l : ℕ) :
    betaIntegral p r l = l.factorial * r^(p+l) /
      (∏ v ∈ range (l+1), (p+v)) := by
  induction l generalizing p with
  | zero =>
    simp [betaIntegral, integral_rpow (Or.inl (show -1 < p-1 by linarith)),
      Real.zero_rpow hp.ne']
  | succ l ih =>
    rw [betaIntegralStep p r hp hr, prod_range_succ', ih (p+1) (by positivity),
      Nat.factorial_succ]
    push_cast
    simp_rw [show ∀ i : ℕ, p + (i + 1 : ℝ) = p+1+i by intro i; ring]
    simp only [div_eq_mul_inv, mul_inv_rev, add_zero]
    ring

theorem betaProduct (p : ℚ) (i l : ℕ) :
    (beta p i l : ℝ) = l.factorial /
      (∏ v ∈ range (l+1), ((p : ℝ)+i+v)) := by
  induction l with
  | zero => simp [beta]
  | succ l ih =>
    rw [beta, Nat.factorial_succ, prod_range_succ]
    push_cast
    rw [ih]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

theorem betaBochner (p : ℚ) (hp : 0 < p) (i l : ℕ) :
    (∫ s in (0:ℝ)..1, s^((p:ℝ)+i-1)*(1-s)^l) = beta p i l := by
  change betaIntegral ((p:ℝ)+i) 1 l = _
  rw [betaIntegralProduct _ _ (by positivity) zero_le_one, betaProduct, Real.one_rpow, mul_one]

theorem polynomialSlice (r : ℝ) (hr : 0 ≤ r) (b l : ℕ) :
    (∫ x in (0:ℝ)..r, x^b * (r-x)^l) =
      ((b.factorial:ℝ) * l.factorial / (b+l+1).factorial) * r^(b+l+1) := by
  have h := betaIntegralProduct ((b:ℝ)+1) r (by positivity) hr l
  have e : ((b+l+1).factorial:ℝ) = (b.factorial:ℝ) * ∏ v ∈ range (l+1), (b+1+(v:ℝ)) := by
    rw [Nat.add_assoc, ← Nat.factorial_mul_ascFactorial, Nat.ascFactorial_eq_prod_range]
    push_cast
    rfl
  unfold betaIntegral at h
  rw [add_sub_cancel_right, show (b:ℝ)+1+l = ((b+l+1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast] at h
  simp only [Real.rpow_natCast] at h
  rw [h, e]
  have hfac : (b.factorial:ℝ) ≠ 0 := by positivity
  field_simp

theorem simplexBochner (p : ℚ) (hp : 0 < p) (a b l : ℕ) :
    (∫ y in (0:ℝ)..1, ∫ x in (0:ℝ)..(1-y),
      y^((p:ℝ)+a-1) * (x^b * (1-y-x)^l)) =
      ((b.factorial:ℝ) * l.factorial / (b+l+1).factorial) * (beta p a (b+l+1) : ℝ) := by
  rw [← betaBochner p hp, ← integral_const_mul]
  apply integral_congr
  intro y hy
  rw [Set.uIcc_of_le zero_le_one] at hy
  dsimp only
  rw [integral_const_mul, polynomialSlice _ (sub_nonneg.mpr hy.2)]
  ring

/-- The rational moment recursion is the real marked-jump recursion
after integrating the relative jump size. -/
theorem momentBochner (p : ℚ) (hp : 0 < p) (j : ℕ) :
    (moment p (j+1) : ℝ) = (p:ℝ) * ∑ f ∈ range (j+1),
      j.choose f * (moment p f : ℝ) *
        (∫ s in (0:ℝ)..1, s^((p:ℝ)+(2*f:ℕ)-1) * (1-s)^(2*(j+1-f)-1)) := by
  rw [moment, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range, Rat.cast_mul,
    Rat.cast_sum]
  congr 1
  apply sum_congr rfl
  intro f hf
  have h : f ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hf)
  rw [dite_eq_left h, betaBochner p hp]
  push_cast
  rfl

end
end PoissonMaster
