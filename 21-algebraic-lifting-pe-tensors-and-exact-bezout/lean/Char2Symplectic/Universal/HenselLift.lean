import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace Char2Symplectic.Universal.Frequency
open PowerSeries
open MvPolynomial (aeval eval pderiv)
variable {ι K : Type} [Field K]

/-- Reduction of a polynomial value modulo the series variable. -/
theorem constant_aeval {x : ι → K} {y : ι → PowerSeries K}
    (hy : ∀ i, constantCoeff (y i) = x i) (p : MvPolynomial ι K) :
    constantCoeff (aeval y p) = eval x p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, hy]

/-- Coherent approximations can be combined by reading each coefficient once. -/
theorem series_completion (Y : ℕ → ι → PowerSeries K)
    (hY : ∀ n i, X ^ (n+1) ∣ Y (n+1) i - Y n i) :
    ∃ y : ι → PowerSeries K, ∀ n i, X ^ (n+1) ∣ y i - Y n i := by
  have stabilizes (i : ι) (k n : ℕ) (hkn : k ≤ n) :
      coeff k (Y n i) = coeff k (Y k i) := by
    induction n, hkn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      have h := X_pow_dvd_iff.mp (hY n i) k (Nat.lt_succ_of_le hn)
      rw [map_sub, sub_eq_zero] at h
      exact h.trans ih
  refine ⟨fun i => mk fun k => coeff k (Y k i), fun n i => X_pow_dvd_iff.mpr ?_⟩
  intro k hk
  rw [map_sub, coeff_mk, stabilizes i k n (Nat.le_of_lt_succ hk), sub_self]

variable [Fintype ι] [DecidableEq ι]

/-- The leading term of a change in the value is given by the gradient at the residue. -/
theorem series_increment {x : ι → K} {y z v : ι → PowerSeries K}
    (hy : ∀ i, constantCoeff (y i) = x i) {a : PowerSeries K} (ha : constantCoeff a = 0)
    (h : ∀ i, z i - y i = a * v i) (p : MvPolynomial ι K) :
    ∃ w, aeval z p - aeval y p = a * w ∧
      constantCoeff w = ∑ j, eval x (pderiv j p) * constantCoeff (v j) := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨0, by simp, by simp⟩
  | add p q hp hq =>
    obtain ⟨u, hu, cu⟩ := hp
    obtain ⟨w, hw, cw⟩ := hq
    refine ⟨u + w, ?_, ?_⟩
    · rw [map_add, map_add, mul_add, ← hu, ← hw]
      ring
    · simp only [map_add, cu, cw, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    obtain ⟨u, hu, cu⟩ := hp
    have hi := sub_eq_iff_eq_add.mp (h i)
    refine ⟨u * z i + aeval y p * v i, ?_, ?_⟩
    · rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
        sub_eq_iff_eq_add.mp hu, hi]
      ring
    · simp only [map_add, map_mul, cu, hi, ha, zero_mul, zero_add, hy, constant_aeval hy,
        MvPolynomial.pderiv_mul, MvPolynomial.eval_X, MvPolynomial.pderiv_X,
        add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      congr 1
      · exact Finset.sum_congr rfl fun j _ => by ring
      · simp [Pi.single_apply, apply_ite, ite_mul]

/-- Adding the perturbation leaves the first-order correction unchanged. -/
theorem residual_increment {x : ι → K} {y z v : ι → PowerSeries K}
    (hy : ∀ i, constantCoeff (y i) = x i) {a : PowerSeries K} (ha : constantCoeff a = 0)
    (h : ∀ i, z i - y i = a * v i) (p : MvPolynomial ι K) (D : ℕ) (i : ι) :
    ∃ w, aeval z p + X * z i ^ (D+1) - (aeval y p + X * y i ^ (D+1)) = a * w ∧
      constantCoeff w = ∑ j, eval x (pderiv j p) * constantCoeff (v j) := by
  obtain ⟨u, hu, cu⟩ := series_increment hy ha h p
  obtain ⟨b, hb⟩ := (dvd_trans (show a ∣ z i - y i from ⟨v i, h i⟩)
    (sub_dvd_pow_sub_pow _ _ (D+1)))
  refine ⟨u + X * b, ?_, by simp [cu]⟩
  rw [add_sub_add_comm, ← mul_sub, hu, hb]
  ring

/-- Solve the next coefficient simultaneously using the Jacobian at the initial point. -/
theorem hensel_step (f : ι → MvPolynomial ι K) (D : ℕ) (x : ι → K)
    (hj : (Matrix.of fun i j => eval x (pderiv j (f i))).det ≠ 0)
    (n : ℕ) (y : ι → PowerSeries K)
    (hy : ∀ i, constantCoeff (y i) = x i)
    (hr : ∀ i, X ^ (n+1) ∣ aeval y (f i) + X * y i ^ (D+1)) :
    ∃ z : ι → PowerSeries K, (∀ i, constantCoeff (z i) = x i) ∧
      (∀ i, X ^ (n+1+1) ∣ aeval z (f i) + X * z i ^ (D+1)) ∧
      ∀ i, X ^ (n+1) ∣ z i - y i := by
  choose b hb using hr
  let J := Matrix.of fun i j => eval x (pderiv j (f i))
  let rhs := fun i => -constantCoeff (b i)
  let δ := J⁻¹.mulVec rhs
  have solve : J.mulVec δ = rhs := by
    rw [show δ = J⁻¹.mulVec rhs from rfl, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv J (isUnit_iff_ne_zero.mpr hj), Matrix.one_mulVec]
  let z := fun i => y i + X ^ (n+1) * C (δ i)
  have diff (i : ι) : z i - y i = X ^ (n+1) * C (δ i) := add_sub_cancel_left _ _
  refine ⟨z, fun i => by simp [z, hy], ?_, fun i => ⟨_, diff i⟩⟩
  intro i
  obtain ⟨w, hw, cw⟩ := residual_increment (v := fun j => C (δ j)) hy
    (by simp : constantCoeff ((X : PowerSeries K) ^ (n+1)) = 0) diff (f i) D i
  have cw' : constantCoeff w = -constantCoeff (b i) := by
    simp only [constantCoeff_C] at cw
    exact cw.trans (congrFun solve i)
  rw [sub_eq_iff_eq_add.mp hw, hb, ← mul_add, pow_succ _ (n+1)]
  exact mul_dvd_mul_left _ (X_dvd_iff.mpr (by rw [map_add, cw', neg_add_cancel]))

/-- Every simple common zero lifts to a formal solution of the perturbed system.
No assumption is needed on the characteristic or the exponent of the perturbation. -/
theorem henselLift (f : ι → MvPolynomial ι K) (D : ℕ) (x : ι → K)
    (hz : ∀ i, eval x (f i) = 0)
    (hj : (Matrix.of fun i j => eval x (pderiv j (f i))).det ≠ 0) :
    ∃ y : ι → PowerSeries K, (∀ i, constantCoeff (y i) = x i) ∧
      ∀ i, aeval y (f i) + X * y i ^ (D+1) = 0 := by
  let Approx := fun n : ℕ => { y : ι → PowerSeries K //
    (∀ i, constantCoeff (y i) = x i) ∧ ∀ i, X ^ (n+1) ∣ aeval y (f i) + X * y i ^ (D+1) }
  have h0 (i : ι) : constantCoeff (C (x i)) = x i := constantCoeff_C _
  let start : Approx 0 := ⟨fun i => C (x i), h0, fun i => by
    rw [pow_one, X_dvd_iff, map_add, constant_aeval (y := fun j => C (x j)) h0, hz]
    simp⟩
  have step (n : ℕ) (y : Approx n) :
      ∃ z : Approx (n+1), ∀ i, X ^ (n+1) ∣ z.val i - y.val i := by
    obtain ⟨z, hc, hr, hd⟩ := hensel_step f D x hj n y.val y.property.1 y.property.2
    exact ⟨⟨z, hc, hr⟩, hd⟩
  let Y : ∀ n, Approx n := Nat.rec (motive := Approx) start fun n y => (step n y).choose
  obtain ⟨y, hy⟩ := series_completion (fun n => (Y n).val)
    (fun n => (step n (Y n)).choose_spec)
  refine ⟨y, ?_, ?_⟩
  · intro i
    have h := X_pow_dvd_iff.mp (hy 0 i) 0 (Nat.lt_succ_self 0)
    rw [coeff_zero_eq_constantCoeff_apply, map_sub, (Y 0).property.1, sub_eq_zero] at h
    exact h
  · intro i
    apply PowerSeries.ext
    intro n
    choose v hv using hy n
    obtain ⟨w, hw, _⟩ := residual_increment (v := v) (Y n).property.1
      (by simp : constantCoeff ((X : PowerSeries K) ^ (n+1)) = 0) hv (f i) D i
    rw [map_zero]
    apply X_pow_dvd_iff.mp _ n (Nat.lt_succ_self n)
    rw [sub_eq_iff_eq_add.mp hw]
    exact dvd_add (dvd_mul_right _ w) ((Y n).property.2 i)

#print axioms henselLift
end Char2Symplectic.Universal.Frequency
