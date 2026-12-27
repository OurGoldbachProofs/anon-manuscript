module
public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
namespace LehmerHedgehogAndHankelSystems

open PowerSeries

noncomputable section

/-- Formal exponential composed with a series whose constant term is zero. -/
def formalExponential (U : PowerSeries ℚ) : PowerSeries ℚ := subst U (exp ℚ)

lemma formalExponential_normalized {U : PowerSeries ℚ} (hu : constantCoeff U = 0) :
    constantCoeff (formalExponential U) = 1 := by
  exact (constantCoeff_subst_of_constantCoeff_zero hu (exp ℚ)).trans (by simp)

lemma formalExponential_derivative {U : PowerSeries ℚ} (hu : constantCoeff U = 0) :
    d⁄dX (formalExponential U) = formalExponential U * d⁄dX U := by
  unfold formalExponential
  rw [derivative_subst (HasSubst.of_constantCoeff_zero' hu), derivative_exp]

lemma formalExponential_cancel {U A : PowerSeries ℚ} (hu : constantCoeff U = 0)
    (ha : constantCoeff A = 1) (hd : d⁄dX A = A * d⁄dX U) :
    A * formalExponential (-U) = 1 := by
  have h : constantCoeff (-U) = 0 := by simp [hu]
  apply derivative.ext
  · rw [Derivation.leibniz, derivative_one, hd, formalExponential_derivative h,
      map_neg, smul_eq_mul, smul_eq_mul]
    ring
  · rw [map_mul, ha, formalExponential_normalized h, map_one, one_mul]

theorem formalExponential_add {U V : PowerSeries ℚ}
    (hu : constantCoeff U = 0) (hv : constantCoeff V = 0) :
    formalExponential (U + V) = formalExponential U * formalExponential V := by
  have h : constantCoeff (U + V) = 0 := by simp [hu, hv]
  have hn : formalExponential (-(U + V)) ≠ 0 := by
    exact (isUnit_iff_constantCoeff.mpr (by
      rw [formalExponential_normalized (by simp [hu,hv])]
      exact isUnit_one)).ne_zero
  apply mul_right_cancel₀ hn
  rw [formalExponential_cancel h (formalExponential_normalized h) (formalExponential_derivative h)]
  symm
  apply formalExponential_cancel h
  · rw [map_mul, formalExponential_normalized hu, formalExponential_normalized hv, one_mul]
  · rw [Derivation.leibniz, formalExponential_derivative hu, formalExponential_derivative hv,
      map_add, smul_eq_mul, smul_eq_mul]
    ring

lemma formalExponential_mul_nat {U : PowerSeries ℚ} (hu : constantCoeff U = 0) (k : ℕ) :
    formalExponential ((k : PowerSeries ℚ) * U) = formalExponential U ^ k := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, zero_mul, pow_zero]
    apply derivative.ext
    · rw [formalExponential_derivative (map_zero _), map_zero, mul_zero, derivative_one]
    · rw [formalExponential_normalized (map_zero _), map_one]
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, formalExponential_add (by simp [hu]) hu,
      ih, pow_succ]

variable (p : ℕ)

open scoped Classical in
/-- The logarithm with coefficients 1/n at n = p^j for j ≥ 0, zero elsewhere. -/
def artinHasseLog : PowerSeries ℚ :=
  PowerSeries.mk fun n => if ∃ j : ℕ, p ^ j = n then (n : ℚ)⁻¹ else 0

def artinHasse : PowerSeries ℚ := formalExponential (artinHasseLog p)

lemma artinHasseLog_zero : constantCoeff (artinHasseLog p) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, artinHasseLog, coeff_mk]
  simp

lemma artinHasse_one : constantCoeff (artinHasse p) = 1 :=
  formalExponential_normalized (artinHasseLog_zero p)

variable [hp : Fact p.Prime]

lemma artinHasseLog_mul (m : ℕ) :
    p * coeff (p * m) (artinHasseLog p) = coeff m (artinHasseLog p) := by
  have hp' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have he : (∃ j : ℕ, p ^ j = p * m) ↔ ∃ j : ℕ, p ^ j = m := by
    constructor
    · rintro ⟨_|j, hj⟩
      · exact (hp.out.not_dvd_one ⟨m, (pow_zero p).symm.trans hj⟩).elim
      · rw [pow_succ'] at hj
        exact ⟨j, mul_left_cancel₀ hp.out.ne_zero hj⟩
    · rintro ⟨j, rfl⟩
      exact ⟨j+1, pow_succ' _ _⟩
  rw [artinHasseLog, coeff_mk, coeff_mk]
  by_cases h : ∃ j : ℕ, p ^ j = m
  · rw [ite_eq_left (he.mpr h), ite_eq_left h, Nat.cast_mul, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ hp', one_mul]
  · rw [ite_eq_right (mt he.mp h), ite_eq_right h, mul_zero]

theorem artinHasseLog_functional :
    (p : PowerSeries ℚ) * artinHasseLog p = expand p hp.out.ne_zero (artinHasseLog p) + (p : PowerSeries ℚ) * X := by
  ext n
  rw [coeff_natCast_mul, map_add, coeff_natCast_mul, coeff_X]
  by_cases h : p ∣ n
  · obtain ⟨m, rfl⟩ := h
    have hn : p * m ≠ 1 := fun he => hp.out.not_dvd_one ⟨m, he.symm⟩
    rw [coeff_expand_mul, ite_eq_right hn, mul_zero, add_zero, artinHasseLog_mul]
  rw [coeff_expand_of_not_dvd p _ _ h, zero_add, artinHasseLog, coeff_mk]
  by_cases hn : n = 1
  · subst n
    simp
  have hb : ¬∃ j : ℕ, p ^ j = n := by
    rintro ⟨_|j, hj⟩
    · exact hn (hj.symm.trans (pow_zero p))
    · exact h ⟨p ^ j, hj.symm.trans (pow_succ' p j)⟩
  rw [ite_eq_right hn, ite_eq_right hb]

/-- This identity takes place in the rational power series ring. -/
theorem artinHasse_functional :
    artinHasse p ^ p = expand p hp.out.ne_zero (artinHasse p) * rescale (p : ℚ) (exp ℚ) := by
  have h := artinHasseLog_zero p
  rw [artinHasse, ← formalExponential_mul_nat h, artinHasseLog_functional,
    formalExponential_add (by simp [h]) (by simp), rescale_eq_subst,
    Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  exact congrArg (· * formalExponential ((p : PowerSeries ℚ) * X)) (expand_subst p hp.out.ne_zero
    (HasSubst.of_constantCoeff_zero' h) (exp ℚ)).symm

#print axioms formalExponential_normalized
#print axioms formalExponential_derivative
#print axioms formalExponential_cancel
#print axioms formalExponential_add
#print axioms formalExponential_mul_nat
#print axioms artinHasseLog_zero
#print axioms artinHasse_one
#print axioms artinHasseLog_mul
#print axioms artinHasseLog_functional
#print axioms artinHasse_functional

end
end LehmerHedgehogAndHankelSystems

