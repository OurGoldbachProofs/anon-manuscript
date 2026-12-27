module
public import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace LehmerHedgehogAndHankelSystems

open Polynomial

/-- At the roots of P we have U^p = p² V. The common auxiliary
polynomial T is a lift of U^p with a correction divisible by p U. -/
def LiftAt (P T : ℤ[X]) (p : ℕ) : Prop :=
  ∃ U V W : ℤ[X], T = U^p + p*U*W ∧
    ∀ z : ℂ, aeval z P = 0 → aeval z U ^ p = (p : ℂ)^2 * aeval z V

lemma twice_divisible {p : ℕ} (hp : p.Prime) {R : Type*} [CommRing R] (A B : R) :
    (p : R)^2 ∣ (↑p * A + B)^p - B^p := by
  apply hp.dvd_add_pow_sub_pow_of_dvd
  · rw [mul_pow]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ hp.two_le) _
  rw [← mul_assoc, ← sq]
  exact dvd_mul_right _ _

lemma lifted_power {P T : ℤ[X]} {p : ℕ} (hp : p.Prime) (h : LiftAt P T p) :
    ∃ B : ℤ[X], ∀ z : ℂ, aeval z P = 0 →
      aeval z T ^ p = (p : ℂ)^(p+2) * aeval z B := by
  obtain ⟨U,V,W,rfl,he⟩ := h
  obtain ⟨A,ha⟩ := twice_divisible hp V (U*W)
  refine ⟨A + V * W^p, ?_⟩
  intro z hz
  have e := congrArg (aeval z) ha
  simp only [_root_.map_sub, _root_.map_add, _root_.map_mul, _root_.map_pow,
    _root_.map_natCast, mul_pow (aeval z U), he z hz] at e
  simp only [_root_.map_add, _root_.map_mul, _root_.map_pow, _root_.map_natCast, he z hz]
  rw [show (p : ℂ)^2 * aeval z V + ↑p * aeval z U * aeval z W =
    ↑p * (↑p * aeval z V + aeval z U * aeval z W) by ring, mul_pow, pow_add]
  linear_combination (p : ℂ)^p * e

lemma binomial_correction {p : ℕ} (hp : p.Prime) (U : ℤ[X]) :
    ∃ W : ℤ[X], (U-1)^p - (-1)^p = U^p + p*U*W := by
  let D : ℤ[X] := (X-1)^p - (-1)^p - X^p
  have h : (p : ℤ[X]) ∣ D := by
    rw [← map_natCast C]
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    let φ := Int.castRingHom (ZMod p)
    have : Fact p.Prime := ⟨hp⟩
    have hD : D.map φ = 0 := by
      simp only [D, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_neg, map_X]
      rw [sub_eq_add_neg X, add_pow_char, add_sub_cancel_right, sub_self]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    change φ (D.coeff i) = 0
    rw [← coeff_map, hD, coeff_zero]
  obtain ⟨A,ha⟩ := h
  have hx : X ∣ A := by
    have e := congrArg (eval (0 : ℤ)) ha
    simp [D, zero_pow hp.ne_zero, hp.ne_zero] at e
    rwa [X_dvd_iff, coeff_zero_eq_eval_zero]
  obtain ⟨B,rfl⟩ := hx
  refine ⟨B.comp U, ?_⟩
  have e := congrArg (fun Q : ℤ[X] => Q.comp U) ha
  simp only [D, sub_comp, pow_comp, neg_comp, one_comp, X_comp, mul_comp, natCast_comp] at e
  linear_combination e

/-- A single local congruence at p² produces a lift on the binomial of
degree p m. This includes the different sign at p = 2. -/
theorem binomial_lift {p : ℕ} (hp : p.Prime) (m : ℕ) (R : ℤ[X]) :
    LiftAt ((X^m+1)^p + (p : ℤ[X])^2 * R) (X^(m*p) - (-1)^p) p := by
  obtain ⟨W,hW⟩ := binomial_correction hp (X^m+1)
  refine ⟨X^m+1,-R,W,?_,?_⟩
  · rw [pow_mul]
    rwa [add_sub_cancel_right] at hW
  intro z hz
  rw [_root_.map_add, _root_.map_pow, _root_.map_mul, _root_.map_pow, _root_.map_natCast] at hz
  rw [_root_.map_neg, mul_neg]
  exact eq_neg_of_add_eq_zero_left hz

/-- This stronger congruence genuinely implies Frobenius modulo p². -/
theorem frobenius_excess {p : ℕ} (hp : p.Prime) {P Q : ℤ[X]} (h : (p : ℤ[X])^2 ∣ P - Q^p) :
    (p : ℤ[X])^2 ∣ P^p - expand ℤ p P := by
  have hu : (p : ℤ[X]) ∣ Q^p - expand ℤ p Q := by
    rw [← map_natCast C, C_dvd_iff_dvd_coeff]
    intro i
    let φ := Int.castRingHom (ZMod p)
    have : Fact p.Prime := ⟨hp⟩
    have e := map_frobenius_expand p (Q.map φ)
    rw [ZMod.frobenius_zmod, map_id] at e
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    change φ _ = 0
    rw [← coeff_map, Polynomial.map_sub, Polynomial.map_pow, map_expand, e, sub_self, coeff_zero]
  have hv : (p : ℤ[X])^2 ∣ expand ℤ p P - (expand ℤ p Q)^p := by
    simpa only [_root_.map_pow, _root_.map_natCast, _root_.map_sub] using
      _root_.map_dvd (expand ℤ p) h
  have hw : (p : ℤ[X]) ∣ P - expand ℤ p Q := by
    rw [← sub_add_sub_cancel P (Q^p) (expand ℤ p Q)]
    exact dvd_add ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans h) hu
  obtain ⟨A,ha⟩ := hw
  have he := twice_divisible hp A (expand ℤ p Q)
  rw [← ha, sub_add_cancel] at he
  simpa only [sub_sub_sub_cancel_right] using dvd_sub he hv

#print axioms twice_divisible
#print axioms lifted_power
#print axioms binomial_correction
#print axioms binomial_lift
#print axioms frobenius_excess

end LehmerHedgehogAndHankelSystems

