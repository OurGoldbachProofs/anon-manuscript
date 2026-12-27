module
public import LehmerHedgehogAndHankelSystems.LhhUniform
public import LehmerHedgehogAndHankelSystems.LhhEnvelope

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace LehmerHedgehogAndHankelSystems

open Polynomial

lemma eval_integral {z : ℂ} (hz : IsIntegral ℤ z) (R : ℤ[X]) : IsIntegral ℤ (aeval z R) := by
  induction R using Polynomial.induction_on' with
  | add p q hp hq => rw [_root_.map_add]; exact hp.add hq
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial, _root_.map_mul, aeval_X_pow, aeval_C]
    exact (isIntegral_algebraMap (A := ℂ) (R := ℤ) (x := a)).mul (hz.pow _)

lemma no_integral_third {z : ℂ} (hz : IsIntegral ℤ z) (he : 3*z = 1) : False := by
  have he' : (algebraMap ℚ ℂ) (1/3 : ℚ) = z := by
    norm_num
    linear_combination -he / 3
  rw [← he', isIntegral_algebraMap_iff] at hz
  obtain ⟨n,h⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hz
  change (n : ℚ) = 1/3 at h
  have e : 3*n = (1 : ℤ) := by
    exact_mod_cast (show 3 * (n : ℚ) = 1 by rw [h]; norm_num)
  omega

lemma cubic_nonvanishing {y r : ℂ} (hr : IsIntegral ℤ r)
    (he : (y+1)^3 + 9*r = 0) (hn : y+1 ≠ 0) :
    y-1 ≠ 0 ∧ y^3+1 ≠ 0 := by
  constructor
  · intro h
    rw [sub_eq_zero.mp h] at he
    have hu : IsIntegral ℤ (1 : ℂ) := isIntegral_one
    exact no_integral_third ((hu.add hr).mul ((hu.add hu).add hu)) (by linear_combination he)
  intro h
  have hq : (y+1)^2 = 3*y := by
    apply mul_left_cancel₀ hn
    linear_combination h
  have e : (3*y)^3 = (-9*r)^2 := by
    rw [← hq, ← pow_mul, show 2*3 = 3*2 by decide, pow_mul, eq_neg_of_add_eq_zero_left he]
    ring
  exact no_integral_third (hr.pow 2).neg (by linear_combination e / 27 - h)

def cubeAux (m : ℕ) : ℤ[X] := ((X^m+1)^4 * (X^m-1) * (X^(m*3)+1)^9)^6

lemma cube_aux_value (m : ℕ) (z : ℂ) : aeval z (cubeAux m) = envelope (z^m)^6 := by
  simp only [cubeAux, envelope, _root_.map_mul, _root_.map_add, _root_.map_sub,
    _root_.map_pow, map_one, aeval_X, pow_mul]

lemma cube_aux_bound (m : ℕ) (z : ℂ) :
    ‖aeval z (cubeAux m)‖ ≤ 1200000^3 * (max 1 ‖z‖)^(m*192) := by
  have h := envelope_global (z^m)
  have hu : max 1 ‖z^m‖ ≤ max 1 ‖z‖ ^ m := by
    rw [norm_pow]
    exact max_le (one_le_pow₀ (le_max_left _ _))
      (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _)
  have e := h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by positivity) hu 64) (by norm_num))
  have he := pow_le_pow_left₀ (by positivity) e 3
  rw [cube_aux_value, norm_pow]
  rwa [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at he

lemma cube_aux_lift {m : ℕ} {P R : ℤ[X]} (he : P = (X^m+1)^3 + 9*R) :
    ∃ B : ℤ[X], ∀ z : ℂ, aeval z P = 0 → aeval z (cubeAux m) = 3^106 * aeval z B := by
  have hl : LiftAt P (X^(m*3)+1) 3 := by
    have h := binomial_lift (by decide : Nat.Prime 3) m R
    norm_num at h
    rwa [he]
  obtain ⟨V,hv⟩ := lifted_power (by decide : Nat.Prime 3) hl
  refine ⟨(-R)^8 * (X^m-1)^6 * V^18, ?_⟩
  intro z hz
  have he' : (aeval z (X^m+1 : ℤ[X]))^3 = 3^2 * aeval z (-R) := by
    rw [he, _root_.map_add, _root_.map_pow, _root_.map_mul, map_ofNat] at hz
    rw [_root_.map_neg]
    linear_combination hz
  have hv' : aeval z (X^(m*3)+1 : ℤ[X]) ^ 3 = 3^5 * aeval z V := by
    simpa using hv z hz
  simp only [cubeAux, _root_.map_pow, _root_.map_mul, mul_pow]
  rw [← pow_mul, ← pow_mul (aeval z (X^(m*3)+1 : ℤ[X])),
    show 4*6 = 3*8 by decide, show 9*6 = 3*18 by decide, pow_mul, pow_mul _ 3 18, he', hv']
  ring

#print axioms eval_integral
#print axioms no_integral_third
#print axioms cubic_nonvanishing
#print axioms cube_aux_value
#print axioms cube_aux_bound
#print axioms cube_aux_lift

end LehmerHedgehogAndHankelSystems

