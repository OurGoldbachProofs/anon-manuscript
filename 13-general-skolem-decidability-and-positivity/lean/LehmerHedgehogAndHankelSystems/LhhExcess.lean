module
public import LehmerHedgehogAndHankelSystems.LhhLifting

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace LehmerHedgehogAndHankelSystems

open Polynomial

lemma coeff_mod_prime {p : ℕ} (P : ℤ[X]) : (p : ℤ[X]) ∣ P ↔
    P.map (Int.castRingHom (ZMod p)) = 0 := by
  rw [← map_natCast C, C_dvd_iff_dvd_coeff]
  constructor
  · intro h
    ext n
    rw [coeff_map, coeff_zero, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact h n
  intro h n
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change (Int.castRingHom (ZMod p)) _ = 0
  rw [← coeff_map, h, coeff_zero]

lemma derivative_rigidity {p : ℕ} (hp : p.Prime) {F : (ZMod p)[X]} (hf : F.coeff 0 = 1)
    (h : F^(p-1) * derivative F = expand _ p (derivative F) * X^(p-1)) :
    derivative F = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have e := map_frobenius_expand p (derivative F)
  rw [ZMod.frobenius_zmod, map_id] at e
  rw [e, show derivative F ^ p = derivative F ^ (p-1) * derivative F by
    rw [← pow_succ, Nat.sub_add_cancel hp.one_le],
    mul_right_comm (derivative F ^ (p-1))] at h
  by_contra hd
  have eq := mul_right_cancel₀ hd h
  have hpos : p - 1 ≠ 0 := by have := hp.two_le; omega
  have h0 := congrArg (eval (0 : ZMod p)) eq
  rw [coeff_zero_eq_eval_zero] at hf
  simp [hf, zero_pow hpos] at h0

lemma excess_derivative {p : ℕ} (hp : p.Prime) {P : ℤ[X]} (h0 : P.coeff 0 = 1)
    (h : (p : ℤ[X])^2 ∣ P^p - expand ℤ p P) :
    derivative (P.map (Int.castRingHom (ZMod p))) = 0 := by
  obtain ⟨B,hB⟩ := h
  have e := congrArg derivative hB
  rw [LinearMap.map_sub, derivative_pow, derivative_expand, map_natCast, sq, mul_assoc _ _ B,
      derivative_natCast_mul, derivative_natCast_mul] at e
  have he : P^(p-1) * derivative P - expand ℤ p (derivative P) * X^(p-1) =
      (p : ℤ[X]) * derivative B := by
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero : (p : ℤ[X]) ≠ 0)
    linear_combination e
  apply derivative_rigidity hp (by rw [coeff_map, h0, map_one])
  have hm := (coeff_mod_prime _ (p := p)).mp (show (p : ℤ[X]) ∣ _ from ⟨_, he⟩)
  rw [Polynomial.map_sub, sub_eq_zero, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_mul, Polynomial.map_pow, map_X, map_expand, ← derivative_map] at hm
  exact hm

/-- Extra Frobenius precision classifies the entire polynomial modulo p².
The p-th root can be taken to be the contraction of P. -/
theorem excess_iff {p : ℕ} (hp : p.Prime) {P : ℤ[X]} (h0 : P.coeff 0 = 1) :
    (p : ℤ[X])^2 ∣ P^p - expand ℤ p P ↔
    (p : ℤ[X])^2 ∣ P - (contract p P)^p := by
  refine ⟨fun h => ?_, frobenius_excess hp⟩
  have : Fact p.Prime := ⟨hp⟩
  have he := expand_contract p (excess_derivative hp h0 h) hp.ne_zero
  have ht : (p : ℤ[X]) ∣ P - expand ℤ p (contract p P) := by
    rw [coeff_mod_prime, Polynomial.map_sub, map_expand, map_contract hp.ne_zero, he, sub_self]
  obtain ⟨A,hA⟩ := ht
  have hB := twice_divisible hp A (expand ℤ p (contract p P))
  rw [← hA, sub_add_cancel] at hB
  have hh := dvd_sub hB h
  rw [sub_sub_sub_cancel_left, ← _root_.map_pow, ← _root_.map_sub] at hh
  obtain ⟨B,hB'⟩ := hh
  refine ⟨contract p B, ?_⟩
  ext n
  rw [← coeff_expand_mul hp.pos, hB', ← map_natCast C, ← _root_.map_pow,
    coeff_C_mul, coeff_C_mul, coeff_contract hp.ne_zero]

#print axioms coeff_mod_prime
#print axioms derivative_rigidity
#print axioms excess_derivative
#print axioms excess_iff

end LehmerHedgehogAndHankelSystems

