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

/-- Squaring the inverse roots. The constant term is squared as well. -/
def graeffe (P : ℤ[X]) : ℤ[X] := contract 2 (P * P.comp (-X))

lemma twist_coeff (P : ℤ[X]) (n : ℕ) :
    (P.comp (-X)).coeff n = P.coeff n * (-1)^n := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, coeff_add, hp, hq, coeff_add, add_mul]
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp,
      neg_eq_neg_one_mul (X : ℤ[X]), ← C_1, ← map_neg, mul_pow, ← map_pow,
      ← mul_assoc, ← map_mul, C_mul_X_pow_eq_monomial, C_mul_X_pow_eq_monomial,
      coeff_monomial, coeff_monomial]
    by_cases h : i = n <;> simp [h]

lemma even_contract {P : ℤ[X]} (h : P.comp (-X) = P) :
    expand ℤ 2 (contract 2 P) = P := by
  ext n
  rw [coeff_expand (by decide : 0 < 2)]
  split
  · next hn => rw [coeff_contract (by decide : 2 ≠ 0), Nat.div_mul_cancel hn]
  · next hn =>
    have he := twist_coeff P n
    rw [h, (Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp hn)).neg_one_pow, mul_neg_one] at he
    omega

lemma graeffe_spec (P : ℤ[X]) : expand ℤ 2 (graeffe P) = P * P.comp (-X) := by
  apply even_contract
  rw [mul_comp, comp_assoc, neg_comp, X_comp, neg_neg, comp_X, mul_comm]

lemma graeffe_constant (P : ℤ[X]) : (graeffe P).coeff 0 = P.coeff 0 ^ 2 := by
  simp [graeffe, coeff_contract, twist_coeff, sq]

lemma graeffe_degree (P : ℤ[X]) : (graeffe P).natDegree ≤ P.natDegree := by
  have e := natDegree_expand 2 (graeffe P)
  rw [graeffe_spec] at e
  have h := natDegree_mul_le (p := P) (q := P.comp (-X))
  rw [natDegree_comp, natDegree_neg, natDegree_X] at h
  omega

lemma graeffe_mod_two (P : ℤ[X]) : (graeffe P).map (Int.castRingHom (ZMod 2)) =
    P.map (Int.castRingHom (ZMod 2)) := by
  apply (expand_injective (by decide : 0 < 2))
  rw [← map_expand, graeffe_spec, Polynomial.map_mul, map_comp, Polynomial.map_neg,
    map_X, show -(X : (ZMod 2)[X]) = X by
      rw [neg_eq_neg_one_mul, ← C_1, ← map_neg, show -(1 : ZMod 2) = 1 by decide, C_1, one_mul],
    comp_X, ← sq]
  have eq := map_frobenius_expand 2 (P.map (Int.castRingHom (ZMod 2)))
  rwa [ZMod.frobenius_zmod, map_id, eq_comm] at eq

lemma even_coeff_lift (P : ℤ[X]) : ∃ U : ℤ[X], graeffe P = P + 2 * U := by
  have hd : C (2 : ℤ) ∣ graeffe P - P := by
    rw [C_dvd_iff_dvd_coeff]
    intro n
    have e := congrArg (fun R : (ZMod 2)[X] => R.coeff n) (graeffe_mod_two P)
    simp only [coeff_map, Int.coe_castRingHom] at e
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd ((graeffe P - P).coeff n) 2).mp
        (by rw [coeff_sub, Int.cast_sub, sub_eq_zero]; exact e)
  obtain ⟨U, h⟩ := hd
  rw [map_ofNat] at h
  exact ⟨U, by linear_combination h⟩

lemma graeffe_lift (P U : ℤ[X]) : ∃ V : ℤ[X], graeffe (P + 2 * U) = graeffe P + 4 * V := by
  refine ⟨contract 2 (P * U.comp (-X)) + graeffe U, ?_⟩
  ext n
  unfold graeffe
  have he : (P * U.comp (-X)).coeff (n*2) = (U * P.comp (-X)).coeff (n*2) := by
    have e := twist_coeff (P * U.comp (-X)) (n*2)
    rw [mul_comp, comp_assoc, neg_comp, X_comp, neg_neg, comp_X,
      (even_iff_two_dvd.mpr (dvd_mul_left 2 n)).neg_one_pow, mul_one,
      mul_comm (P.comp (-X))] at e
    exact e.symm
  have eq : (P + 2*U) * (P + 2*U).comp (-X) =
      P * P.comp (-X) + C 2 * (P * U.comp (-X)) + C 2 * (U * P.comp (-X)) +
      C 4 * (U * U.comp (-X)) := by
    rw [add_comp, mul_comp, show (2 : ℤ[X]).comp (-X) = 2 by
      rw [← map_ofNat C 2, C_comp]]
    simp only [map_ofNat]
    ring
  rw [eq, show (4 : ℤ[X]) = C 4 by simp]
  simp only [coeff_add, coeff_C_mul, coeff_contract (by decide : 2 ≠ 0), he]
  ring

theorem arnold_smyth_four (P : ℤ[X]) :
    ∃ V : ℤ[X], graeffe (graeffe P) = graeffe P + 4 * V := by
  obtain ⟨U, hu⟩ := even_coeff_lift P
  simpa only [← hu] using graeffe_lift P U

#print axioms twist_coeff
#print axioms even_contract
#print axioms graeffe_spec
#print axioms graeffe_constant
#print axioms graeffe_degree
#print axioms graeffe_mod_two
#print axioms even_coeff_lift
#print axioms graeffe_lift
#print axioms arnold_smyth_four

end LehmerHedgehogAndHankelSystems

