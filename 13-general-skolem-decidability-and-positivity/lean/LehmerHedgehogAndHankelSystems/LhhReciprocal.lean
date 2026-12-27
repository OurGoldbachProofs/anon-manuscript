module
public import LehmerHedgehogAndHankelSystems.LhhCubicMeasure

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace LehmerHedgehogAndHankelSystems

open Polynomial

lemma order_two_at_three (n : ℕ) :
    orderOf (2 : ZMod (3^(n+1))) = 3^n * 2 := by
  have e := ZMod.orderOf_one_add_prime (by decide : Nat.Prime 3) (by decide) n
  have e' : (2 : ZMod (3^(n+1)))^2 = 1 + (↑(3 : ℕ) : ZMod (3^(n+1))) := by ring
  rw [← e'] at e
  have hd : 2 ∣ orderOf (2 : ZMod (3^(n+1))) := by
    let φ := ZMod.castHom (dvd_pow_self 3 (Nat.succ_ne_zero n)) (ZMod 3)
    have h := orderOf_map_dvd φ.toMonoidHom 2
    have ho : orderOf (2 : ZMod 3) = 2 := orderOf_eq_prime (by decide) (by decide)
    change orderOf (φ 2) ∣ _ at h
    rwa [map_ofNat, ho] at h
  rw [orderOf_pow_of_dvd (by decide : 2 ≠ 0) hd] at e
  rw [← e, Nat.div_mul_cancel hd]

lemma binary_cyclotomic_three (n : ℕ) :
    Irreducible (cyclotomic (3^(n+1)) (ZMod 2)) := by
  have h : ¬2 ∣ 3^(n+1) :=
    Nat.prime_two.coprime_iff_not_dvd.mp ((by decide : Nat.Coprime 2 3).pow_right _)
  apply ZMod.irreducible_of_dvd_cyclotomic_of_natDegree h (dvd_refl _)
  rw [natDegree_cyclotomic, Nat.totient_prime_pow_succ (by decide : Nat.Prime 3), ← orderOf_units,
    ZMod.coe_unitOfCoprime, Nat.cast_ofNat, order_two_at_three]

/-- Free symmetric edge coefficients. -/
def liftFamily (t : ℕ) (b : ℤ) : ℤ[X] :=
  X^(6*t) + 1 + C 12 * (X^(2*t) + X^(4*t)) + C 9 * X^(3*t) +
  C (18*b) * (X^1 + X^(6*t-1))

def liftTail (t : ℕ) (b : ℤ) : ℤ[X] :=
  X^(2*t) + X^(4*t) + X^(3*t) + C (2*b) * (X^1 + X^(6*t-1))

lemma liftFamily_form (t : ℕ) (b : ℤ) :
    liftFamily t b = (X^(2*t)+1)^3 + 9 * liftTail t b := by
  unfold liftFamily liftTail
  simp only [Nat.mul_comm _ t, pow_mul, _root_.map_mul, map_ofNat]
  ring

lemma liftTail_degree {t : ℕ} (ht : 0 < t) (b : ℤ) :
    (liftTail t b).natDegree < 2*t*3 := by
  have eh := natDegree_C_mul_le (2*b) (X^1 + X^(6*t-1))
  unfold liftTail
  refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ (lt_of_le_of_lt eh ?_))
  · refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt
      (lt_of_le_of_lt (natDegree_add_le _ _) ?_) ?_) <;>
      simp only [natDegree_X_pow] <;> omega
  · apply lt_of_le_of_lt (natDegree_add_le _ _)
    simp only [natDegree_X_pow]
    omega

lemma liftFamily_data {t : ℕ} (ht : 0 < t) (b : ℤ) :
    (liftFamily t b).Monic ∧ (liftFamily t b).natDegree = 6*t := by
  have h := family_degree (by omega : 0 < 2*t) (liftTail_degree ht b)
  norm_num at h
  rw [liftFamily_form, show 6*t = 2*t*3 by omega]
  exact h

lemma liftFamily_symmetry {t : ℕ} (ht : 0 < t) (b : ℤ) :
    (liftFamily t b).reverse = liftFamily t b := by
  rw [reverse, (liftFamily_data ht b).2]
  simp only [liftFamily, reflect_add, reflect_C_mul, reflect_monomial, reflect_one,
    revAt_le (by omega : 6*t ≤ 6*t), revAt_le (by omega : 2*t ≤ 6*t),
    revAt_le (by omega : 4*t ≤ 6*t), revAt_le (by omega : 3*t ≤ 6*t),
    revAt_le (by omega : 1 ≤ 6*t), revAt_le (by omega : 6*t-1 ≤ 6*t)]
  rw [Nat.sub_self, pow_zero, show 6*t-2*t=4*t by omega, show 6*t-4*t=2*t by omega,
    show 6*t-3*t=3*t by omega, show 6*t-(6*t-1)=1 by omega]
  ring

lemma liftFamily_binary (k : ℕ) (b : ℤ) :
    (liftFamily (3^k) b).map (Int.castRingHom (ZMod 2)) = cyclotomic (3^(k+1+1)) (ZMod 2) := by
  rw [cyclotomic_prime_pow_eq_geom_sum (by decide : Nat.Prime 3)]
  simp only [liftFamily, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X,
    Polynomial.map_one, map_C, Int.coe_castRingHom, Int.cast_mul,
    show ((12 : ℤ) : ZMod 2) = 0 by decide, show ((9 : ℤ) : ZMod 2) = 1 by decide,
    show ((18 : ℤ) : ZMod 2) = 0 by decide, C_1, C_0, zero_mul, add_zero, one_mul,
    Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add]
  rw [← pow_mul, pow_succ (3 : ℕ) k, show 3^k*3*2=6*3^k by omega, Nat.mul_comm (3^k) 3]
  ring

theorem liftFamily_irreducible (k : ℕ) (b : ℤ) : Irreducible (liftFamily (3^k) b) := by
  apply Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) _
    (liftFamily_data (by positivity) b).1
  rw [liftFamily_binary]
  exact binary_cyclotomic_three _

#print axioms order_two_at_three
#print axioms binary_cyclotomic_three
#print axioms liftFamily_form
#print axioms liftTail_degree
#print axioms liftFamily_data
#print axioms liftFamily_symmetry
#print axioms liftFamily_binary
#print axioms liftFamily_irreducible

end LehmerHedgehogAndHankelSystems

