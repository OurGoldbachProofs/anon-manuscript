import Collapse

open Polynomial
noncomputable section
namespace Slot
variable {R : Type*} [CommRing R] {n : ℕ} (a b c : R[X])

theorem factorK [IsDomain R] (ha : a.natDegree = n+1) (hb : b.natDegree = n)
    (hc : c.natDegree = n) (nb : b ≠ 0) (hk : (K a 1 b c).natDegree = 2*n+1) :
    resultant (K a 1 b c) c = c.leadingCoeff * resultant c b ^ 2 := by
  have he : K a 1 b c = C (-1) * b^2 + c*a := by simp [K]; ring
  have hp : (b^2).natDegree = 2*n := by rw [natDegree_pow, hb]
  have hh := resultant_pow_right c b c.natDegree 2 le_rfl
    (pow_ne_zero _ (leadingCoeff_ne_zero.mpr nb))
  rw [hp] at hh
  rw [resultant_comm, hk, he, resultant_add_mul_right _ _ _ _ _ (by lia) le_rfl,
    resultant_C_mul_right, resultant_add_right_deg _ _ _ _ 1 hp.le, hh, pow_one]
  change _ = c.coeff c.natDegree * _
  rw [pow_mul, pow_add, pow_mul, show (-1 : R)^2 = 1 by ring, one_pow, one_mul,
    pow_one, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp

theorem factorP [IsDomain R] (hb : b.natDegree = n) (hc : c.natDegree = n) (nb : b ≠ 0)
    (hp : (P b c).natDegree = 3*n+1) :
    resultant c (P b c) = c.leadingCoeff * resultant c b ^ 3 := by
  have he : P b c = b^3 + c * (-X * c^2) := by unfold P; ring
  have hd : (-X * c^2).natDegree ≤ 1+2*n := by
    apply natDegree_mul_le.trans
    simp [natDegree_pow, hc]
  have h3 : (b^3).natDegree = 3*n := by rw [natDegree_pow, hb]
  have hh := resultant_pow_right c b c.natDegree 3 le_rfl
    (pow_ne_zero _ (leadingCoeff_ne_zero.mpr nb))
  rw [h3] at hh
  rw [hp, he, resultant_add_mul_right _ _ _ _ _ (by lia) le_rfl,
    resultant_add_right_deg _ _ _ _ 1 h3.le, hh, pow_one]
  rfl

theorem factorV (hb : b.natDegree = n) (hc : c.natDegree = n)
    (hk : (K a 1 b c).natDegree = 2*n+1) (hv : (V a 1 b c).natDegree = 2*n+1)
    (hp : (P b c).natDegree = 3*n+1) :
    resultant (K a 1 b c) c * resultant (K a 1 b c) (V a 1 b c) =
      resultant (K a 1 b c) (P b c) := by
  have he : c * V a 1 b c = P b c + K a 1 b c * b := by
    linear_combination syzygy a 1 b c
  rw [← resultant_mul_right _ _ _ _ le_rfl, he,
    resultant_add_mul_right _ _ _ _ _ (by lia) le_rfl, show c.natDegree +
      (V a 1 b c).natDegree = (P b c).natDegree by lia]

variable [IsDomain R] [CharP R 3]

theorem factorForm (hdc : (D b c).natDegree = 3*n+1)
    (hc : c.natDegree = n) (hk : (K a 1 b c).natDegree = 2*n+1)
    (hf : (form a b c).natDegree = 3*n+3) :
    resultant c (P b c) * resultant (form a b c) (D b c) =
      resultant (K a 1 b c) (P b c) := by
  have he := completion a 1 b c
  simp only [one_mul, show lift3 (1 : R[X]) = 1 by simp [lift3], sq (D b c)] at he
  have hd (w : R[X]) : (lift3 w).natDegree = w.natDegree * 3 := by simp [lift3, natDegree_comp]
  rw [← exactCollapse c, ← exactCollapse (K a 1 b c), ← resultant_mul_left _ _ _ _ le_rfl,
    he, resultant_add_mul_left _ _ _ _ _ (by rw [hd]; lia) le_rfl,
    show (lift3 c).natDegree + (form a b c).natDegree = (lift3 (K a 1 b c)).natDegree by
      rw [hd, hd]; lia]

/-- Here a includes the leading monomial and M = n + 1. -/
theorem symmetric (ha : a.natDegree = n+1) (hb : b.natDegree = n)
    (hc : c.natDegree = n) (nb : b ≠ 0) (nc : c ≠ 0) (cop : IsCoprime c b)
    (hv : (V a 1 b c).natDegree = 2*n+1)
    (hf : (form a b c).natDegree = 3*n+3) (hm : (form a b c).Monic) :
    resultant (K a 1 b c) (V a 1 b c) =
      resultant c b * ((-1)^((3*n+3)*(3*n+2)/2) * (form a b c).discr) := by
  have na : a ≠ 0 := by intro h; simp [h] at ha
  have hk : (K a 1 b c).natDegree = 2*n+1 := by
    rw [K, one_mul, natDegree_sub_eq_left_of_natDegree_lt, natDegree_mul na nc]; lia
    rw [natDegree_mul na nc, natDegree_pow]; lia
  have hp : (P b c).natDegree = 3*n+1 := by
    rw [P, natDegree_sub_eq_right_of_natDegree_lt, natDegree_X_mul (pow_ne_zero 3 nc),
      natDegree_pow]; lia
    rw [natDegree_X_mul (pow_ne_zero 3 nc), natDegree_pow, natDegree_pow]; lia
  have hd : (D b c).natDegree = 3*n+1 := by
    rw [← hp, ← twistD, twist, natDegree_map_eq_of_injective (frobenius_inj R 3)]
  have h := factorV a b c hb hc hk hv hp
  rw [factorK a b c ha hb hc nb hk, ← factorForm a b c hd hc hk hf,
    factorP b c hb hc nb hp] at h
  have hh := resultant_deriv (f := form a b c) (natDegree_pos_iff_degree_pos.mp (by lia))
  rw [derivativeForm, hm.leadingCoeff, mul_one,
    show (form a b c).natDegree - 1 = (D b c).natDegree + 1 by lia,
    resultant_add_right_deg _ _ _ _ _ le_rfl, hm.coeff_natDegree, one_pow, one_mul,
    hf, hd, show 3*n+1+1 = 3*n+2 by lia] at hh
  rw [hf, hd, hh] at h
  apply mul_left_cancel₀ (mul_ne_zero (leadingCoeff_ne_zero.mpr nc)
    (pow_ne_zero 2 (resultant_ne_zero c b cop)))
  rw [h]
  ring

theorem symmetricNegative (ha : a.natDegree = n+1) (hb : b.natDegree = n)
    (hc : c.natDegree = n) (nb : b ≠ 0) (nc : c ≠ 0) (cop : IsCoprime c b)
    (hv : (V a 1 b c).natDegree = 2*n+1)
    (hf : (form a b c).natDegree = 3*n+3) (hm : (form a b c).Monic)
    (hs : Odd ((3*n+3)*(3*n+2)/2)) :
    resultant (K a 1 b c) (V a 1 b c) = -resultant c b * (form a b c).discr := by
  rw [symmetric a b c ha hb hc nb nc cop hv hf hm, hs.neg_one_pow]
  ring

end Slot
