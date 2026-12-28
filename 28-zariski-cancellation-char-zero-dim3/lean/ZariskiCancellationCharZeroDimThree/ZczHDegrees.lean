import ZariskiCancellationCharZeroDimThree.ZczHTangent
import ZariskiCancellationCharZeroDimThree.ZczLCylinderLift
import Mathlib.Algebra.Polynomial.Degree.Domain

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree.Asanuma

variable {k S : Type} [Field k] [CommRing S] [Algebra k S]

theorem horizontal_degree (D : Derivation k S S) (p : Polynomial S) :
    (horizontalLnd D p).natDegree ≤ p.natDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  change D (p.coeff i) = 0
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi, map_zero]

variable [CharP k 2]

theorem d_square (D : Derivation k S S) (a : S) : D (a ^ 2) = 0 := by
  rw [pow_two, D.leibniz, smul_eq_mul, ← two_mul, two_zero k S, zero_mul]

theorem d_rel (D : Derivation k S S) (a b c d : S)
    (h : a ^ 2 * b = c ^ 4 + d + d ^ 6) (hb : D b = 1) :
    D d = a ^ 2 ∧ D (c ^ 2 + d ^ 3) = d ^ 2 * a ^ 2 := by
  have hd := congrArg D h
  rw [D.leibniz, smul_eq_mul, smul_eq_mul, hb, mul_one, d_square, mul_zero, add_zero,
    map_add, map_add, show c ^ 4 = (c ^ 2) ^ 2 by ring,
    show d ^ 6 = (d ^ 3) ^ 2 by ring, d_square D (c ^ 2), d_square D (d ^ 3), zero_add,
    add_zero] at hd
  refine ⟨hd.symm, ?_⟩
  rw [map_add, d_square, zero_add, pow_succ d 2, D.leibniz, smul_eq_mul, smul_eq_mul,
    d_square, mul_zero, add_zero, hd]

theorem square_rel (a b c d : S) (h2 : (2 : S) = 0)
    (h : a ^ 2 * b = c ^ 4 + d + d ^ 6) : (c ^ 2 + d ^ 3) ^ 2 = a ^ 2 * b - d := by
  rw [h, add_sq, h2, zero_mul, zero_mul]
  ring

/-- A polynomial solution with the second coordinate fixed is constant
whenever the corresponding scalar has a tangent vector with value one. -/
theorem degree_collapse [IsDomain S] (D : Derivation k S S)
    (a : Polynomial S) (b : S) (c d : Polynomial S)
    (h : a ^ 2 * Polynomial.C b = c ^ 4 + d + d ^ 6) (hb : D b = 1)
    (ha : a ≠ 0) (hd : d ≠ 0) :
    a.natDegree = 0 ∧ c.natDegree = 0 ∧ d.natDegree = 0 := by
  obtain ⟨hd₁,hd₂⟩ := d_rel (horizontalLnd D) _ _ _ _ h
    (by rw [horizontalLnd_C, hb, map_one])
  have e₁ := horizontal_degree D d
  rw [hd₁, Polynomial.natDegree_pow] at e₁
  have e₂ := horizontal_degree D (c ^ 2 + d ^ 3)
  rw [hd₂, Polynomial.natDegree_mul (pow_ne_zero 2 hd) (pow_ne_zero 2 ha),
    Polynomial.natDegree_pow, Polynomial.natDegree_pow] at e₂
  have e₃ := Polynomial.natDegree_sub_le (a ^ 2 * Polynomial.C b) d
  rw [← square_rel a _ c d (two_zero k _) h, Polynomial.natDegree_pow] at e₃
  have e₄ := Polynomial.natDegree_mul_le (p := a ^ 2) (q := Polynomial.C b)
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_C] at e₄
  have e₅ := Polynomial.natDegree_sub_le (c ^ 2 + d ^ 3) (d ^ 3)
  rw [add_sub_cancel_right, Polynomial.natDegree_pow, Polynomial.natDegree_pow] at e₅
  omega

end ZariskiCancellationCharZeroDimThree.Asanuma
