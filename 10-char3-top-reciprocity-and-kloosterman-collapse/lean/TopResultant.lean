import Elimination

open Polynomial
noncomputable section
namespace Top3

local notation "R" => Polynomial (ZMod 3)

variable {A B C : R} {M : ℕ}

theorem squareUnit {x : ZMod 3} (hx : x ≠ 0) : x ^ 2 = 1 :=
  (show ∀ y : ZMod 3, y ≠ 0 → y ^ 2 = 1 by decide) x hx

/-- Equal degrees let us use the same padded resultant on both sides. -/
theorem equalResultants (ha : A.natDegree < M) (hb : B.natDegree ≤ M - 1)
    (hc : C.natDegree = M - 1) (hc0 : C ≠ 0) :
    resultant (K (A + X ^ M) B C) C = resultant (K (A - X ^ M) B C) C := by
  obtain ⟨hp, hn, _⟩ := topLocks ha hb hc hc0
  have he : K (A + X ^ M) B C = K (A - X ^ M) B C + C * -(X ^ M) := by
    rw [mul_comm C, add_comm (K _ _ _)]
    exact sub_eq_iff_eq_add.mp (gap A B C M)
  rw [resultant_comm, resultant_comm (K (A - X ^ M) B C) C, hp, hn, he,
    resultant_add_mul_right _ _ _ _ _ (by rw [natDegree_neg, natDegree_X_pow]; lia) le_rfl]

/-- Before monic normalization, the two factors are the same nonzero element of F₃. -/
theorem rawProduct (ha : A.natDegree < M) (hb : B.natDegree ≤ M - 1)
    (hc : C.natDegree = M - 1) (hc0 : C ≠ 0) (cop : IsCoprime B C) :
    resultant (K (A + X ^ M) B C) C * resultant (K (A - X ^ M) B C) C = 1 := by
  rw [equalResultants ha hb hc hc0, ← sq]
  apply squareUnit
  apply resultant_ne_zero
  rw [K, sub_eq_add_neg]
  exact cop.pow_left.neg_left.mul_add_left_left _

/-- F₃-valued quadratic character: 0, 1, -1 represent their own signs. -/
def chi (D f : R) : ZMod 3 :=
  resultant (Polynomial.C (D.leadingCoeff)⁻¹ * D) f

theorem chiFormula {D : R} (hd : D ≠ 0) (f : R) :
    chi D f = (D.leadingCoeff)⁻¹ ^ f.natDegree * resultant D f := by
  rw [chi, natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hd)), resultant_C_mul_left]

theorem topSign (ha : A.natDegree < M) (hb : B.natDegree ≤ M - 1)
    (hc : C.natDegree = M - 1) (hc0 : C ≠ 0) (cop : IsCoprime B C) :
    chi (K (A + X ^ M) B C) C * chi (K (A - X ^ M) B C) C = (-1) ^ (M - 1) := by
  obtain ⟨_, _, hp, hn⟩ := topLocks ha hb hc hc0
  have h := leadingCoeff_ne_zero.mpr hc0
  have kp := leadingCoeff_ne_zero.mp (hp ▸ h : (K (A + X ^ M) B C).leadingCoeff ≠ 0)
  have kn := leadingCoeff_ne_zero.mp (hn ▸ neg_ne_zero.mpr h :
    (K (A - X ^ M) B C).leadingCoeff ≠ 0)
  rw [chiFormula kp, chiFormula kn, mul_mul_mul_comm, rawProduct ha hb hc hc0 cop,
    mul_one, ← mul_pow, hp, hn, ← mul_inv, mul_neg, ← sq, squareUnit h, hc, inv_neg, inv_one]

end Top3
