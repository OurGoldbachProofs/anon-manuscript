import TopResultant

open Polynomial
noncomputable section
namespace Top3

local notation "R" => Polynomial (ZMod 3)
variable {D f g : R}

/-- Padding compensates for every degree drop, including a zero argument. -/
theorem chiPad (hd : D ≠ 0) {n : ℕ} (hn : f.natDegree ≤ n) :
    chi D f = D.leadingCoeff⁻¹ ^ n * resultant D f D.natDegree n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [chiFormula hd, resultant_add_right_deg _ _ _ _ k le_rfl, coeff_natDegree, pow_add,
    mul_assoc, ← mul_assoc (D.leadingCoeff⁻¹ ^ k), ← mul_pow,
    inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hd), one_pow, one_mul]

theorem chiMul (hd : D ≠ 0) (f g : R) : chi D (f * g) = chi D f * chi D g := by
  rw [chiPad hd natDegree_mul_le, resultant_mul_right _ _ _ _ le_rfl,
    chiFormula hd, chiFormula hd, pow_add, mul_mul_mul_comm]

theorem chiCongr (hd : D ≠ 0) (h : D ∣ f - g) : chi D f = chi D g := by
  obtain ⟨p, hp⟩ := h
  have he : f = g + D * p := by rw [← hp]; ring
  let n := f.natDegree + g.natDegree + (p.natDegree + D.natDegree)
  have hf : f.natDegree ≤ n := by unfold n; lia
  have hg : g.natDegree ≤ n := by unfold n; lia
  have hp' : p.natDegree + D.natDegree ≤ n := by unfold n; lia
  rw [chiPad hd hf, chiPad hd hg]
  exact congrArg (D.leadingCoeff⁻¹ ^ n * ·)
    ((congrArg (fun x => resultant D x D.natDegree n) he).trans
      (resultant_add_mul_right D g p _ _ hp' le_rfl))

/-- The two Sylvester transposition signs cancel. The remaining sign comes
from the opposite leading coefficients in the two monic normalizations. -/
theorem pairedFlip (hd : D ≠ 0) (hf : f ≠ 0) (hg : g ≠ 0)
    (he : f.natDegree = g.natDegree) (hl : g.leadingCoeff = -f.leadingCoeff) :
    (-1) ^ D.natDegree * chi D (f * g) = chi f D * chi g D := by
  have h1 : D.leadingCoeff⁻¹ ^ g.natDegree * D.leadingCoeff⁻¹ ^ g.natDegree = 1 := by
    rw [← sq, ← pow_mul, mul_comm, pow_mul,
      squareUnit (inv_ne_zero (leadingCoeff_ne_zero.mpr hd)), one_pow]
  have h2 : f.leadingCoeff⁻¹ ^ D.natDegree * g.leadingCoeff⁻¹ ^ D.natDegree =
      (-1) ^ D.natDegree := by
    rw [← mul_pow, hl, ← mul_inv, mul_neg, ← sq, squareUnit (leadingCoeff_ne_zero.mpr hf),
      inv_neg, inv_one]
  rw [chiMul hd, chiFormula hd, chiFormula hd, chiFormula hf, chiFormula hg,
    mul_mul_mul_comm (f.leadingCoeff⁻¹ ^ _), h2, mul_mul_mul_comm (D.leadingCoeff⁻¹ ^ _),
    resultant_comm D f, resultant_comm D g, he, h1, one_mul, mul_mul_mul_comm,
    ← sq, ← pow_mul, mul_comm (D.natDegree * g.natDegree) 2, pow_mul, neg_one_sq, one_pow,
    one_mul]

variable {A B C : R} {M : ℕ}

/-- Character-level elimination of β, without any nonvanishing hypothesis on K. -/
theorem betaForm (hd : P B C ≠ 0) (cop : IsCoprime B C) (β : R)
    (h : P B C ∣ C * β - B ^ 2) (A : R) (M : ℕ) :
    chi (P B C) ((A - β) ^ 2 - X ^ (2 * M)) =
      chi (P B C) (K (A + X ^ M) B C * K (A - X ^ M) B C) := by
  have hp : IsCoprime (P B C) C := by
    rw [show P B C = C * (-X * C ^ 2) + B ^ 3 by unfold P; ring]
    exact cop.pow_left.mul_add_left_left _
  have hu : chi (P B C) C ≠ 0 := by
    rw [chiFormula hd]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (leadingCoeff_ne_zero.mpr hd)))
      (resultant_ne_zero _ _ hp)
  rw [← chiCongr hd (eliminate A B C M β h), chiMul hd, sq C, chiMul hd, ← sq,
    squareUnit hu, one_mul]

/-- Top-edge quadratic reciprocity, including the outer sign. -/
theorem signedV (ha : A.natDegree < M) (hb : B.natDegree ≤ M - 1)
    (hc : C.natDegree = M - 1) (hc0 : C ≠ 0) (cop : IsCoprime B C) :
    (-1) ^ (M + (P B C).natDegree) *
      chi (P B C) (K (A + X ^ M) B C * K (A - X ^ M) B C) =
      -(chi (K (A + X ^ M) B C) (V (A + X ^ M) B C) *
        chi (K (A - X ^ M) B C) (V (A - X ^ M) B C)) := by
  obtain ⟨dp, dn, lp, ln⟩ := topLocks ha hb hc hc0
  have hd : P B C ≠ 0 := by
    have deg := topDegree (by lia) hb hc hc0
    intro h
    rw [h, natDegree_zero] at deg
    lia
  have h := leadingCoeff_ne_zero.mpr hc0
  have kp := leadingCoeff_ne_zero.mp (lp ▸ h : (K (A + X ^ M) B C).leadingCoeff ≠ 0)
  have kn := leadingCoeff_ne_zero.mp (ln ▸ neg_ne_zero.mpr h :
    (K (A - X ^ M) B C).leadingCoeff ≠ 0)
  have hs : (-1 : ZMod 3) ^ M * (-1) ^ (M - 1) = -1 := by
    rw [← pow_add, show M + (M - 1) = 2 * (M - 1) + 1 by lia, pow_succ, pow_mul,
      neg_one_sq, one_pow, one_mul]
  rw [pow_add, mul_assoc, pairedFlip hd kp kn (dp.trans dn.symm) (by rw [lp, ln]),
    chiCongr kp (vCongruence B C _), chiCongr kn (vCongruence B C _),
    chiMul kp, chiMul kn, mul_mul_mul_comm, topSign ha hb hc hc0 cop, ← mul_assoc, hs, neg_one_mul]

end Top3
