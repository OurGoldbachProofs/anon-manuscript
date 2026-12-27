import GeneralizedFermatOrderThree.UnrestrictedPowers
import GeneralizedFermatOrderThree.CharacterObstruction
import GeneralizedFermatOrderThree.SlopeCertificates
import GeneralizedFermatOrderThree.FourierTransfer
import GeneralizedFermatOrderThree.CubicOrbit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GeneralizedFermatOrderThree

theorem doubledCubeExclusion (I : Comparisons) {x y z u p q r : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hc : Nat.Coprime x y)
    (hu : 2^35 ≤ u) (hp : 4 ≤ p) (hq : 4 ≤ q) (hr : 3 ≤ r) :
    x^p+y^q ≠ 2*u^3*z^r := by
  intro eq
  have aux : Nat.Coprime (x^p) (y^q) := Nat.Coprime.pow p q hc
  apply doubledCubic I hu (v:=1) (w:=1) one_ne_zero one_ne_zero hz.ne' hx.ne' hy.ne' hr hp hq
  rw [one_pow, one_mul, one_mul, ← eq]
  refine ⟨Nat.add_pos_left (pow_pos hx _) _, pow_pos hx _, pow_pos hy _,
    .inr (.inr rfl), Nat.coprime_self_add_left.mpr aux.symm,
    Nat.coprime_add_self_left.mpr aux, aux⟩

/-- The same comparison excludes any high power of a nonzero coefficient
once the multiplicity defect is supported on a smaller factor. -/
theorem movingExclusion (I : Comparisons) {d u v w x y z p q r : ℕ}
    (hd : d ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hp : 3 ≤ p) (hq : 4 ≤ q) (hr : 4 ≤ r)
    (hsize : 2^65*rad d^41 ≤ d*u^3) :
    ¬ Primitive (d*u^3*x^p) (v^4*y^q) (w^4*z^r) := by
  intro h
  exact (not_lt_of_ge hsize) (singleDefect I hd hu hv hw hx hy hz hp hq hr h)

/-- The generic height estimate, with its original exceptional threshold retained. -/
theorem hyperbolicAlternative (H R N T : ℝ) (abc : H ≤ max T (43/42*N))
    (radical : N ≤ R + 11/12*H) :
    H ≤ max T (516/31*R) := by
  rcases le_max_iff.mp abc with h | h
  · exact le_max_of_le_left h
  · exact le_max_of_le_right (by linarith)

theorem antiTransferAtFive :
    125*40^5+7^4 = 158024721*3^4 ∧ Nat.Coprime (125*40^5) (7^4) ∧
    (125*40^5 : ℕ).factorization 5 = 8 ∧ (125 : ℕ).factorization 5 = 3 := by
  have hp : Nat.Prime 5 := by decide
  have h125 : (125 : ℕ).factorization 5 = 3 := Nat.factorization_pow_self (n:=3) hp
  have h40 : (40 : ℕ).factorization 5 = 1 := by
    rw [show (40:ℕ) = 5^1*8 by decide, Nat.factorization_mul (by decide) (by decide),
      Finsupp.add_apply, Nat.factorization_pow_self hp,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 8)]
  rw [orderShift _ _ _ _ (by decide) (by decide),h125,h40]
  decide

theorem allThreeAndAbove (I : Comparisons) (E : EisensteinRow)
    (F3 : FermatLastTheoremFor 3) {d u x y z p q r : ℕ}
    (hd : d ≠ 0) (hu : 2^33*d^3 ≤ u)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hc : Nat.Coprime x y)
    (hp : 3 ≤ p) (hq : 3 ≤ q) (hr : 3 ≤ r) :
    x^p+y^q ≠ (d*u^2)^3*z^r := by
  intro eq
  have aux : Nat.Coprime (x^p) (y^q) := Nat.Coprime.pow p q hc
  apply allSignatureExclusion I E F3 hd hu hx.ne' hy.ne' hz.ne' hp hq hr
  rw [← eq]
  exact ⟨pow_pos hx _,pow_pos hy _,Nat.add_pos_left (pow_pos hx _) _,
    .inl rfl,aux,Nat.coprime_self_add_right.mpr aux,Nat.coprime_add_self_right.mpr aux.symm⟩

#print axioms doubledCubeExclusion
#print axioms movingExclusion
#print axioms hyperbolicAlternative
#print axioms antiTransferAtFive
#print axioms allThreeAndAbove

end GeneralizedFermatOrderThree
