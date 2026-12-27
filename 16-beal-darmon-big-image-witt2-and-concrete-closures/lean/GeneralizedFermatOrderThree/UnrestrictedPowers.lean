import GeneralizedFermatOrderThree.EisensteinRow
import Mathlib.NumberTheory.FLT.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GeneralizedFermatOrderThree

theorem highThird (I : Comparisons) (E : EisensteinRow) {x y p q n : ℕ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hp : 3 ≤ p) (hq : 3 ≤ q)
    (h : Primitive (x^p) (y^q) n) :
    L (peak (x^p) (y^q) n) < 193*L 2 + 112500/7187*L (thin 4 n) := by
  have ht₂ := logNatNonneg (a:=2) (by decide)
  have hn := logNatNonneg (thinPos 4 n)
  have one : L 1 = 0 := by simp [L]
  by_cases b : 4 ≤ q
  · have aux := mixedSlope I h
    unfold mass at aux
    rw [unitCoefficient _ _ _ hx hp, unitCoefficient _ _ _ hy b, one] at aux
    linarith only [ht₂, hn, aux]
  by_cases a : 4 ≤ p
  · have aux := mixedSlope I (relabelB h)
    unfold mass at aux
    rw [unitCoefficient _ _ _ hy hq, unitCoefficient _ _ _ hx a, one,
      show peak (y^q) (x^p) n = peak (x^p) (y^q) n by unfold peak; omega] at aux
    linarith only [ht₂, hn, aux]
  have p3 : p=3 := by omega
  have q3 : q=3 := by omega
  subst p q
  exact cubePairBound E h

theorem arbitraryThirdCoefficient (I : Comparisons) (E : EisensteinRow)
    {x y z c p q r : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hc : c ≠ 0)
    (hp : 3 ≤ p) (hq : 3 ≤ q) (hr : 4 ≤ r)
    (h : Primitive (x^p) (y^q) (c*z^r)) :
    peak (x^p) (y^q) (c*z^r) ^ 7187 < (2^193)^7187 * rad c^337500 := by
  have aux := highThird I E hx hy hp hq h
  have hl := logBudget (thinDivides _ _ _ _ hc hz hr)
  apply polyOfLog (radPos _) 193 337500 7187 (by decide)
  norm_num only [Nat.cast_ofNat]
  linarith only [aux,hl]

theorem highThirdUnit (I : Comparisons) (E : EisensteinRow) {x y z p q r : ℕ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hp : 3 ≤ p) (hq : 3 ≤ q)
    (hr : 4 ≤ r) (h : Primitive (x^p) (y^q) (z^r)) :
    L (peak (x^p) (y^q) (z^r)) < 193*L 2 := by
  have aux := highThird I E hx hy hp hq h
  rw [unitCoefficient 4 _ _ hz hr, show L 1 = 0 by simp [L]] at aux
  linarith only [aux]

theorem allSignatureBound (I : Comparisons) (E : EisensteinRow)
    (F3 : FermatLastTheoremFor 3)
    {d u x y z p q r : ℕ} (hd : d ≠ 0) (hu : u ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hp : 3 ≤ p) (hq : 3 ≤ q) (hr : 3 ≤ r)
    (h : Primitive (x^p) (y^q) ((d*u^2)^3*z^r)) :
    L (peak (x^p) (y^q) ((d*u^2)^3*z^r)) < 193*L 2 + 112500/7187*L d := by
  have hd₀ := Nat.pos_of_ne_zero hd
  have du := mul_ne_zero hd (pow_ne_zero 2 hu)
  by_cases high : 4 ≤ r
  · have aux := highThird I E hx hy hp hq h
    have budget := logNatMono (thinPos 4 _) (Nat.le_of_dvd hd₀ (sparseCube hd hu hz high))
    linarith only [aux,budget]
  have r3 : r = 3 := by omega
  subst r
  rw [← mul_pow] at h ⊢
  have nz := mul_ne_zero du hz
  have Ld := logNatNonneg hd₀
  by_cases a : 4 ≤ p
  · have aux := highThirdUnit I E nz hy hx (by decide) hq a (relabelC h)
    rw [show peak ((d*u^2*z)^3) (y^q) (x^p) = peak (x^p) (y^q) ((d*u^2*z)^3)
        by unfold peak; omega] at aux
    linarith only [aux,Ld]
  by_cases b : 4 ≤ q
  · have aux := highThirdUnit I E nz hx hy (by decide) hp b (relabelC (relabelB h))
    rw [show peak ((d*u^2*z)^3) (x^p) (y^q) = peak (x^p) (y^q) ((d*u^2*z)^3)
        by unfold peak; omega] at aux
    linarith only [aux,Ld]
  have p3 : p=3 := by omega
  have q3 : q=3 := by omega
  subst p q
  rcases h.triangle with eq | eq | eq
  · exact (F3 x y _ hx hy nz eq).elim
  · exact (F3 x _ y hx nz hy eq).elim
  · exact (F3 y _ x hy nz hx eq).elim

/-- No congruence or divisibility condition on any exponent. -/
theorem allSignatureExclusion (I : Comparisons) (E : EisensteinRow)
    (F3 : FermatLastTheoremFor 3) {d u x y z p q r : ℕ}
    (hd : d ≠ 0) (hu : 2^33*d^3 ≤ u)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hp : 3 ≤ p) (hq : 3 ≤ q) (hr : 3 ≤ r) :
    ¬ Primitive (x^p) (y^q) ((d*u^2)^3*z^r) := by
  intro h
  have pd := Nat.pos_of_ne_zero hd
  have pp := Nat.mul_pos (by decide : 0 < 2^33) (pow_pos pd 3)
  have pu := pp.trans_le hu
  have aux := allSignatureBound I E F3 hd pu.ne' hx hy hz hp hq hr h
  have low := logNatMono pp hu
  rw [logNatMul (by decide : 0 < 2^33) (pow_pos pd 3),logNatPow,logNatPow] at low
  have pt := pow_pos (Nat.mul_pos pd (pow_pos pu 2)) 3
  have le : (d*u^2)^3 ≤ peak (x^p) (y^q) ((d*u^2)^3*z^r) :=
    (Nat.le_mul_of_pos_right _ (pow_pos (Nat.pos_of_ne_zero hz) _)).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  have big := logNatMono pt le
  rw [logNatPow,logNatMul pd (pow_pos pu 2),logNatPow] at big
  norm_num only [Nat.cast_ofNat] at low big
  linarith only [low,big,aux,logNatNonneg pd,logNatNonneg (a:=2) (by decide)]

#print axioms highThird
#print axioms arbitraryThirdCoefficient
#print axioms highThirdUnit
#print axioms allSignatureBound
#print axioms allSignatureExclusion

end GeneralizedFermatOrderThree
