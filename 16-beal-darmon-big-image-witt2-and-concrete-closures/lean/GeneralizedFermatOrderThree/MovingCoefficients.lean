import GeneralizedFermatOrderThree.RadicalBounds

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GeneralizedFermatOrderThree

/-- Factors of arbitrary size on the same slot may overlap d. -/
theorem movingSupport {d u x k e : ℕ} (hd : d ≠ 0) (hu : u ≠ 0) (hx : x ≠ 0)
    (he : k ≤ e) : thin k (d*u^k*x^e) ∣ rad d^3 := by
  have hdu := mul_ne_zero hd (pow_ne_zero k hu)
  have sub : thinPrimes k (d*u^k*x^e) ⊆ d.primeFactors := by
    intro p hp
    obtain ⟨h, eq⟩ := lowOrder (d*u^k) x e p k hdu hx he hp
    have low := (Finset.mem_filter.mp hp).2
    obtain ⟨pr,dv,ne⟩ := Nat.mem_primeFactors.mp h
    have pos := pr.factorization_pos_of_dvd ne dv
    have ord := orderShift d u k p hd hu
    apply pr.mem_primeFactors _ hd
    apply Nat.dvd_of_factorization_pos
    by_cases zero : u.factorization p = 0
    · rw [zero, mul_zero] at ord
      omega
    · have := Nat.le_mul_of_pos_right k (Nat.pos_of_ne_zero zero)
      omega
  unfold thin rad
  rw [← Finset.prod_pow]
  refine dvd_trans ?_ (Finset.prod_dvd_prod_of_subset _ _ (fun p => p^3) sub)
  apply Finset.prod_dvd_prod_of_dvd
  intro p hp
  obtain ⟨pr,div,ne⟩ := Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1
  have pos := pr.factorization_pos_of_dvd ne div
  exact pow_dvd_pow _ (by omega)

theorem singleDefect (I : Comparisons) {d u v w x y z p q r : ℕ}
    (hd : d ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hp : 3 ≤ p) (hq : 4 ≤ q) (hr : 4 ≤ r)
    (h : Primitive (d*u^3*x^p) (v^4*y^q) (w^4*z^r)) :
    d*u^3 < 2^65 * rad d^41 := by
  have bound := mixedSlope I h
  unfold mass at bound
  rw [powerCoefficient 4 v y q hv hy hq, powerCoefficient 4 w z r hw hz hr,
    show L 1 = 0 by simp [L]] at bound
  have thinBound := logBudget (movingSupport hd hu hx hp)
  have pos : 0 < d*u^3 := Nat.mul_pos (Nat.pos_of_ne_zero hd)
    (pow_pos (Nat.pos_of_ne_zero hu) _)
  have lower : d*u^3 ≤ peak (d*u^3*x^p) (v^4*y^q) (w^4*z^r) :=
    (Nat.le_mul_of_pos_right _ (pow_pos (Nat.pos_of_ne_zero hx) _)).trans (le_max_left _ _)
  by_contra! bad
  have high := logNatMono (Nat.mul_pos (pow_pos (by decide : 0 < 2) 65)
    (pow_pos (radPos d) 41)) bad
  rw [logNatMul (pow_pos (by decide : 0 < 2) 65) (pow_pos (radPos d) 41),
    logNatPow,logNatPow] at high
  norm_num only [Nat.cast_ofNat] at high
  linarith only [bound, thinBound, high, logNatMono pos lower, logNatNonneg (radPos d)]

theorem doubledCubic (I : Comparisons) {u v w x y z p q r : ℕ}
    (hu : 2^35 ≤ u) (hv : v ≠ 0) (hw : w ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hp : 3 ≤ p) (hq : 4 ≤ q) (hr : 4 ≤ r) :
    ¬ Primitive (2*u^3*x^p) (v^4*y^q) (w^4*z^r) := by
  intro h
  have ht := singleDefect I (by decide : 2 ≠ 0) (by omega) hv hw hx hy hz hp hq hr h
  have aux : rad 2 ≤ 2 := Nat.le_of_dvd (by decide) (Nat.prod_primeFactors_dvd 2)
  have hi := Nat.mul_le_mul_left (2^65) (Nat.pow_le_pow_left aux 41)
  have low := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hu 3)
  exact (not_lt_of_ge (show 2^65*rad 2^41 ≤ 2*u^3 from
    hi.trans (le_trans (by decide : 2^65*2^41 ≤ 2*(2^35)^3) low))) ht

theorem unitHighCheck (I : Comparisons) {x y z p q r : ℕ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hp : 4 ≤ p) (hq : 4 ≤ q) (hr : 4 ≤ r)
    (h : Primitive (x^p) (y^q) (z^r)) :
    peak (x^p) (y^q) (z^r) < 2^36 := by
  have bound := highAny I h
  unfold mass at bound
  rw [unitCoefficient 4 x p hx hp,unitCoefficient 4 y q hy hq,unitCoefficient 4 z r hz hr,
    show L 1 = 0 by simp [L]] at bound
  by_contra! bad
  have high := logNatMono (by decide : 0 < 2^36) bad
  rw [logNatPow] at high
  norm_num only [Nat.cast_ofNat] at high
  linarith only [bound,high]

#print axioms movingSupport
#print axioms singleDefect
#print axioms doubledCubic
#print axioms unitHighCheck

end GeneralizedFermatOrderThree
