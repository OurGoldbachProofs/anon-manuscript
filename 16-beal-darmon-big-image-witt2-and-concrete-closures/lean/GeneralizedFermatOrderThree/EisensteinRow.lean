import GeneralizedFermatOrderThree.MovingCoefficients
import GeneralizedFermatOrderThree.LossEnvelopes

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GeneralizedFermatOrderThree

/-- Squared largest modulus before removing a common factor above three. -/
def normPeak (x y n : ℕ) :=
  if x^3+y^3=n then (x+y)^2 else x^2+x*y+y^2

noncomputable def markHeight (x y n : ℕ) : ℝ :=
  (L (normPeak x y n) - (if 3 ∣ n then L 3 else 0))/2

/-- Local X test on the largest of the three primitive Eisenstein factors.
The small-place and archimedean allowance is 1.522 bits. -/
def EisensteinRow : Prop :=
  ∀ x y n : ℕ, Primitive (x^3) (y^3) n →
    10729/100000*markHeight x y n <
      markHeight x y n/12 + 1522/1000*L 2 + L (thin 4 n)/8

def ternaryCost (l : ℚ) : ℚ := 5*l/18 - min 0 ((1-2*l)/9)

/-- Residual depths one half and three halves above three after division by rho. -/
theorem ramifiedHalfOrders :
    ternaryCost (11/8) = 83/144 ∧
    gx/2 + (2*ternaryCost (4/3) + ternaryCost 1 + ternaryCost (4/3)-1/6)/4 ≤
      83/144 ∧
    83/144 ≤ 65/144 + 2/8 ∧
    ternaryCost (9/8) = 65/144 ∧
    3*gx/2 + 7/36 - 1/16 ≤ 65/144 := by decide +kernel

theorem unramifiedBinaryOrders :
    ∀ j : Fin 5, xMeasured 1 j ≤ 7/24 + 3/8 * deficit j ∧
      xOther 1 j ≤ 7/24 + 3/8 * deficit j := by decide +kernel

theorem threeBits : L 3 ≤ 1585/1000*L 2 := by
  have aux := logNatMono (a:=3^1000) (b:=2^1585) (by decide +kernel) (by decide +kernel)
  rw [logNatPow,logNatPow] at aux
  norm_num only [Nat.cast_ofNat] at aux
  linarith

theorem normPeakBound {x y n : ℕ} (h : Primitive (x^3) (y^3) n) :
    peak (x^3) (y^3) n ^ 2 ≤ normPeak x y n ^ 3 := by
  unfold normPeak peak
  split
  next e =>
    have xy : x^3+y^3 ≤ (x+y)^3 := by
      rw [show (x+y)^3=x^3+y^3+3*x^2*y+3*x*y^2 by ring]
      omega
    rw [max_eq_right (by omega : y^3 ≤ n),max_eq_right (by omega : x^3 ≤ n),
      ← pow_mul, show 2*3 = 3*2 by decide, pow_mul]
    exact Nat.pow_le_pow_left (by omega) _
  next ne =>
    have h₁ := Nat.pow_le_pow_left (show x^2 ≤ x^2+x*y+y^2 by omega) 3
    have h₂ := Nat.pow_le_pow_left (show y^2 ≤ x^2+x*y+y^2 by omega) 3
    rw [← pow_mul, show 2*3 = 3*2 by decide, pow_mul] at h₁ h₂
    rcases h.triangle with e | e | e
    · exact (ne e).elim
    · rw [max_eq_left (by omega : n ≤ y^3),max_eq_right (by omega : x^3 ≤ y^3)]
      exact h₂
    · rw [max_eq_left (show max (y^3) n ≤ x^3 by omega)]
      exact h₁

theorem cubePairBound (E : EisensteinRow) {x y n : ℕ}
    (h : Primitive (x^3) (y^3) n) :
    L (peak (x^3) (y^3) n) < 193*L 2 + 112500/7187*L (thin 4 n) := by
  have pp : 0 < peak (x^3) (y^3) n := h.posA.trans_le (le_max_left _ _)
  have aux := logNatMono (pow_pos pp 2) (normPeakBound h)
  rw [logNatPow, logNatPow] at aux
  norm_num only [Nat.cast_ofNat] at aux
  have corr : (if 3 ∣ n then L 3 else 0) ≤ 1585/1000*L 2 := by
    split
    · exact threeBits
    · linarith [logNatNonneg (a:=2) (by decide)]
  have row := E x y n h
  unfold markHeight at row
  linarith only [row,aux,corr,logNatNonneg (a:=2) (by decide)]

theorem sparseCube {d u z e : ℕ} (hd : d ≠ 0) (hu : u ≠ 0) (hz : z ≠ 0)
    (he : 4 ≤ e) : thin 4 ((d*u^2)^3*z^e) ∣ d := by
  have hn := mul_ne_zero hd (pow_ne_zero 2 hu)
  have aux : ∀ p ∈ thinPrimes 4 ((d*u^2)^3*z^e),
      p ∈ d.primeFactors ∧ ((d*u^2)^3*z^e).factorization p = 3 := by
    intro p hp
    obtain ⟨mem, eq⟩ := lowOrder _ _ _ _ _ (pow_ne_zero 3 hn) hz he hp
    have small := (Finset.mem_filter.mp hp).2
    obtain ⟨pr,dv,ne⟩ := Nat.mem_primeFactors.mp mem
    have pos := pr.factorization_pos_of_dvd ne dv
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,orderShift _ _ _ _ hd hu] at eq pos
    exact ⟨pr.mem_primeFactors (Nat.dvd_of_factorization_pos (by omega)) hd,by omega⟩
  apply dvd_trans _ (Nat.prod_primeFactors_dvd d)
  unfold thin
  refine dvd_trans ?_ (Finset.prod_dvd_prod_of_subset (thinPrimes 4 ((d*u^2)^3*z^e))
    d.primeFactors (fun p => p) (fun p hp => (aux p hp).1))
  apply Finset.prod_dvd_prod_of_dvd
  intro p hp
  rw [(aux p hp).2]
  simp

#print axioms ramifiedHalfOrders
#print axioms unramifiedBinaryOrders
#print axioms threeBits
#print axioms normPeakBound
#print axioms cubePairBound
#print axioms sparseCube

end GeneralizedFermatOrderThree
