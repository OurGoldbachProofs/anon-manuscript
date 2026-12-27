import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GeneralizedFermatOrderThree

/-- Threshold three ignores order three on the one distinguished term.
Threshold four retains every low order. -/
def thinPrimes (k n : ℕ) := n.primeFactors.filter (fun p => n.factorization p < k)

def thin (k n : ℕ) := ∏ p ∈ thinPrimes k n, p ^ (4 - n.factorization p)

def rad (n : ℕ) := ∏ p ∈ n.primeFactors, p

theorem orderShift (a x e p : ℕ) (ha : a ≠ 0) (hx : x ≠ 0) :
    (a*x^e).factorization p = a.factorization p + e*x.factorization p := by
  rw [Nat.factorization_mul ha (pow_ne_zero e hx), Nat.factorization_pow]
  simp

theorem orderAbsorb (p n x e : ℕ) :
    p^n*x^e = p^(n%e)*(p^(n/e)*x)^e := by
  rw [mul_pow, ← mul_assoc, ← pow_mul, ← pow_add, Nat.mul_comm (n/e),
    Nat.mod_add_div]

theorem lowOrder (a x e p k : ℕ) (ha : a ≠ 0) (hx : x ≠ 0) (he : k ≤ e)
    (hp : p ∈ thinPrimes k (a*x^e)) :
    p ∈ a.primeFactors ∧ (a*x^e).factorization p = a.factorization p := by
  obtain ⟨h,lt⟩ := Finset.mem_filter.mp hp
  obtain ⟨pr,hd,hn⟩ := Nat.mem_primeFactors.mp h
  have pos := pr.factorization_pos_of_dvd hn hd
  have eq := orderShift a x e p ha hx
  have zero : x.factorization p = 0 := by
    by_contra hne
    have hmul := Nat.le_mul_of_pos_right e (Nat.pos_of_ne_zero hne)
    omega
  rw [zero, mul_zero, add_zero] at eq
  exact ⟨pr.mem_primeFactors (Nat.dvd_of_factorization_pos (by omega)) ha, eq⟩

theorem thinPos (k n : ℕ) : 0 < thin k n := by
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (Nat.pos_of_mem_primeFactors (Finset.mem_filter.mp hp).1) _

theorem radPos (a : ℕ) : 0 < rad a := by
  exact Finset.prod_pos fun _ hp => Nat.pos_of_mem_primeFactors hp

theorem thinDivides (k a x e : ℕ) (ha : a ≠ 0) (hx : x ≠ 0) (he : k ≤ e) :
    thin k (a*x^e) ∣ rad a ^ 3 := by
  unfold thin rad
  rw [← Finset.prod_pow]
  refine dvd_trans ?_ (Finset.prod_dvd_prod_of_subset (thinPrimes k (a*x^e))
    a.primeFactors (fun p => p^3) (fun p hp => (lowOrder a x e p k ha hx he hp).1))
  apply Finset.prod_dvd_prod_of_dvd
  intro p hp
  obtain ⟨pr,hd,hn⟩ := Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1
  have pos := pr.factorization_pos_of_dvd hn hd
  exact pow_dvd_pow _ (by omega)

theorem fullCoefficient (k a x e : ℕ) (ha : a ≠ 0) (hx : x ≠ 0) (he : k ≤ e)
    (hfull : ∀ p ∈ a.primeFactors, k ≤ a.factorization p) :
    thin k (a*x^e) = 1 := by
  have empty : thinPrimes k (a*x^e) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro p hp
    obtain ⟨h, eq⟩ := lowOrder a x e p k ha hx he hp
    exact (not_lt_of_ge (hfull p h)) (eq ▸ (Finset.mem_filter.mp hp).2)
  simp [thin, empty]

theorem unitCoefficient (k x e : ℕ) (hx : x ≠ 0) (he : k ≤ e) :
    thin k (x^e) = 1 := by
  simpa using fullCoefficient k 1 x e one_ne_zero hx he (by simp)

theorem powerCoefficient (k a x e : ℕ) (ha : a ≠ 0) (hx : x ≠ 0) (he : k ≤ e) :
    thin k (a^k*x^e) = 1 := by
  apply fullCoefficient k (a^k) x e (pow_ne_zero _ ha) hx he
  intro p hp
  obtain ⟨pr,hd,hn⟩ := Nat.mem_primeFactors.mp hp
  have hv := pr.factorization_pos_of_dvd ha (pr.dvd_of_dvd_pow hd)
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  exact Nat.le_mul_of_pos_right _ hv

theorem radMul (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : Nat.Coprime a b) :
    rad (a*b) = rad a * rad b := by
  have dis : Disjoint a.primeFactors b.primeFactors := by
    rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨pr,hpa,_⟩ := Nat.mem_primeFactors.mp hp
    have hd := Nat.dvd_gcd hpa (Nat.dvd_of_mem_primeFactors hq)
    rw [hc.gcd_eq_one] at hd
    exact pr.not_dvd_one hd
  unfold rad
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union dis]

theorem sharedPrimeBreak (t : ℕ) (ht : 1 ≤ t) :
    (5^3 * 5^t : ℕ).factorization 5 = 3+t ∧
    (5^3 * 5^t : ℕ).factorization 5 ≠ 3 := by
  rw [← pow_add, Nat.factorization_pow_self (by decide : Nat.Prime 5)]
  omega

theorem unitAllExponents (a b c p q r : ℕ) (h : a+b=c) (hc : Nat.Coprime a b) :
    a*1^p + b*1^q = c*1^r ∧ Nat.Coprime (a*1) (b*1) := by
  simpa only [one_pow, mul_one, h, true_and] using hc

theorem nonunitPrimeExample :
    11^5 + 21^5 = 132661 * 2^5 ∧ Nat.Coprime 11 21 ∧
    Nat.Coprime (11^5) (21^5) := by decide

#print axioms orderShift
#print axioms orderAbsorb
#print axioms lowOrder
#print axioms thinPos
#print axioms radPos
#print axioms thinDivides
#print axioms fullCoefficient
#print axioms unitCoefficient
#print axioms powerCoefficient
#print axioms radMul
#print axioms sharedPrimeBreak
#print axioms unitAllExponents
#print axioms nonunitPrimeExample

end GeneralizedFermatOrderThree
