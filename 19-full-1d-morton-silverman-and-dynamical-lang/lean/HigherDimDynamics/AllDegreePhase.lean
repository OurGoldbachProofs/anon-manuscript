import HigherDimDynamics.ProductVojtaPN
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace HigherDimDynamics.AllDegreePhase

/-- The local multiplicity bound at a peak of the p-adic order.
Here t is the valuation of the covering index. -/
theorem peak {z next a t : ℕ} (drop : next < z)
    (balance : next + t = z + a) (localCap : min z t ≤ a) : z ≤ a := by
  omega

theorem noDoublingOdd {d n e : ℕ} (odd : d = 2*n+1)
    (pos : 0 < e) (index : ℕ) (eqn : index * (2*e) = d*e) : False := by
  rw [← Nat.mul_assoc] at eqn
  have h := Nat.eq_of_mul_eq_mul_right pos eqn
  omega

theorem liftPrimePower {p a z : ℕ} (hp : 1 < p)
    (h : p^z ≤ p^a) : z ≤ a := by
  by_contra! hr
  exact (not_lt_of_ge h) (Nat.pow_lt_pow_right hp hr)

theorem rotations {m k d : ℕ} (hk : 2 ≤ k) (roots : (k-1)*m ≤ d-1) :
    k*m ≤ 2*(d-1) := by
  have h := Nat.mul_le_mul_right m (show k ≤ 2*(k-1) by omega)
  rw [Nat.mul_assoc] at h
  exact h.trans (Nat.mul_le_mul_left _ roots)

theorem criticalSpend {n K : ℕ} (k w : Fin n → ℕ) (budget : ℕ)
    (cap : ∑ i, (k i - 1) ≤ budget)
    (charge : ∀ i, (K-1)*w i ≤ k i - 1) (hK : 1 < K) :
    ∑ i, w i ≤ budget / (K-1) := by
  apply (Nat.le_div_iff_mul_le (by omega : 0 < K-1)).mpr
  rw [Nat.mul_comm, Finset.mul_sum]
  exact (Finset.sum_le_sum fun i _ => charge i).trans cap

theorem accounting {n : ℕ} (z : ℕ → ℕ) (w : ℕ → ℕ)
    (step : ∀ i < n, z i ≤ z (i+1)+w i) :
    z 0 ≤ z n + ∑ i ∈ Finset.range n, w i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h := ih (fun i hi => step i (Nat.lt_succ_of_lt hi))
    have t := step n (Nat.lt_succ_self n)
    omega

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Both branches contribute to the same residual Jacobian. -/
theorem jointStart {m n x y C L : R} (hm : 0 < m) (hn : 0 ≤ n)
    (hl : 0 < L) (order : x ≤ y)
    (bez : m*(L*x)+n*(L*y) ≤ C*(m+n)) : L*x ≤ C := by
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left order hl.le) hn
  apply le_of_mul_le_mul_left _ (show 0 < m+n by linarith only [hm,hn])
  linarith only [bez,h]

/-- Keep the first contraction when the terminal radius stays above
the fixed point. All variables are scaled without division. -/
theorem finalGap {q u stop a d k M : R} (ord : stop ≤ u)
    (hm : 0 < M)
    (step : d*(q-u) = (d-k)*(q-a)) (lt : k < d)
    (spacing : 1 ≤ M*((d-k)*(stop-a))) :
    1 ≤ M*(k*(q-u)) := by
  have h := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (show stop-a ≤ u-a by linarith only [ord]) (sub_nonneg.mpr lt.le)) hm.le
  linarith only [h, spacing, congrArg (fun z => M*z) step]

theorem nestedProduct (u c : ℕ → R) (n : ℕ)
    (hn : ∀ i < n, 0 ≤ c i) (step : ∀ i < n, u (i+1) ≤ u i*c i) :
    u n ≤ u 0 * ∏ i ∈ Finset.range n, c i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ← mul_assoc]
    exact (step n (Nat.lt_succ_self _)).trans (mul_le_mul_of_nonneg_right
      (ih (fun i hi => hn i (Nat.lt_succ_of_lt hi))
        (fun i hi => step i (Nat.lt_succ_of_lt hi))) (hn n (Nat.lt_succ_self _)))

theorem singleSite {B O gaps : ℕ} (target : 6 ≤ B-O)
    (between : B ≤ 2+O+gaps) : 5 ≤ B-1 ∧ 4 ≤ gaps := by omega

theorem sixthContraction :
    60 * 2 * 2^5 < (3:ℕ)^5 * 3^4 ∧ 12 * 10 < (3:ℕ) * 60 := by decide

theorem sixthBound {z B O : ℕ} (account : z+O = 3+B)
    (blocked : ¬ 6 ≤ B-O) : 3*2^z ≤ 768 := by
  have h : z ≤ 8 := by omega
  exact Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide : 0 < 2) h)

#print axioms peak
#print axioms noDoublingOdd
#print axioms liftPrimePower
#print axioms rotations
#print axioms criticalSpend
#print axioms accounting
#print axioms jointStart
#print axioms finalGap
#print axioms nestedProduct
#print axioms singleSite
#print axioms sixthContraction
#print axioms sixthBound
end HigherDimDynamics.AllDegreePhase
