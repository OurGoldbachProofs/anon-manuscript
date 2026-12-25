import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace FixedResidueHughes

theorem degreeLattice (n g h l u v z : ℕ) (sum : u+v=n+g+l)
    (shift : h < n+g) (pos : z < l) : h+z < u+v := by omega

theorem degreeSharp (n g h l u v : ℕ) (sum : u+v=n+g+l) :
    h < n+g ↔ h+l < u+v := by omega

theorem quotientDegree (h g n d : ℕ) (hh : h < n+g)
    (hd : d ≤ n) (hg : g ≤ h) : h-g < d+(n-d) := by omega

theorem gcdBudget (q g m s i : ℕ) (hq : 1 ≤ q) (hi : i ≤ g+s)
    (h : g+s ≤ m) : q^(m-g-s)*q^i ≤ q^m := by
  rw [← pow_add]
  exact Nat.pow_le_pow_right hq (by omega)

/-- Count ordered coprime pairs of equal positive degree by subtracting
the contribution from proper common monic factors. -/
theorem coprimeRecurrence (q d : ℕ) :
    q^(2*(d+1)) = q^(d+1) +
      ∑ i ∈ Finset.range (d+1), q^i * (q-1)*q^(2*d+1-2*i) := by
  induction d with
  | zero =>
    simp
    rcases q with _|q
    · simp
    · simp
      ring
  | succ d ih =>
    rw [Finset.sum_range_succ]
    have lift : (∑ i ∈ Finset.range (d+1), q^i * (q-1) * q^(2*(d+1)+1-2*i)) =
        q^2 * ∑ i ∈ Finset.range (d+1), q^i * (q-1) * q^(2*d+1-2*i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have := Finset.mem_range.mp hi
      rw [show 2*(d+1)+1-2*i = 2+(2*d+1-2*i) by omega, pow_add]
      ring
    rw [lift, show 2*(d+1+1) = 2+2*(d+1) by omega, pow_add, ih,
      show 2*(d+1)+1-2*(d+1) = 1 by omega]
    rcases q with _|q
    · simp
    · rw [Nat.add_sub_cancel]
      ring

/-- Degree of the gcd must be at least j; the diagonal is always present. -/
def squareMoment (q : ℚ) (d j : ℕ) : ℚ :=
  (q^d + (1-1/q) * ∑ i ∈ Finset.Ico j d, q^i) / q^(2*d)

theorem pairWeight (q : ℚ) (d i : ℕ) (hq : 1 < q) (hi : i < d) :
    q^i * (1-1/q)*q^(2*(d-i)) / q^(4*d-2*i) =
    (1-1/q)*q^i/q^(2*d) := by
  have h : 0 < q := by linarith
  rw [show 4*d-2*i = 2*(d-i)+2*d by omega, pow_add]
  field_simp

theorem geometricSlice (q : ℚ) (j d : ℕ) (h : j ≤ d) :
    (q-1)*(∑ i ∈ Finset.Ico j d, q^i) = q^d-q^j := by
  induction d, h using Nat.le_induction with
  | base => simp
  | succ d h ih =>
    rw [Finset.sum_Ico_succ_top h, mul_add, ih, pow_succ]
    ring

theorem squareClosed (q : ℚ) (d j : ℕ) (hq : 1 < q) (hj : j ≤ d) :
    squareMoment q d j = (q^(d+1)+q^d-q^j)/q^(2*d+1) := by
  have h : 0 < q := by linarith
  unfold squareMoment
  rw [pow_succ, pow_succ]
  field_simp
  linear_combination geometricSlice q j d hj

theorem binaryClosed (d : ℕ) :
    squareMoment 2 d 0 = (3*2^d-1)/2^(2*d+1) := by
  rw [squareClosed 2 d 0 (by norm_num) (Nat.zero_le _),pow_succ,pow_zero]
  ring

theorem fourValues :
    squareMoment 2 1 0 = 5/8 ∧ squareMoment 2 2 0 = 11/32 ∧
    squareMoment 2 3 0 = 23/128 ∧ squareMoment 2 4 0 = 47/512 := by
  rw [binaryClosed, binaryClosed, binaryClosed, binaryClosed]
  norm_num

theorem squareBounds (q : ℚ) (d j : ℕ) (hq : 1 < q) (hj : j ≤ d) :
    1/q^d ≤ squareMoment q d j ∧ squareMoment q d j ≤ (1+1/q)/q^d := by
  have h : 0 < q := by linarith
  have hj' : q^j ≤ q^d := pow_le_pow_right₀ hq.le hj
  have hp : 0 < q^j := by positivity
  rw [squareClosed q d j hq hj, pow_succ, pow_succ, two_mul, pow_add]
  constructor <;> field_simp <;> linarith

/-- Squared ratio of Cauchy's bound to the desired main scale. -/
theorem cauchyGap (q X Y e : ℚ) (d j : ℕ) (hq : 1 < q)
    (hx : 0 < X) (hy : 0 < Y) (he : 0 < e) (hj : j ≤ d) :
    q^d ≤ ((X/Y * squareMoment q d j)*(X*Y*e^2))/(X*e/q^d)^2 := by
  have h : 0 < q := by linarith
  have hb := (squareBounds q d j hq hj).1
  field_simp at hb ⊢
  linarith

theorem criticalLoss (q X Y e : ℝ) (d : ℕ)
    (hq : 1 < q) (hx : 0 < X) (hy : 0 < Y) (he : 0 < e) :
    Real.sqrt ((X / Y / q^d) * (X * Y * e^2)) = Real.sqrt (q^d) * (X*e/q^d) := by
  have h : 0 < q := by linarith
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
  field_simp

theorem squareLiftDiagonal (q d R M N : ℚ) (hq : q=d*R^2)
    (hd : 0 < d) (hr : 0 < R) (hm : M=N) (hc : q=N) :
    (d*R^4/M)/R^2 = 1 := by
  subst M q
  rw [← hc]
  field_simp

end FixedResidueHughes
