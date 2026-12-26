import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic.Ring

/-! The middle functional under elementary shears and the two exceptional charts. -/

namespace GraphMatroidUltimate

open Polynomial Finset

/-- A noncentral monomial of degree 2p−2 entering the middle coefficient
under an upper or a lower shear acquires a factor of p. -/
theorem latinShear {p i : ℕ} (hp : p.Prime) (hi : p ≤ i) (hu : i ≤ 2 * (p - 1)) :
    p ∣ i.choose (p - 1) :=
  hp.dvd_choose (by have := hp.pos; omega) (by have := hp.pos; omega) hi

variable {R : Type*} [CommRing R]

/-- A simultaneous relative invariant on three two-dimensional vectors.
The last variable may be absent. Only the first two homogeneities are used. -/
structure LatinCovariant (P : R × R → R × R → R × R → R) (a b e : ℕ) : Prop where
  scale : ∀ t u : R, ∀ x y z : R × R,
    P (t * x.1, t * x.2) (u * y.1, u * y.2) z = t ^ a * u ^ b * P x y z
  change : ∀ r s t u : R, ∀ x y z : R × R,
    r * u - s * t ≠ 0 →
    P (r * x.1 + s * x.2, t * x.1 + u * x.2)
      (r * y.1 + s * y.2, t * y.1 + u * y.2)
      (r * z.1 + s * z.2, t * z.1 + u * z.2) =
        (r * u - s * t) ^ (e + a) * P x y z

variable [IsDomain R] {P : R × R → R × R → R × R → R} {a b e : ℕ}

theorem latinDiagonal (h : LatinCovariant P a b e) (t u v : R) (ht : t ≠ 0) :
    P (1,0) (0,1) (t * u,v) = t ^ e * P (1,0) (0,1) (u,v) := by
  have hd := h.change t 0 0 1 (1,0) (0,1) (u,v) (by simpa)
  have hs := h.scale t 1 (1,0) (0,1) (t * u,v)
  simp only [mul_one, mul_zero, zero_mul, zero_add, add_zero, one_mul, one_pow,
    sub_zero, pow_add] at hd hs
  apply mul_left_cancel₀ (pow_ne_zero a ht)
  rw [← hs, hd]
  ring

variable [Infinite R]

/-- A single extreme coefficient suffices. The chart hypothesis simply
expands the third argument as a homogeneous binary form. -/
theorem latinChart (h : LatinCovariant P a b e) (k : ℕ) (c : ℕ → R)
    (hc : ∀ u v : R, P (1,0) (0,1) (u,v) =
      ∑ i ∈ range (k + 1), c i * v ^ (k - i) * u ^ i)
    (he : c e = 0) (u v : R) :
    P (1,0) (0,1) (u,v) = 0 := by
  let q : R[X] := ∑ i ∈ range (k + 1), C (c i * v ^ (k - i) * u ^ i) * X ^ i
  have hq (t : R) : q.eval t = P (1,0) (0,1) (t*u,v) := by
    rw [hc]
    simp only [q, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, mul_pow]
    apply sum_congr rfl
    intro i _
    ring
  have hid : X * q = X * (C (P (1,0) (0,1) (u,v)) * X ^ e) := by
    apply Polynomial.funext
    intro t
    simp only [eval_mul, eval_X, eval_C, eval_pow, hq]
    by_cases ht : t = 0
    · simp [ht]
    rw [latinDiagonal h t u v ht, mul_comm (t ^ e)]
  have hq' := mul_left_cancel₀ (X_ne_zero (R := R)) hid
  have hzero : q.coeff e = 0 := by
    rw [show q = _ from rfl, finsetSum_coeff]
    apply sum_eq_zero
    intro i _
    by_cases hi : i = e
    · simp [hi, he]
    · rw [coeff_C_mul_X_pow, ite_eq_right (Ne.symm hi)]
  simpa [hq', coeff_C_mul_X_pow] using hzero

/-- The adjugate of the matrix of the first two vectors sends the chart
back to arbitrary inputs with nonzero first bracket. -/
theorem latinExtreme (h : LatinCovariant P a b e) (k : ℕ) (c : ℕ → R)
    (hc : ∀ u v : R, P (1,0) (0,1) (u,v) =
      ∑ i ∈ range (k + 1), c i * v ^ (k - i) * u ^ i)
    (he : c e = 0) (x y z : R × R) (hxy : x.1 * y.2 - x.2 * y.1 ≠ 0) :
    P x y z = 0 := by
  let D := x.1 * y.2 - x.2 * y.1
  have hn : y.2 * x.1 - -y.1 * -x.2 ≠ 0 := by
    convert hxy using 1
    ring
  have hd := h.change y.2 (-y.1) (-x.2) x.1 x y z hn
  have hx : (y.2 * x.1 + -y.1 * x.2, -x.2 * x.1 + x.1 * x.2) = (D,0) := by
    ext <;> dsimp [D] <;> ring
  have hy : (y.2 * y.1 + -y.1 * y.2, -x.2 * y.1 + x.1 * y.2) = (0,D) := by
    ext <;> dsimp [D] <;> ring
  have hz (u v : R) : P (D,0) (0,D) (u,v) = 0 := by
    simpa only [mul_one, mul_zero, latinChart h k c hc he] using
      h.scale D D (1,0) (0,1) (u,v)
  rw [hx, hy, hz] at hd
  exact (mul_eq_zero.mp hd.symm).resolve_left (pow_ne_zero _ hn)

end GraphMatroidUltimate
