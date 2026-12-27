import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CentralSimpleAlgebrasAndCubics
namespace Albert

/-!
An elementary regularity test for rings with an involution.
We use only one pair of anticommuting skew units, with no dimension argument.
-/

variable {A : Type*} [Ring A]

theorem sandwich [IsSimpleRing A] {x y : A} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ c : A, x * c * y ≠ 0 := by
  let I : TwoSidedIdeal A := TwoSidedIdeal.mk' {z | ∀ c : A, x * c * z = 0}
    (by intro c; exact mul_zero _)
    (by intro r s hr hs c; rw [mul_add, hr c, hs c, zero_add])
    (by intro r hr c; rw [mul_neg, hr c, neg_zero])
    (by intro r s hs c; rw [← mul_assoc, mul_assoc x c r, hs (c * r)])
    (by intro r s hr c; rw [← mul_assoc, hr c, zero_mul])
  have mem (z : A) : z ∈ I ↔ ∀ c : A, x * c * z = 0 :=
    TwoSidedIdeal.mem_mk' ..
  by_contra! h
  have e := (mem 1).mp (IsSimpleRing.one_mem_of_ne_zero_mem I hy ((mem y).mpr h)) 1
  exact hx (by simpa using e)

theorem skew_regular [IsSimpleRing A] [StarRing A]
    (h₂ : IsUnit (2 : A)) (reg : ∀ v : A, star v = -v → v ≠ 0 → IsUnit v)
    (i j : A) (hi : star i = -i) (hj : star j = -j)
    (ine : i ≠ 0) (jne : j ≠ 0) (ij : j * i = -(i * j)) :
    NoZeroDivisors A := by
  constructor
  intro x y hxy
  by_contra! hn
  obtain ⟨c, hc⟩ := sandwich hn.2 (star_ne_zero.mpr hn.2)
  let s := y * c * star y
  have hxs : x * s = 0 := by
    dsimp [s]
    rw [← mul_assoc, ← mul_assoc, hxy, zero_mul, zero_mul]
  have van {v : A} (hv : star v = -v) (hz : x * v = 0) : v = 0 := by
    by_contra hv'
    exact hn.1 ((reg v hv hv').mul_left_eq_zero.mp hz)
  have hs : star s = s := by
    apply sub_eq_zero.mp
    apply van
    · rw [star_sub, star_star, neg_sub]
    · simp only [s, star_mul, star_star, mul_sub, ← mul_assoc, hxy, zero_mul, sub_zero]
  have kill (u : A) (hu : star u = -u) : s * u * s = 0 := by
    apply van
    · rw [star_mul (s * u) s, star_mul s u, hs, hu, neg_mul, mul_neg, ← mul_assoc s u s]
    · rw [← mul_assoc x (s * u) s, ← mul_assoc x s u, hxs, zero_mul, zero_mul]
  have anti (u v : A) (hu : star u = -u) (hv : star v = -v)
      (hv' : v ≠ 0) (huv : star (u * v) = -(u * v)) : u * s = -(s * u) := by
    have hsk : star (u * s + s * u) = -(u * s + s * u) := by
      rw [star_add, star_mul u s, star_mul s u, hs, hu, mul_neg, neg_mul, add_comm, neg_add]
    have hz : (u * s + s * u) * (v * s) = 0 := by
      rw [add_mul, mul_assoc u s, ← mul_assoc s v, kill v hv, mul_zero, zero_add,
        ← mul_assoc, mul_assoc s u v, kill _ huv]
    have hne : v * s ≠ 0 := mt (reg v hv hv').mul_right_eq_zero.mp hc
    apply eq_neg_of_add_eq_zero_left
    by_contra h
    exact hne ((reg _ hsk h).mul_right_eq_zero.mp hz)
  have hk : star (i * j) = -(i * j) := by rw [star_mul, hi, hj, neg_mul_neg, ij]
  have hji : star (j * i) = -(j * i) := by rw [ij, star_neg, hk]
  have hki : star (i * j * i) = -(i * j * i) := by
    rw [star_mul, hk, hi, neg_mul_neg, ← mul_assoc, mul_assoc i j, ij, mul_neg, neg_neg, mul_assoc]
  have hpos : i * j * s = s * (i * j) := by
    rw [mul_assoc, anti j i hj hi ine hji, mul_neg, ← mul_assoc, anti i j hi hj jne hk,
      neg_mul, neg_neg, mul_assoc]
  have hneg := anti (i * j) i hk hi ine hki
  have hz : (2 : A) * (i * j * s) = 0 := by
    rw [two_mul, hpos, add_eq_zero_iff_eq_neg]
    exact hpos.symm.trans hneg
  exact hc (((reg _ hi ine).mul (reg _ hj jne)).mul_right_eq_zero.mp
    (h₂.mul_right_eq_zero.mp hz))

end Albert
end CentralSimpleAlgebrasAndCubics

