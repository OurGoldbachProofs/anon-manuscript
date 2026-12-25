import AlgebraicLifting.OddTensor.LiftTests

/-! # Even-dimensional alternating backgrounds

Plane tests first give stationary minors with a shared index.
The Plücker relation and two opposite elementary shears then recover
disjoint minors. This works in characteristic three without dividing by three.
-/

noncomputable section

namespace AlgebraicLifting.OddTensor.Lift

open Polynomial Matrix

variable {p n : ℕ} [Fact p.Prime]

variable {H K : Square n (ZMod p)[X]}

theorem shear_plane {i j k : Fin n} (h : H.IsSymm) (hij : i ≠ j) (t : ZMod p) :
    minor (shear j k t H) i j i j =
      minor H i j i j + 2 * C t * minor H i j i k + C t ^ 2 * minor H i k i k := by
  unfold minor
  rw [shear_fixed t H hij hij, shear_diag, shear_col t H hij, shear_row t H hij,
    h.apply i j, h.apply i k, h.apply j k]
  ring

theorem shared_minor (hp : 3 ≤ p) (hn : Even n) (h : Admissible H K) (i j k : Fin n) :
    derivative (minor H i j i k) = 0 := by
  by_cases hij : i = j
  · subst j
    simp [minor, mul_comm]
  by_cases hjk : j = k
  · subst k
    exact plane_minor hp hn h i j
  have e := plane_minor hp hn (h.shear_test hjk 1) i j
  rw [shear_plane h.symm hij, map_one, one_pow, one_mul, mul_one,
    derivative_add, derivative_add, derivative_mul, derivative_ofNat,
    plane_minor hp hn h i j, plane_minor hp hn h i k, zero_mul, zero_add, zero_add, add_zero] at e
  exact (mul_eq_zero.mp e).resolve_left (two_ne hp)

theorem swap_rows (H : Square n (ZMod p)[X]) (i j k l : Fin n) :
    minor H j i k l = -minor H i j k l := by
  unfold minor
  ring

theorem swap_columns (H : Square n (ZMod p)[X]) (i j k l : Fin n) :
    minor H i j l k = -minor H i j k l := by
  unfold minor
  ring

theorem plucker (H : Square n (ZMod p)[X]) (i j k l : Fin n) :
    minor H i j i j * minor H i j k l =
      minor H i j i k * minor H i j j l - minor H i j i l * minor H i j j k := by
  unfold minor
  ring

theorem plucker_pivot (hp : 3 ≤ p) (hn : Even n) (h : Admissible H K)
    (i j k l : Fin n) (hbad : derivative (minor H i j k l) ≠ 0) : minor H i j i j = 0 := by
  have e := congrArg derivative (plucker H i j k l)
  have f (u : Fin n) : derivative (minor H i j j u) = 0 := by
    rw [swap_rows, derivative_neg, shared_minor hp hn h, neg_zero]
  simp only [derivative_mul, derivative_sub, plane_minor hp hn h, shared_minor hp hn h i j,
    f, zero_mul, mul_zero, zero_add, sub_zero] at e
  exact (mul_eq_zero.mp e).resolve_right hbad

theorem sheared_pivot (hp : 3 ≤ p) (hn : Even n) (h : Admissible H K)
    {i j k l : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hjl : j ≠ l)
    (hbad : derivative (minor H i j k l) ≠ 0) (t : ZMod p) :
    2 * C t * minor H i j i k + C t ^ 2 * minor H i k i k = 0 := by
  have he : minor (shear j k t H) i j k l =
      minor H i j k l + C t * minor H i k k l := by
    unfold minor
    rw [shear_fixed t H hij hjk.symm, shear_fixed t H hij hjl.symm,
      shear_row t H hjk.symm, shear_row t H hjl.symm]
    ring
  have hbad' : derivative (minor (shear j k t H) i j k l) ≠ 0 := by
    rw [he, derivative_add, derivative_mul, derivative_C, swap_rows H k i,
      derivative_neg, shared_minor hp hn h, neg_zero, zero_mul, mul_zero, add_zero, add_zero]
    exact hbad
  have e := plucker_pivot hp hn (h.shear_test hjk t) i j k l hbad'
  rw [shear_plane h.symm hij, plucker_pivot hp hn h i j k l hbad, zero_add] at e
  exact e

theorem forbidden_pair (hp : 3 ≤ p) (hn : Even n) (h : Admissible H K)
    {i j k l : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hjl : j ≠ l)
    (hbad : derivative (minor H i j k l) ≠ 0) :
    minor H i j i k = 0 ∧ minor H i k i k = 0 := by
  have e := sheared_pivot hp hn h hij hjk hjl hbad 1
  have f := sheared_pivot hp hn h hij hjk hjl hbad (-1)
  simp only [map_neg, map_one] at e f
  constructor
  · apply (mul_eq_zero.mp (show 2 * 2 * minor H i j i k = 0 from ?_)).resolve_left
      (mul_ne_zero (two_ne hp) (two_ne hp))
    linear_combination e - f
  · apply (mul_eq_zero.mp (show 2 * minor H i k i k = 0 from ?_)).resolve_left (two_ne hp)
    linear_combination e + f

theorem even_minors (hp : 3 ≤ p) (hn : Even n) (h : Admissible H K) : MinorCondition H := by
  intro i j k l
  by_cases hij : i = j
  · subst j
    simp [minor, mul_comm]
  by_cases hjk : j = k
  · subst k
    rw [swap_rows, derivative_neg, shared_minor hp hn h, neg_zero]
  by_cases hjl : j = l
  · subst l
    rw [swap_rows, swap_columns, neg_neg, shared_minor hp hn h]
  by_contra hbad
  obtain ⟨qk, pk⟩ := forbidden_pair hp hn h hij hjk hjl hbad
  have hbad' : derivative (minor H i j l k) ≠ 0 := by
    rw [swap_columns, derivative_neg]
    exact neg_ne_zero.mpr hbad
  obtain ⟨ql, pl⟩ := forbidden_pair hp hn h hij hjl hjk hbad'
  have hz : minor H i j k l = 0 := by
    by_cases hi : H i i = 0
    · have z (a) (ha : minor H i a i a = 0) : H i a = 0 := by
        rw [minor, hi, h.symm.apply i a, zero_mul, zero_sub, neg_eq_zero, mul_self_eq_zero] at ha
        exact ha
      rw [minor, z k pk, z l pl, zero_mul, zero_mul, sub_zero]
    · apply (mul_eq_zero.mp (show H i i * minor H i j k l = 0 from ?_)).resolve_left hi
      unfold minor at qk ql ⊢
      linear_combination H i k * ql - H i l * qk
  exact hbad (by rw [hz, map_zero])

theorem alternating_even_iff (hp : 3 ≤ p) (hn : Even n) (L : Square n (ZMod p)[X]) :
    Universal Alternating L ↔ Stationary (skew L) ∧ MinorCondition (sym L) := by
  constructor
  · intro h
    have a := admissible_split hp h
    exact ⟨even_stationary hp hn a, even_minors hp hn a⟩
  · rintro ⟨hk, hh⟩
    have e := even_sufficient hp hn _ _ (sym_isSymm L) (skew_isSkew L) hk hh
    rwa [sym_add_skew hp] at e

end AlgebraicLifting.OddTensor.Lift
