import ZariskiCancellationCharZeroDimThree.ZczUWronskian

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
variable {D : Derivation k A A}

/-- Divisibility by t², without any coprimality assumption. -/
theorem cusp_reduced_dvd {x y z t : A} (D : Derivation k A A)
    (he : x ^ 2 * z = y ^ 2 + t ^ 3) :
    t ^ 2 ∣ reducedWronskian D (x ^ 2 * z) y := by
  rw [he]
  simpa only [one_pow, one_mul] using reducedWronskian_dvd D 1 t y

variable [IsDomain A] [CharZero A]

/-- An order-one x leaves just two possible pairs of orders for y,t.
In both cases the order of y is odd and at most three. -/
theorem cusp_quadratic_alternatives (hD : IsLND D) {x y z t : A} {i j : ℕ}
    (hx : HasLndOrder D x 1) (hy : HasLndOrder D y i)
    (hz : HasLndOrder D z 0) (ht : HasLndOrder D t j)
    (he : x ^ 2 * z = y ^ 2 + t ^ 3) : i = 1 ∧ j = 0 ∨ i = 3 ∧ j = 2 := by
  rcases cusp_order_dichotomy hx hy hz ht he with h | ⟨h, hi⟩
  · exact Or.inl h
  have hxn : x ≠ 0 := by
    intro h0
    exact hx.1 (by rw [h0, lnd_iterate_zero])
  have hn : reducedWronskian D (x ^ 2 * z) y ≠ 0 := by
    rw [cusp_reduced_identity hz.2]
    exact mul_ne_zero two_ne_zero
      (mul_ne_zero (mul_ne_zero hxn hz.1) (cusp_wronskian_ne_zero hx hy hi))
  have heq := lndOrder_multiple hD (lndOrder_power ht 2) (cusp_reduced_dvd D he) hn
    (cusp_reduced_bound hx hy hz.2)
  right
  omega

/-- If x is fixed then the cusp norm is a nonzero constant of D.
The affine-norm Wronskian bound fixes t first, and then y. -/
theorem cusp_fixed_axis (hD : IsLND D) {x y z t : A}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (ht : t ≠ 0)
    (he : x ^ 2 * z = y ^ 2 + t ^ 3) (hz0 : D z = 0) (hx0 : D x = 0) :
    D y = 0 ∧ D t = 0 := by
  have hn : y ^ 2 + 1 ^ 2 * t ^ 3 ≠ 0 := by
    rw [one_pow, one_mul, ← he]
    exact mul_ne_zero (pow_ne_zero _ hx) hz
  have hfix : D (y ^ 2 + 1 ^ 2 * t ^ 3) = 0 := by
    rw [one_pow, one_mul, ← he, D.leibniz, hz0, D.leibniz_pow, hx0]
    simp only [smul_zero, add_zero]
  have ht0 := lnd_fixes_cube hD one_ne_zero ht hy hn (by rw [hfix, map_zero])
  rw [one_pow, one_mul, map_add, D.leibniz_pow t, ht0, smul_zero, smul_zero, add_zero] at hfix
  exact ⟨lnd_power_factor hD (a := y) (n := 2) (by decide) hfix, ht0⟩

end ZariskiCancellationCharZeroDimThree
