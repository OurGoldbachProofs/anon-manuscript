import ZariskiCancellationCharZeroDimThree.ZczLWronskianNonzero
import ZariskiCancellationCharZeroDimThree.ZczLFactors

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k A : Type} [CommRing k] [CommRing A] [Algebra k A] [IsDomain A] [CharZero A]
variable {D : Derivation k A A}

/-- A multiple of x that occurs as any positive iterate of x must vanish. -/
theorem lnd_iterate_self_multiple (hD : IsLND D) {x : A} (hx : x ≠ 0)
    {n : ℕ} (hn : n ≠ 0) (h : x ∣ (D^[n]) x) : (D^[n]) x = 0 := by
  obtain ⟨m, hm⟩ := exists_lndOrder hD hx
  by_contra hh
  cases m with
  | zero => exact hh (lnd_kill_later hm.2 (Nat.one_le_iff_ne_zero.mpr hn))
  | succ m =>
    have he : (D^[m + 1]) ((D^[n]) x) = 0 := by
      rw [← Function.iterate_add_apply]
      exact lnd_kill_later hm.2 (by omega)
    exact Nat.not_succ_le_self m (lndOrder_multiple hD hm h hh he)

/-- A linearly moving x cannot divide a nonzero highest derivative. -/
theorem cusp_top_not_dvd (hD : IsLND D) {x y : A} (hx : HasLndOrder D x 1)
    {n : ℕ} (hy : HasLndOrder D y n) : ¬ x ∣ (D^[n]) y := by
  intro h
  have hh : (D^[0 + 1]) ((D^[n]) y) = 0 := by
    change D ((D^[n]) y) = 0
    rw [← Function.iterate_succ_apply' D n y]
    exact hy.2
  exact Nat.not_succ_le_self 0 (lndOrder_multiple hD hx h hy.1 hh)

/-- The only unbalanced orders giving a quadratic norm are 1 and 0. -/
theorem cusp_order_dichotomy {x y z t : A} {i j : ℕ}
    (hx : HasLndOrder D x 1) (hy : HasLndOrder D y i)
    (hz : HasLndOrder D z 0) (ht : HasLndOrder D t j)
    (he : x ^ 2 * z = y ^ 2 + t ^ 3) :
    i = 1 ∧ j = 0 ∨ 2 * i = 3 * j ∧ 1 < i := by
  have hN : HasLndOrder D (y ^ 2 + t ^ 3) 2 := by
    rw [← he]
    exact lndOrder_product (lndOrder_power hx 2) hz
  have h1 := lndOrder_power hy 2
  have h2 := lndOrder_power ht 3
  rcases lt_trichotomy (2 * i) (3 * j) with hlt | hEq | hgt
  · have := lndOrder_unique hN (lndOrder_sum_of_lt h1 h2 hlt)
    omega
  · have hi : i ≠ 0 := by
      intro h
      have hj : j = 0 := by omega
      subst i j
      apply hN.1
      rw [lnd_iterate_add, lnd_kill_later h1.2 (by decide : 2 * 0 + 1 ≤ 2),
        lnd_kill_later h2.2 (by decide : 3 * 0 + 1 ≤ 2), add_zero]
    right
    exact ⟨hEq, by omega⟩
  · rw [add_comm] at hN
    have := lndOrder_unique hN (lndOrder_sum_of_lt h2 h1 hgt)
    omega

end ZariskiCancellationCharZeroDimThree
