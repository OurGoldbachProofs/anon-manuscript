import ZariskiCancellationCharZeroDimThree.ZczLOrder

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] [IsDomain A] [CharZero A]
variable {D : Derivation k A A} (hD : IsLND D)
include hD

/-- Factorial closure in a domain of characteristic zero. -/
theorem lnd_factorially_closed {a b : A} (hab : a * b ≠ 0)
    (hk : a * b ∈ lndKer D) : a ∈ lndKer D ∧ b ∈ lndKer D := by
  obtain ⟨m, hm⟩ := exists_lndOrder hD (left_ne_zero_of_mul hab)
  obtain ⟨n, hn⟩ := exists_lndOrder hD (right_ne_zero_of_mul hab)
  have hz : m + n = 0 := lndOrder_unique (lndOrder_product hm hn) ⟨hab, hk⟩
  obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp hz
  exact ⟨hm.2, hn.2⟩

theorem lnd_unit {a : A} (hu : IsUnit a) : a ∈ lndKer D := by
  obtain ⟨b, hb⟩ := hu.exists_right_inv
  exact (lnd_factorially_closed hD (a := a) (b := b)
    (hb ▸ one_ne_zero) (hb ▸ (lndKer D).one_mem)).1

/-- An element cannot divide its own nonzero derivative. -/
theorem lnd_self_divides {a : A} (h : a ∣ D a) : D a = 0 := by
  by_contra hx
  obtain ⟨b, hb⟩ := h
  obtain ⟨n, hn⟩ := exists_lndOrder hD
    (show a ≠ 0 from fun ha => hx (ha ▸ map_zero D))
  obtain ⟨m, hm⟩ := exists_lndOrder hD (right_ne_zero_of_mul (hb ▸ hx : a * b ≠ 0))
  cases n with
  | zero => exact hx hn.2
  | succ n =>
    have hv := lndOrder_drop hn
    rw [hb] at hv
    exact (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_add_right _ m)))
      (lndOrder_unique hv (lndOrder_product hn hm))

theorem lnd_power_factor {a : A} {n : ℕ} (hn : n ≠ 0) (h : a ^ n ∈ lndKer D) :
    a ∈ lndKer D := by
  by_cases ha : a = 0
  · rw [ha]
    exact (lndKer D).zero_mem
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [pow_succ] at h
  exact (lnd_factorially_closed hD (mul_ne_zero (pow_ne_zero _ ha) ha) h).2

end ZariskiCancellationCharZeroDimThree
