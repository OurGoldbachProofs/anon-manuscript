import ZariskiCancellationCharZeroDimThree.ZczLOrder

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] [IsDomain A] [CharZero A]
variable {D : Derivation k A A}

theorem lndOrder_power {a : A} {m : ℕ} (ha : HasLndOrder D a m) (r : ℕ) :
    HasLndOrder D (a ^ r) (r * m) := by
  induction r with
  | zero =>
    rw [pow_zero, Nat.zero_mul]
    exact ⟨one_ne_zero, D.map_one_eq_zero⟩
  | succ r ih =>
    rw [pow_succ, Nat.succ_mul]
    exact lndOrder_product ih ha

theorem lndOrder_multiple (hd : IsLND D) {a b : A} {m n : ℕ}
    (ha : HasLndOrder D a m) (h : a ∣ b) (hb : b ≠ 0) (hN : (D^[n + 1]) b = 0) :
    m ≤ n := by
  obtain ⟨c, rfl⟩ := h
  obtain ⟨l, hl⟩ := exists_lndOrder hd (right_ne_zero_of_mul hb)
  by_contra! he
  exact (lndOrder_product ha hl).1
    (lnd_kill_later hN (Nat.le_trans he (Nat.le_add_right m l)))

/-- If a square and a square times a cube cancel down to order at most one,
their orders coincide. No algebraic closure or primitive-factor condition. -/
theorem lndOrder_balance {a b d : A} {i j l : ℕ}
    (ha : HasLndOrder D a i) (hb : HasLndOrder D b j) (hd : HasLndOrder D d l)
    (h : D (D (d ^ 2 + a ^ 2 * b ^ 3)) = 0) :
    2 * l = 2 * i + 3 * j := by
  have hx := lndOrder_power hd 2
  have hy := lndOrder_product (lndOrder_power ha 2) (lndOrder_power hb 3)
  rcases lt_trichotomy (2 * l) (2 * i + 3 * j) with hlt | he | hgt
  · have hN : (D^[2]) (d ^ 2 + a ^ 2 * b ^ 3) = 0 := h
    exact False.elim ((lndOrder_sum_of_lt hx hy hlt).1
      (lnd_kill_later hN (by by_cases hi : i = 0 <;> omega)))
  · exact he
  · have hN : (D^[2]) (a ^ 2 * b ^ 3 + d ^ 2) = 0 := by rw [add_comm]; exact h
    exact False.elim ((lndOrder_sum_of_lt hy hx hgt).1
      (lnd_kill_later hN (by omega)))

end ZariskiCancellationCharZeroDimThree
