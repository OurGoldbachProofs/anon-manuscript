import ZariskiCancellationCharZeroDimThree.ZczLLeibniz

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- Exact nonnegative order. Zero has no such order. -/
def HasLndOrder (D : Derivation k A A) (a : A) (m : ℕ) : Prop :=
  (D^[m]) a ≠ 0 ∧ (D^[m + 1]) a = 0

theorem exists_lndOrder {D : Derivation k A A} (hD : IsLND D) {a : A} (ha : a ≠ 0) :
    ∃ m : ℕ, HasLndOrder D a m := by
  classical
  have hn : Nat.find (hD a) ≠ 0 := by
    intro h
    have h' := Nat.find_spec (hD a)
    rw [h] at h'
    exact ha h'
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn
  refine ⟨m, Nat.find_min (hD a) (hm ▸ Nat.lt_succ_self m : m < Nat.find (hD a)), ?_⟩
  rw [← Nat.succ_eq_add_one, ← hm]
  exact Nat.find_spec (hD a)

theorem lndOrder_unique {D : Derivation k A A} {a : A} {m n : ℕ}
    (ha : HasLndOrder D a m) (hb : HasLndOrder D a n) : m = n := by
  apply le_antisymm
  · exact le_of_not_gt fun h => ha.1 (lnd_kill_later hb.2 h)
  · exact le_of_not_gt fun h => hb.1 (lnd_kill_later ha.2 h)

theorem lndOrder_drop {D : Derivation k A A} {a : A} {m : ℕ}
    (ha : HasLndOrder D a (m + 1)) : HasLndOrder D (D a) m := by
  unfold HasLndOrder
  rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply]
  exact ha

theorem lndOrder_product [IsDomain A] [CharZero A] {D : Derivation k A A}
    {a b : A} {m n : ℕ} (ha : HasLndOrder D a m) (hb : HasLndOrder D b n) :
    HasLndOrder D (a * b) (m + n) := by
  refine ⟨?_, lnd_product_bound ha.2 hb.2⟩
  rw [lnd_top_product ha.2 hb.2]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right m n)).ne')
    (mul_ne_zero ha.1 hb.1)

theorem lndOrder_sum_of_lt {D : Derivation k A A} {a b : A} {m n : ℕ}
    (ha : HasLndOrder D a m) (hb : HasLndOrder D b n) (h : m < n) :
    HasLndOrder D (a + b) n := by
  constructor
  · rw [lnd_iterate_add, lnd_kill_later ha.2 h, zero_add]
    exact hb.1
  · rw [lnd_iterate_add, lnd_kill_later ha.2 (Nat.succ_le_succ h.le), hb.2, add_zero]

end ZariskiCancellationCharZeroDimThree
