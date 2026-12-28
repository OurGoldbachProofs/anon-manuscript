import ZariskiCancellationCharZeroDimThree.ZczUOrder

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
variable {D : Derivation k A A}

/-- When x has order one, the Wronskian of x and y cannot vanish for
a y of order at least two. -/
theorem cusp_wronskian_ne_zero [IsDomain A] [CharZero A] {x y : A} {i : ℕ}
    (hx : HasLndOrder D x 1) (hy : HasLndOrder D y i) (hi : 1 < i) :
    x * D y - D x * y ≠ 0 := by
  intro he
  cases i with
  | zero => omega
  | succ n =>
    have h := congrArg (D^[n + 1]) (sub_eq_zero.mp he)
    have ht := lnd_top_product hx.2 (lndOrder_drop hy).2
    rw [Nat.add_comm 1 n, Nat.choose_one_right, ← Function.iterate_succ_apply] at ht
    rw [ht, lnd_iterate_mul_const D (show D (D x) = 0 from hx.2)] at h
    have hn : D x * (D^[n + 1]) y ≠ 0 := mul_ne_zero hx.1 hy.1
    have heq : (↑(n + 1) : A) = 1 := by
      apply mul_right_cancel₀ hn
      rw [one_mul]
      exact h
    have : n + 1 = 1 := Nat.cast_injective (R := A) (by rw [Nat.cast_one]; exact heq)
    omega

theorem cusp_reduced_identity {x y z : A} (hz : D z = 0) :
    reducedWronskian D (x ^ 2 * z) y = 2 * (x * z * (x * D y - D x * y)) := by
  simp only [reducedWronskian, D.leibniz, D.leibniz_pow, smul_eq_mul, nsmul_eq_mul, hz]
  ring

/-- The reduced Wronskian has order at most one more than y. -/
theorem cusp_reduced_bound {x y z : A} {i : ℕ}
    (hx : HasLndOrder D x 1) (hy : HasLndOrder D y i) (hz : D z = 0) :
    (D^[i + 1 + 1]) (reducedWronskian D (x ^ 2 * z) y) = 0 := by
  have hdx : D (D x) = 0 := hx.2
  have hw : (D^[i + 1]) (x * D y - D x * y) = 0 := by
    rw [lnd_iterate_sub, lnd_iterate_mul_const D hdx, hy.2, mul_zero, sub_zero]
    cases i with
    | zero =>
      rw [show D y = 0 from hy.2, mul_zero, lnd_iterate_zero]
    | succ r =>
      have ht := lnd_product_bound hx.2 (lndOrder_drop hy).2
      rw [Nat.add_comm 1 r] at ht
      exact ht
  have hxz : (D^[1 + 1]) (x * z) = 0 := by
    rw [mul_comm, lnd_iterate_mul_const D hz, hx.2, mul_zero]
  rw [cusp_reduced_identity hz, lnd_iterate_mul_const D (lnd_two_constant D),
    Nat.add_comm i 1, lnd_product_bound hxz hw, mul_zero]

end ZariskiCancellationCharZeroDimThree
