import ZariskiCancellationCharZeroDimThree.ZczLWronskian

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] [IsDomain A] [CharZero A]
variable {D : Derivation k A A}

/-- A nonconstant d and a nonzero affine-linear N cannot satisfy
2 N d' = d N'. Differentiating at the exact order of d would force
twice that order to equal one. -/
theorem reducedWronskian_ne_zero {N d : A} {r : ℕ}
    (hn : N ≠ 0) (hN : D (D N) = 0) (hd : HasLndOrder D d (r + 1)) :
    reducedWronskian D N d ≠ 0 := by
  intro hw
  have he := sub_eq_zero.mp hw
  by_cases hz : D N = 0
  · rw [hz, zero_mul] at he
    have hd' := (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left two_ne_zero)).resolve_left hn
    exact (lndOrder_drop hd).1 (by rw [hd', lnd_iterate_zero])
  have he' := congrArg (D^[r + 1]) he
  have ht := lnd_top_product (m := 1) (a := N) hN (lndOrder_drop hd).2
  rw [Nat.add_comm 1 r, Nat.choose_one_right, ← Function.iterate_succ_apply] at ht
  rw [lnd_iterate_mul_const D (lnd_two_constant D), lnd_iterate_mul_const D hN, ht,
    ← mul_assoc] at he'
  have hm : D N * (D^[r + 1]) d ≠ 0 := mul_ne_zero hz hd.1
  have hc : 2 * (↑(r + 1) : A) = 1 := by
    apply mul_right_cancel₀ hm
    rw [one_mul]
    exact he'
  have heq : (2 : ℕ) * (r + 1) = 1 := Nat.cast_injective (R := A)
    (by rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, hc])
  omega

/-- The low order of the norm alone forces the cube factor to be fixed.
This does not require the nonsquare condition. -/
theorem lnd_fixes_cube (hD : IsLND D) {a b d : A}
    (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0) (hn : d ^ 2 + a ^ 2 * b ^ 3 ≠ 0)
    (hN : D (D (d ^ 2 + a ^ 2 * b ^ 3)) = 0) : D b = 0 := by
  obtain ⟨i, hi⟩ := exists_lndOrder hD ha
  obtain ⟨j, hj⟩ := exists_lndOrder hD hb
  obtain ⟨l, hl⟩ := exists_lndOrder hD hd
  have he := lndOrder_balance hi hj hl hN
  have hz : j = 0 := by
    cases l with
    | zero => omega
    | succ r =>
      have hm := lndOrder_multiple hD (lndOrder_product hi (lndOrder_power hj 2))
        (reducedWronskian_dvd D a b d) (reducedWronskian_ne_zero hn hN hl)
        (reducedWronskian_bound hN hl)
      omega
  subst j
  exact hj.2

end ZariskiCancellationCharZeroDimThree
