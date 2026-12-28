import ZariskiCancellationCharZeroDimThree.ZczLWronskianNonzero

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] [IsDomain A] [CharZero A]
variable {D : Derivation k A A}

/-- Collision of the leading derivatives of a binary form. In particular
the form cannot be anisotropic when the two orders are positive. -/
theorem lnd_norm_collision {a b d : A} {m : ℕ} (hm : m ≠ 0)
    (ha : HasLndOrder D a m) (hd : HasLndOrder D d m) (hb : D b = 0)
    (hN : D (D (d ^ 2 + a ^ 2 * b ^ 3)) = 0) :
    ((D^[m]) d) ^ 2 + ((D^[m]) a) ^ 2 * b ^ 3 = 0 := by
  have h3 : D (b ^ 3) = 0 := by rw [D.leibniz_pow, hb, smul_zero, smul_zero]
  have hk : (D^[2]) (d ^ 2 + a ^ 2 * b ^ 3) = 0 := hN
  have he := lnd_kill_later hk (show 2 ≤ m + m by omega)
  rw [lnd_iterate_add, sq, lnd_top_product hd.2 hd.2, mul_comm (a ^ 2),
    lnd_iterate_mul_const D h3, sq, lnd_top_product ha.2 ha.2] at he
  have hc : ((m + m).choose m : A) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right m m)).ne'
  apply mul_left_cancel₀ hc
  rw [mul_zero]
  exact Eq.trans (by ring) he

/-- A direct derivation-ring proof of the norm obstruction in Chitayat,
Proposition 7.9. The key step is Wronskian divisibility, avoiding
factorization over the algebraic closure and exponential series. -/
theorem lnd_norm_rigidity (hD : IsLND D) {a b d : A}
    (ha : a ≠ 0) (hd : d ≠ 0)
    (han : ∀ x y : A, y ≠ 0 → x ^ 2 + y ^ 2 * b ^ 3 ≠ 0)
    (hN : D (D (d ^ 2 + a ^ 2 * b ^ 3)) = 0) :
    D a = 0 ∧ D d = 0 ∧ D b = 0 := by
  have hb : b ≠ 0 := by
    intro he
    exact han 0 1 one_ne_zero (by rw [he]; ring)
  have hfix := lnd_fixes_cube hD ha hb hd (han d a ha) hN
  obtain ⟨i, hi⟩ := exists_lndOrder hD ha
  obtain ⟨l, hl⟩ := exists_lndOrder hD hd
  have he := lndOrder_balance hi (show HasLndOrder D b 0 from ⟨hb, hfix⟩) hl hN
  have hil : i = l := by omega
  subst l
  have hzero : i = 0 := by
    by_contra hx
    exact han _ _ hi.1 (lnd_norm_collision hx hi hl hfix hN)
  subst i
  exact ⟨hi.2, hl.2, hfix⟩

end ZariskiCancellationCharZeroDimThree
