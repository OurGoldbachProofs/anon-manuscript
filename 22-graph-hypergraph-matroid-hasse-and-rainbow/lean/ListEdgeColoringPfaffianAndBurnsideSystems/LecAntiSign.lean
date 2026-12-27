import ListEdgeColoringPfaffianAndBurnsideSystems.LecAntiBlocks

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Anti

variable {m p : ℕ}

def unitMod (p : ℕ) : ℤˣ →* ZMod p :=
  (Int.castRingHom (ZMod p)).toMonoidHom.comp (Units.coeHom ℤ)

theorem unitMod_val (p : ℕ) (u : ℤˣ) : unitMod p u = ((u : ℤ) : ZMod p) := rfl

theorem unitMod_sq (p : ℕ) (u : ℤˣ) : unitMod p u ^ 2 = 1 := by
  rw [← map_pow, Int.units_sq, map_one]

theorem block_sign (q : Blocks m) :
    Equiv.Perm.sign (permute q) = ∏ a, Equiv.Perm.sign (q.2 a) := by
  rw [permute, Equiv.Perm.sign_trans, Equiv.Perm.sign_prodCongrLeft,
    Equiv.Perm.sign_prodCongrRight, Finset.prod_const, Finset.card_univ, Fintype.card_bool,
    Int.units_sq, one_mul]

theorem encode_sign (d : I m ≃ Fin (2 * m)) (q : Blocks m) :
    Equiv.Perm.sign (encode d q) =
      Equiv.Perm.sign (anchor d) * ∏ a, Equiv.Perm.sign (q.2 a) := by
  rw [encode, Equiv.Perm.sign_trans, block_sign]

theorem bool_perm (e : Equiv.Perm Bool) : e = 1 ∨ e = Equiv.swap false true := by
  have hn := e.injective.ne (show false ≠ true by decide)
  cases hf : e false <;> cases ht : e true
  · exact (hn (hf.trans ht.symm)).elim
  · left
    apply Equiv.ext
    rintro (_ | _)
    · exact hf
    exact ht
  · right
    apply Equiv.ext
    rintro (_ | _)
    · exact hf
    exact ht
  exact (hn (hf.trans ht.symm)).elim

/-- Reversing a pair moves its true endpoint across opposite parity,
exactly compensating the transposition sign. -/
theorem pair_sign (p : ℕ) (a : Fin m) (e : Equiv.Perm Bool) :
    unitMod p (Equiv.Perm.sign e) *
      (-1 : ZMod p) ^ (2 * m - (mirror m (a, e true)).val) = (-1 : ZMod p) ^ (a.val + 1) := by
  rcases bool_perm e with rfl | rfl
  · rw [Equiv.Perm.sign_one, map_one, one_mul, Equiv.Perm.one_apply, mirror_right,
      show 2 * m - (2 * m - 1 - a.val) = a.val + 1 by omega]
  rw [Equiv.Perm.sign_swap (by decide), Equiv.swap_apply_right, mirror_left,
    unitMod_val, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
  have eq : 2 * m - a.val = 2 * (m - a.val) + a.val := by omega
  rw [eq, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_succ']

def basic (p : ℕ) (d : I m ≃ Fin (2 * m)) : ZMod p :=
  unitMod p (Equiv.Perm.sign (anchor d)) * ∏ a : Fin m, (-1 : ZMod p) ^ (a.val + 1)

theorem constant_contribution (p : ℕ) (d : I m ≃ Fin (2 * m)) (q : Blocks m) :
    ((Equiv.Perm.sign (encode d q) : ℤ) : ZMod p) *
      (∏ a : Fin m, (-1 : ZMod p) ^ (2 * m - (d (encode d q (a, true))).val)) = basic p d := by
  rw [← unitMod_val, encode_sign, map_mul, map_prod, mul_assoc, ← Finset.prod_mul_distrib]
  unfold basic
  congr 1
  rw [← Equiv.prod_comp q.1 (fun a => (-1 : ZMod p) ^ (a.val + 1))]
  apply Finset.prod_congr rfl
  intro a _
  rw [encode_apply]
  exact pair_sign p (q.1 a) (q.2 a)

theorem basic_nonzero [Fact p.Prime] (d : I m ≃ Fin (2 * m)) : basic p d ≠ 0 := by
  apply mul_ne_zero
  · intro h
    have hs := unitMod_sq p (Equiv.Perm.sign (anchor d))
    rw [h, pow_two, zero_mul] at hs
    exact zero_ne_one hs
  exact Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)

end Lec.Anti
