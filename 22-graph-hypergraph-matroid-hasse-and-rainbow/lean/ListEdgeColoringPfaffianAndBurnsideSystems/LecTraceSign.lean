import ListEdgeColoringPfaffianAndBurnsideSystems.LecTraceSignRows

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Layers


variable {p : ℕ} [NeZero p]

theorem weight_encode (ho : Odd p) (σ : FixedZero p) (d t : F p) (f g : Starter p) :
    weight (encode (σ,d,t,f,g)).val =
      (Equiv.Perm.sign (reverseLayers p) : ℤ) * sgn f * sgn g := by
  rw [weight, Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
  simp only [row_encode, dataRow, ← Units.val_mul, paired_rows_sign ho,
    Finset.prod_const, Finset.card_univ, ZMod.card, ← Units.val_pow_eq_pow_val,
    unit_pow_odd ho]
  rfl

def fixedTranslate : FixedZero p × F p ≃ Equiv.Perm (F p) where
  toFun z := z.1.val.trans (Equiv.addLeft z.2)
  invFun σ := (⟨σ.trans (Equiv.addLeft (-(σ 0))),by simp⟩,σ 0)
  left_inv := by
    rintro ⟨σ,a⟩
    apply Prod.ext
    · apply Subtype.ext
      apply Equiv.ext
      intro x
      simp [σ.property]
    · simp [σ.property]
  right_inv := by
    intro σ
    apply Equiv.ext
    intro x
    simp

theorem card_fixedZero : Fintype.card (FixedZero p) = (p - 1).factorial := by
  have h := Fintype.card_congr (fixedTranslate (p := p))
  rw [Fintype.card_prod, Fintype.card_perm, ZMod.card] at h
  apply Nat.eq_of_mul_eq_mul_right (NeZero.pos p)
  rw [h, mul_comm]
  exact (Nat.mul_factorial_pred (NeZero.ne p)).symm

end Lec.Layers

