import ZariskiCancellationCharZeroDimThree.ZczACylinder

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A]

/-- Cancelling one finite step in the dimension formula also excludes empty
and infinite dimension. -/
theorem aeh_cancel_step {d : WithBot ℕ∞} {n : ℕ}
    (h : d + 1 = (n : WithBot ℕ∞) + 1) : d = n := by
  have hd : d ≠ ⊥ := by
    intro hd
    rw [hd, WithBot.bot_add, ← WithBot.coe_one, ← WithBot.coe_natCast, ← WithBot.coe_add] at h
    exact WithBot.coe_ne_bot h.symm
  obtain ⟨m, rfl⟩ := WithBot.ne_bot_iff_exists.mp hd
  rw [← WithBot.coe_natCast, ← WithBot.coe_one, ← WithBot.coe_add, ← WithBot.coe_add,
    WithBot.coe_inj] at h
  rw [← WithBot.coe_natCast, WithBot.coe_inj]
  exact le_antisymm ((ENat.add_le_add_iff_right ENat.one_ne_top).mp h.le)
    ((ENat.add_le_add_iff_right ENat.one_ne_top).mp h.ge)

/-- Over an arbitrary field the base of a polynomial cylinder has the expected dimension. -/
theorem aeh_dimension {n : ℕ} (e : Polynomial A ≃ₐ[k] MvPolynomial (Fin (n + 1)) k) :
    ringKrullDim A = n := by
  have : IsNoetherianRing A := aeh_noetherian e
  apply aeh_cancel_step
  rw [← Polynomial.ringKrullDim_of_isNoetherianRing, e.toRingEquiv.ringKrullDim,
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      zero_add, Nat.card_fin, Nat.cast_add, Nat.cast_one]

end ZariskiCancellationCharZeroDimThree
