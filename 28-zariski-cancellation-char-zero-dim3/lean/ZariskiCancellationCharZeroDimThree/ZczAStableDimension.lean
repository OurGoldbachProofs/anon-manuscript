import ZariskiCancellationCharZeroDimThree.ZczADimension

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A]
variable {r n : ℕ}

/-- Recover Noetherianity from a cylinder with any finite number of variables. -/
theorem aeh_stable_noetherian
    (e : MvPolynomial (Fin r) A ≃ₐ[k] MvPolynomial (Fin n) k) : IsNoetherianRing A := by
  let : IsNoetherianRing (MvPolynomial (Fin r) A) :=
    isNoetherianRing_of_ringEquiv _ e.symm.toRingEquiv
  exact isNoetherianRing_of_surjective _ _ (MvPolynomial.constantCoeff (σ := Fin r))
    (fun a => ⟨MvPolynomial.C a, MvPolynomial.constantCoeff_C _ _⟩)

/-- The full stable dimension formula, including the case of zero extra variables. -/
theorem aeh_stable_dimension
    (e : MvPolynomial (Fin r) A ≃ₐ[k] MvPolynomial (Fin (n + r)) k) :
    ringKrullDim A = n := by
  have : IsNoetherianRing A := aeh_stable_noetherian e
  have h := e.toRingEquiv.ringKrullDim
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, Nat.card_fin, Nat.card_fin, Nat.cast_add] at h
  have hd : ringKrullDim A ≠ ⊥ := by
    intro hd
    rw [hd, WithBot.bot_add, ← WithBot.coe_natCast, ← WithBot.coe_natCast,
      ← WithBot.coe_add] at h
    exact WithBot.coe_ne_bot h.symm
  obtain ⟨m, hm⟩ := WithBot.ne_bot_iff_exists.mp hd
  rw [← hm, ← WithBot.coe_natCast, ← WithBot.coe_natCast, ← WithBot.coe_add,
    ← WithBot.coe_add, WithBot.coe_inj] at h
  rw [← hm, ← WithBot.coe_natCast, WithBot.coe_inj]
  have hr : (r : ℕ∞) ≠ ⊤ := ENat.natCast_ne_top r
  exact le_antisymm ((ENat.add_le_add_iff_right hr).mp h.le)
    ((ENat.add_le_add_iff_right hr).mp h.ge)

end ZariskiCancellationCharZeroDimThree
