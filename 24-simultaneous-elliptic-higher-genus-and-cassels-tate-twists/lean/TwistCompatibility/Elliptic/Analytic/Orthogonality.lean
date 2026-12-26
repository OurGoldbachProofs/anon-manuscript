import TwistCompatibility.Elliptic.Analytic.ResidueLabels

noncomputable section
namespace TwistCompatibility.Elliptic.Analytic
open Finset
open scoped Classical

abbrev Spectrum (S : Finset ℕ) := Label S →* ℂˣ

variable {S : Finset ℕ}

def liftChar (hs : OddSupport S) (ψ : Spectrum S) : DirichletCharacter ℂ (modulus S) :=
  MulChar.ofUnitHom (ψ.comp (readLabel hs))

theorem lift_is_principal (hs : OddSupport S) (ψ : Spectrum S) :
    liftChar hs ψ = 1 ↔ ψ = 1 := by
  constructor
  · intro h
    ext a
    obtain ⟨u, rfl⟩ := label_onto hs a
    have e := DFunLike.congr_fun h (u : ZMod (modulus S))
    rw [liftChar, MulChar.ofUnitHom_coe, MonoidHom.comp_apply, MulChar.one_apply_coe] at e
    exact e
  rintro rfl
  apply MulChar.ext
  intro u
  rw [liftChar, MulChar.ofUnitHom_coe, MonoidHom.comp_apply, MulChar.one_apply_coe]
  rfl

theorem real_sign (ψ : Spectrum S) (a : Label S) :
    (ψ a : ℂ) = 1 ∨ (ψ a : ℂ) = -1 := by
  apply sq_eq_one_iff.mp
  rw [← Units.val_pow_eq_pow_val, ← map_pow, label_square, map_one, Units.val_one]

theorem real_character (hs : OddSupport S) (ψ : Spectrum S) (q : ZMod (modulus S)) :
    liftChar hs ψ q = 0 ∨ liftChar hs ψ q = 1 ∨ liftChar hs ψ q = -1 := by
  by_cases h : IsUnit q
  · obtain ⟨u, rfl⟩ := h
    right
    rw [liftChar, MulChar.ofUnitHom_coe, MonoidHom.comp_apply]
    exact real_sign _ _
  exact Or.inl (MulChar.map_nonunit _ h)

def coefficient (a : Label S) (ψ : Spectrum S) : ℂ :=
  (ψ a⁻¹ : ℂ) / (4 * 2 ^ S.card)

theorem trivial_coeff (a : Label S) : coefficient a 1 = 1 / (4 * 2 ^ S.card) := by
  rfl

variable [Fintype (Spectrum S)]

theorem spectrum_card (S : Finset ℕ) [Fintype (Spectrum S)] :
    Fintype.card (Spectrum S) = 4 * 2 ^ S.card := by
  rw [← Nat.card_eq_fintype_card, CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity,
    Nat.card_eq_fintype_card, label_card]

theorem coefficient_mass (a : Label S) : ∑ ψ : Spectrum S, ‖coefficient a ψ‖ = 1 := by
  have h (ψ : Spectrum S) : ‖coefficient a ψ‖ = 1 / (4 * 2 ^ S.card : ℝ) := by
    rw [coefficient, norm_div]
    rcases real_sign ψ a⁻¹ with he | he <;> rw [he] <;> simp
  simp only [h, sum_const, card_univ, spectrum_card, nsmul_eq_mul, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  field_simp

theorem fourier_zero {a : Label S} (ha : a ≠ 1) :
    ∑ ψ : Spectrum S, (ψ a : ℂ) = 0 := by
  obtain ⟨φ, hφ⟩ :=
    CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (Label S) ℂ ha
  refine eq_zero_of_mul_eq_self_left (show (φ a : ℂ) ≠ 1 from fun he => hφ (Units.ext he)) ?_
  rw [mul_sum]
  exact Fintype.sum_bijective _ (Group.mulLeft_bijective φ) _ _ (fun ψ => rfl)

theorem fourier_delta (a b : Label S) :
    ∑ ψ : Spectrum S, coefficient a ψ * (ψ b : ℂ) = if b = a then 1 else 0 := by
  have h (ψ : Spectrum S) : coefficient a ψ * (ψ b : ℂ) =
      (ψ (a⁻¹ * b) : ℂ) / (4 * 2 ^ S.card) := by
    rw [coefficient, map_mul, Units.val_mul, div_mul_eq_mul_div]
  simp only [h, ← sum_div]
  split
  · subst b
    simp only [inv_mul_cancel, map_one, Units.val_one, sum_const, card_univ, spectrum_card,
      nsmul_eq_mul, mul_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact div_self (mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num)))
  rename_i hb
  rw [fourier_zero (show a⁻¹ * b ≠ 1 from fun he => hb (inv_mul_eq_one.mp he).symm), zero_div]

/-- The expansion includes bad primes, where all the characters vanish. -/
theorem indicator (hs : OddSupport S) (a : Label S) (q : ℕ) :
    ∑ ψ : Spectrum S, coefficient a ψ * liftChar hs ψ q =
      if matchesClass hs a q then 1 else 0 := by
  by_cases h : IsUnit (q : ZMod (modulus S))
  · let u := h.unit
    have hm : matchesClass hs a q ↔ readLabel hs u = a := by
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact congrArg _ (Units.ext (h.unit_spec.trans hv.symm))
      exact fun he => ⟨u, h.unit_spec, he⟩
    rw [if_congr hm rfl rfl, ← fourier_delta]
    apply sum_congr rfl
    intro ψ _
    rw [← h.unit_spec, liftChar, MulChar.ofUnitHom_coe, MonoidHom.comp_apply]
  have hm : ¬ matchesClass hs a q := fun ⟨u, hu, _⟩ => h (hu ▸ u.isUnit)
  simp [MulChar.map_nonunit _ h, hm]

end TwistCompatibility.Elliptic.Analytic
