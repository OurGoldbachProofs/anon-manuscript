import NoetherCalogeroMoserAndBrauerObstructions.NcmPrimeLabels

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

noncomputable section
open Associates
open scoped Classical
variable {A : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
variable {F : Type*} [Field F] [Algebra A F] [IsFractionRing A F]

theorem polynomialDiv_map (f : A ≃+* A) (a : A) (ha : a ≠ 0) (i : PrimeLabel A) :
    polynomialDiv (f a) (labelEquiv f i) = polynomialDiv a i := by
  induction a using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (ha rfl).elim
  | h₂ a h => rw [polynomialDiv_unit h, polynomialDiv_unit (h.map f)]; rfl
  | h₃ a p h hp ih =>
    rw [map_mul, polynomialDiv_mul hp.ne_zero h, polynomialDiv_mul
      ((map_ne_zero_iff _ f.injective).mpr hp.ne_zero) ((map_ne_zero_iff _ f.injective).mpr h),
      Finsupp.add_apply, Finsupp.add_apply, ih h, polynomialDiv_prime hp.irreducible,
      polynomialDiv_prime ((MulEquiv.irreducible_iff f).mpr hp.irreducible)]
    have he : primeLabel ((MulEquiv.irreducible_iff f).mpr hp.irreducible) =
        labelEquiv f (primeLabel hp.irreducible) := rfl
    simp only [he, Finsupp.single_apply, Equiv.apply_eq_iff_eq]

theorem fractionDiv_map (f : A ≃+* A) (g : F ≃+* F)
    (h : ∀ p : A, g (algebraMap A F p) = algebraMap A F (f p)) {x : F}
    (hx : x ≠ 0) (i : PrimeLabel A) :
    fractionDiv A (g x) (labelEquiv f i) = fractionDiv A x i := by
  obtain ⟨a,b,ha,hb,rfl⟩ := fraction_presentation A hx
  rw [map_div₀, h, h, fractionDiv_spec A ((map_ne_zero_iff _ f.injective).mpr ha)
    ((map_ne_zero_iff _ f.injective).mpr hb), fractionDiv_spec A ha hb, Finsupp.sub_apply,
    Finsupp.sub_apply, polynomialDiv_map f a ha, polynomialDiv_map f b hb]

end

end NoetherCalogeroMoserAndBrauerObstructions
