import NoetherCalogeroMoserAndBrauerObstructions.NcmCRationalEmbedding

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions.Cyclic

noncomputable section

open IntermediateField

variable (L : Type*) [Field L] [Algebra ℚ L]

open MvPolynomial

variable [FiniteDimensional ℚ L] [IsGalois ℚ L]

theorem rationalCoefficients (p : MvPolynomial (Fin 8) L)
    (hp : ∀ σ : L ≃ₐ[ℚ] L, coeffAct L σ (algebraMap _ (RationalField L 8) p) =
      algebraMap _ (RationalField L 8) p) :
    algebraMap _ (RationalField L 8) p ∈ Set.range (rationalEmbedding L) := by
  have hr : p ∈ Set.range (MvPolynomial.map (algebraMap ℚ L)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_coeffs_iff.mp ha
    apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    have h := hp σ
    rw [coeffAct_poly] at h
    have h' := (IsFractionRing.injective _ _ h)
    exact (MvPolynomial.coeff_map _ p i).symm.trans (congrArg (fun q : MvPolynomial (Fin 8) L => q.coeff i) h')
  obtain ⟨q,rfl⟩ := hr
  exact ⟨_,rationalEmbedding_poly L q⟩

theorem rationalOfFixed (x : RationalField L 8) (h : ∀ σ, coeffAct L σ x = x) :
    x ∈ Set.range (rationalEmbedding L) := by
  classical
  let A := MvPolynomial (Fin 8) L
  let ι := algebraMap A (RationalField L 8)
  have hinj : Function.Injective ι := IsFractionRing.injective _ _
  let _ := Fintype.ofFinite (L ≃ₐ[ℚ] L)
  obtain ⟨p,q,hq,hpq⟩ := IsFractionRing.div_surjective A x
  have hne : ι q ≠ 0 := (map_ne_zero_iff ι hinj).mpr (nonZeroDivisors.ne_zero hq)
  let f := fun σ : L ≃ₐ[ℚ] L => MvPolynomial.map σ.toRingEquiv.toRingHom q
  let D := ∏ σ, f σ
  have hmap : ι D = ∏ σ, coeffAct L σ (ι q) := by
    rw [show ι D = ∏ σ, ι (f σ) from map_prod _ _ _]
    exact Finset.prod_congr rfl fun σ _ => (coeffAct_poly L σ q).symm
  have hD : ι D ≠ 0 := by
    rw [hmap]
    exact Finset.prod_ne_zero_iff.mpr fun σ _ =>
      (map_ne_zero_iff _ (coeffAct L σ).injective).mpr hne
  have hfix (σ : L ≃ₐ[ℚ] L) : coeffAct L σ (ι D) = ι D := by
    rw [hmap,map_prod]
    exact Fintype.prod_equiv (Equiv.mulLeft σ) _ _ fun τ => (coeffAct_mul L σ τ _).symm
  have hdiv : q ∣ D := by
    have hd := Finset.dvd_prod_of_mem f (Finset.mem_univ 1)
    have he : f 1 = q := hinj ((coeffAct_poly L 1 q).symm.trans (coeffAct_one L _))
    rwa [he] at hd
  obtain ⟨r,hr⟩ := hdiv
  have hnum : ι (p*r) = x * ι D := by
    rw [hr, map_mul, map_mul, ← mul_assoc, (eq_div_iff hne).mp hpq.symm]
  have hnumfix (σ : L ≃ₐ[ℚ] L) : coeffAct L σ (ι (p*r)) = ι (p*r) := by
    rw [hnum,map_mul,h,hfix]
  obtain ⟨a,ha⟩ := rationalCoefficients L _ hnumfix
  obtain ⟨b,hb⟩ := rationalCoefficients L _ hfix
  change rationalEmbedding L a = ι (p*r) at ha
  change rationalEmbedding L b = ι D at hb
  exact ⟨a/b, by rw [map_div₀,ha,hb,hnum,mul_div_cancel_right₀ _ hD]⟩

end

end NoetherCalogeroMoserAndBrauerObstructions.Cyclic
