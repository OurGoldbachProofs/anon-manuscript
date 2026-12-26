import AlgebraicLifting.LogConcave.Chamber

/-! Coordinates adapted to a supporting functional and the volume of
a prism in these coordinates. No orthogonality convention is needed. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.LogConcave

open MeasureTheory Measure Filter Topology Finset MixedVolume AlgebraicLifting.Convex
open scoped Pointwise
variable {n : ℕ} {ρ : Type}

abbrev FacetCoordinates (n : ℕ) := (ℝ × (Fin n → ℝ)) ≃ₗ[ℝ] (Fin (n+1) → ℝ)

theorem exists_facetCoordinates (L : (Fin (n+1) → ℝ) →ₗ[ℝ] ℝ) (hL : L ≠ 0) :
    ∃ e : FacetCoordinates n, ∀ t y, L (e (t,y)) = t := by
  have hs := LinearMap.surjective_iff_ne_zero.mpr hL
  obtain ⟨w,hw⟩ := hs 1
  have hd : Module.finrank ℝ (Fin n → ℝ) = Module.finrank ℝ L.ker := by
    have h := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hs,finrank_top,Module.finrank_self,
      Module.finrank_pi,Fintype.card_fin] at h
    rw [Module.finrank_pi,Fintype.card_fin]
    omega
  let B := LinearEquiv.ofFinrankEq _ _ hd
  let f := (LinearMap.toSpanSingleton ℝ _ w).coprod (L.ker.subtype.comp B.toLinearMap)
  have he (t : ℝ) (y : Fin n → ℝ) : L (f (t,y)) = t := by
    change L (t • w + (B y).val) = t
    rw [map_add,map_smul,hw,show L (B y).val = 0 from (B y).property]
    simp
  have hinj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨t,y⟩ hy
    have ht : t = 0 := by rw [← he t y,hy,map_zero]
    subst t
    change (0 : ℝ) • w + (B y).val = 0 at hy
    rw [zero_smul,zero_add] at hy
    exact Prod.ext rfl (B.injective (by change B y = B 0; rw [map_zero]; exact Subtype.ext hy))
  have hdim : Module.finrank ℝ (ℝ × (Fin n → ℝ)) = Module.finrank ℝ (Fin (n+1) → ℝ) := by
    simp [Module.finrank_prod,add_comm]
  exact ⟨LinearEquiv.ofBijective f
    ⟨hinj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩,he⟩

def facetFactor (e : FacetCoordinates n) : ℝ :=
  addHaarScalarFactor (volume.map e.symm) (volume.prod volume)

theorem facetFactor_pos (e : FacetCoordinates n) : 0 < facetFactor e := by
  have : IsAddHaarMeasure (volume.map e.symm) :=
    e.toContinuousLinearEquiv.symm.isAddHaarMeasure_map volume
  unfold facetFactor
  exact_mod_cast addHaarScalarFactor_pos_of_isAddHaarMeasure (volume.map e.symm) (volume.prod volume)

def prism (e : FacetCoordinates n) (z t : ℝ) (A : Set (Fin n → ℝ)) :=
  e.symm ⁻¹' (Set.Ioc z (z+t) ×ˢ A)

theorem prism_volume (e : FacetCoordinates n) (z : ℝ) {t : ℝ} (ht : 0 ≤ t)
    {A : Set (Fin n → ℝ)} (ha : IsCompact A) :
    volume.real (prism e z t A) = t * (facetFactor e * volume.real A) ∧
    volume (prism e z t A) ≠ ⊤ := by
  have : IsAddHaarMeasure (volume.map e.symm) :=
    e.toContinuousLinearEquiv.symm.isAddHaarMeasure_map volume
  have hc : Continuous e.symm := e.symm.toLinearMap.continuous_of_finiteDimensional
  let c := addHaarScalarFactor (volume.map e.symm) (volume.prod volume)
  have hv : volume (prism e z t A) = c • (ENNReal.ofReal t * volume A) := by
    rw [prism,← Measure.map_apply hc.measurable (measurableSet_Ioc.prod ha.measurableSet),
      isAddLeftInvariant_eq_smul (volume.map e.symm) (volume.prod volume), smul_apply,
      prod_prod,Real.volume_Ioc,add_sub_cancel_left]
  rw [Measure.real,hv,ENNReal.smul_def]
  change (((c : ENNReal) * (ENNReal.ofReal t * volume A)).toReal = t * ((c : ℝ) * volume.real A)) ∧ _
  refine ⟨?_,ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ha.measure_ne_top)⟩
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal ht,
    Measure.real,mul_left_comm]

def shiftedScale (A : Set (Fin n → ℝ)) (u : Fin n → ℝ) (a b : ℝ) :=
  (b • u) +ᵥ (a • A)

theorem shiftedScale_volume (A : Set (Fin n → ℝ)) (u : Fin n → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (b : ℝ) : volume.real (shiftedScale A u a b) = a ^ n * volume.real A := by
  rw [Measure.real,shiftedScale,measure_vadd,Measure.addHaar_smul_of_nonneg _ ha,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    Module.finrank_pi,Fintype.card_fin]
  rfl

theorem shiftedScale_compact {A : Set (Fin n → ℝ)} (ha : IsCompact A) (u : Fin n → ℝ)
    (a b : ℝ) : IsCompact (shiftedScale A u a b) :=
  (ha.smul a).image (continuous_const.add continuous_id)

end AlgebraicLifting.LogConcave
