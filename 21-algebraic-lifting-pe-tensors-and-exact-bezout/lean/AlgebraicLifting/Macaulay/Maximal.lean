import AlgebraicLifting.Macaulay.Replacement

/-! Every maximal minor is divisible by the universal resultant, before specialization. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace AlgebraicLifting.Macaulay

open MvPolynomial Matrix Finset

variable {n : ℕ} {d : Fin n → ℕ} {R : Type*} [CommRing R]

set_option synthInstance.maxSize 1024

theorem odd_omit (k : Fin n) {f g : Fin n → Form n R} (he : ∀ i, i ≠ k → f i = g i) :
    tiled d (putLast k) true f = tiled d (putLast k) true g := by
  ext s t
  have hn : first (putLast k) (row t) ≠ k := by
    intro h
    have hl := first_le (putLast k) (last_mem (putLast k) (row t))
    rw [h] at hl
    exact (first_ne_last _ _).mpr (has_mark t (fun h _ => odd_nonempty t h))
      (h.trans ((putLast k).injective (le_antisymm hl (putLast_max _ _))))
  simp only [tiled,matrixFor,of_apply,entry,he _ hn]

theorem auxiliary_primitive {p : CoefRing d} (h : ∀ o, p ∣ auxiliaryFactor d o) : IsUnit p := by
  refine family_primitive (A := auxiliaryFactor d) ?_ (fun o => tiled_ne d o true) ?_ h
  · refine family_excludes ?_
    intro k φ he
    rw [auxiliaryFactor,RingHom.map_det,RingHom.mapMatrix_apply,map_tiled,odd_omit k he]
  rw [auxiliaryFactor,RingHom.map_det,RingHom.mapMatrix_apply,map_tiled,
    specialize_forms (powers_hom d),tiled_powers,det_one]

theorem universal_ne (hd : ∀ i, 0 < d i) : universalRes d hd ≠ 0 := by
  have hh := tiled_ne d 1 false
  rw [even_tiles,matrix_formula hd] at hh
  exact right_ne_zero_of_mul (left_ne_zero_of_mul hh)

theorem universal_dvd_minor (hd : ∀ i, 0 < d i) (c : Rows d → Flag d true) :
    universalRes d hd ∣ ((columns d (genericForm d)).submatrix id c).det := by
  obtain ⟨a,b,u,hcop,ha,hb⟩ := UniqueFactorizationMonoid.exists_reduced_factors'
    ((columns d (genericForm d)).submatrix id c).det (universalRes d hd) (universal_ne hd)
  have hu : u ≠ 0 := left_ne_zero_of_mul (hb ▸ universal_ne hd)
  have hunit : IsUnit b := by
    apply auxiliary_primitive
    intro o
    have hh := scaled_dvd hd o c
    rw [← ha,← hb,mul_assoc] at hh
    exact hcop.symm.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left hu).mp hh)
  rw [← ha,← hb]
  exact mul_dvd_mul_left u hunit.dvd

theorem map_columns {S : Type*} [CommRing S] (φ : R →+* S) (d : Fin n → ℕ)
    (f : Fin n → Form n R) :
    (columns d f).map φ = columns d (fun i => MvPolynomial.map φ (f i)) := by
  ext p q
  simp only [columns,submatrix_apply,differential,of_apply,Matrix.map_apply,map_sum,boundaryStep,
    apply_ite φ,orientation,map_mul,map_zero,map_pow,map_neg,map_one,entry,← coeff_map,map_monomial]

theorem resultant_dvd_minor (hd : ∀ i, 0 < d i) {f : Fin n → Form n R}
    (hf : ∀ i, (f i).IsHomogeneous (d i)) (c : Rows d → Flag d true) :
    macaulayResN d hd f ∣ ((columns d f).submatrix id c).det := by
  have h := map_dvd (specialize d f) (universal_dvd_minor hd c)
  rw [RingHom.map_det_submatrix,map_columns,specialize_forms hf] at h
  exact h

end AlgebraicLifting.Macaulay
