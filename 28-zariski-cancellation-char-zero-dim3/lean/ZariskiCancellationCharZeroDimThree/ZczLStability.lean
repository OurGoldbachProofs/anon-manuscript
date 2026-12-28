import ZariskiCancellationCharZeroDimThree.ZczLCylinder
import ZariskiCancellationCharZeroDimThree.ZczLAffine

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {k A : Type*} [Field k] [CharZero k] [CommRing A] [Algebra k A]

/-- In characteristic zero, the ordinary Makar-Limanov invariant of a
cylinder is contained in the pullback of the base invariant. -/
theorem ML_cylinder_le :
    ML k (Polynomial A) ≤ (ML k A).map Polynomial.CAlgHom := by
  intro p hp
  have h : p.derivative = 0 := mem_ML.mp hp _ verticalLnd_isLND
  have he := lnd_polynomial_constant k _ h
  exact ⟨p.coeff 0, cylinder_invariant_base (he ▸ hp), he.symm⟩

theorem ML_cylinder_bot (h : ML k A = ⊥) : ML k (Polynomial A) = ⊥ := by
  have he := ML_cylinder_le (k := k) (A := A)
  rw [h, Algebra.map_bot] at he
  exact bot_unique he

/-- Equality requires testing *all* actions on the cylinder, including
those that do not preserve its projection to the base. -/
theorem ML_stable_iff :
    ML k (Polynomial A) = (ML k A).map Polynomial.CAlgHom ↔
      ∀ a ∈ ML k A, ∀ D : Derivation k (Polynomial A) (Polynomial A),
        IsLND D → D (Polynomial.C a) = 0 := by
  constructor
  · intro he a ha D hd
    apply mem_ML.mp _ D hd
    rw [he]
    exact ⟨a, ha, rfl⟩
  · intro h
    apply le_antisymm ML_cylinder_le
    rintro _ ⟨a, ha, rfl⟩
    exact mem_ML.mpr (h a ha)

/-- Necessary movement if the cylinder is affine space. -/
theorem affine_cylinder_moves {σ : Type*} (e : Polynomial A ≃ₐ[k] MvPolynomial σ k)
    {a : A} (ha : a ∉ (⊥ : Subalgebra k A)) :
    ∃ D : Derivation k (Polynomial A) (Polynomial A), IsLND D ∧ D (Polynomial.C a) ≠ 0 := by
  by_contra! h
  have hm : Polynomial.C a ∈ ML k (Polynomial A) := mem_ML.mpr h
  rw [(ML_bot_iff_of_equiv e).mpr ML_polynomial, Algebra.mem_bot] at hm
  obtain ⟨b, hb⟩ := hm
  rw [Polynomial.algebraMap_apply] at hb
  exact ha (Algebra.mem_bot.mpr ⟨b, Polynomial.C_injective hb⟩)

/-- A single persistent nonscalar invariant suffices to exclude all
polynomial cylinders. -/
theorem cylinder_obstruction (σ : Type*) {a : A} (ha : a ∉ (⊥ : Subalgebra k A))
    (h : ∀ D : Derivation k (Polynomial A) (Polynomial A), IsLND D → D (Polynomial.C a) = 0) :
    ¬ Nonempty (Polynomial A ≃ₐ[k] MvPolynomial σ k) := by
  rintro ⟨e⟩
  obtain ⟨D, hd, hm⟩ := affine_cylinder_moves e ha
  exact hm (h D hd)

end ZariskiCancellationCharZeroDimThree
