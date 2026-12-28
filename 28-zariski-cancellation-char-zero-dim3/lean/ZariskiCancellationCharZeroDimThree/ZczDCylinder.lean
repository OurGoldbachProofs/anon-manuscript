import ZariskiCancellationCharZeroDimThree.ZczDSubstitution

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree.Danielewski

variable {k : Type} [CommRing k]

theorem extCylinder {n : ℕ} {R : Type} [CommRing R] [Algebra k R]
    {f g : Polynomial (Surface k n) →ₐ[k] R}
    (hx : f (Charts.base (relation k n) 0) = g (Charts.base (relation k n) 0))
    (hy : f (Charts.base (relation k n) 1) = g (Charts.base (relation k n) 1))
    (hz : f (Charts.base (relation k n) 2) = g (Charts.base (relation k n) 2))
    (ht : f Polynomial.X = g Polynomial.X) : f = g :=
  Polynomial.algHom_ext' (extSurface (f := f.comp Polynomial.CAlgHom)
    (g := g.comp Polynomial.CAlgHom) hx hy hz) ht

theorem second_after_first (c : k) (hc : 2*c = 1) :
    (toSecondRing c).comp (toFirstRing c hc) = AlgHom.id k (Polynomial (A₂ k)) := by
  have h2 := half_map c hc (Polynomial (A₂ k))
  have h := base_eq k 2
  refine extCylinder (k := k) (R := Polynomial (A₂ k)) (n := 2) (f := (toSecondRing c).comp (toFirstRing c hc))
    (g := AlgHom.id k _) ?_ ?_ ?_ ?_
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, toFirstRing, toSecondRing,
      secondPoint_base, xyz_zero, firstPoint_base]
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, toFirstRing, secondPoint_base, xyz_one]
    erw [map_secondY (k := k) (R := Polynomial (A₁ k)) (S := Polynomial (A₂ k)) (toSecondRing c), AlgHom.commutes]
    simp only [toSecondRing, firstPoint_base, firstPoint_X, xyz_zero, xyz_one, xyz_two]
    exact second_first_Y h2 h Polynomial.X
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, toFirstRing, secondPoint_base, xyz_two]
    erw [map_secondZ (k := k) (R := Polynomial (A₁ k)) (S := Polynomial (A₂ k)) (toSecondRing c), AlgHom.commutes]
    simp only [toSecondRing, firstPoint_base, firstPoint_X, xyz_zero, xyz_one, xyz_two]
    exact second_first_Z h2 h Polynomial.X
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, toFirstRing, secondPoint_X]
    erw [map_secondT (k := k) (R := Polynomial (A₁ k)) (S := Polynomial (A₂ k)) (toSecondRing c), AlgHom.commutes]
    simp only [toSecondRing, firstPoint_base, firstPoint_X, xyz_zero, xyz_one, xyz_two]
    exact second_first_T h2 h Polynomial.X

theorem first_after_second (c : k) (hc : 2*c = 1) :
    (toFirstRing c hc).comp (toSecondRing c) = AlgHom.id k (Polynomial (A₁ k)) := by
  have h2 := half_map c hc (Polynomial (A₁ k))
  have h := first_base_eq k
  refine extCylinder (k := k) (R := Polynomial (A₁ k)) (n := 1) (f := (toFirstRing c hc).comp (toSecondRing c))
    (g := AlgHom.id k _) ?_ ?_ ?_ ?_
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, toFirstRing, toSecondRing,
      firstPoint_base, xyz_zero, secondPoint_base]
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, toSecondRing, firstPoint_base, xyz_one]
    erw [map_firstY (k := k) (R := Polynomial (A₂ k)) (S := Polynomial (A₁ k)) (toFirstRing c hc)]
    simp only [toFirstRing, secondPoint_base, secondPoint_X, xyz_zero, xyz_one, xyz_two]
    exact first_second_Y h2 h Polynomial.X
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, toSecondRing, firstPoint_base, xyz_two]
    erw [map_firstZ (k := k) (R := Polynomial (A₂ k)) (S := Polynomial (A₁ k)) (toFirstRing c hc)]
    simp only [toFirstRing, secondPoint_base, secondPoint_X, xyz_zero, xyz_two]
    exact first_second_Z _ _ _ _ _
  · simp only [AlgHom.comp_apply, AlgHom.id_apply, toSecondRing, firstPoint_X]
    erw [map_firstT (k := k) (R := Polynomial (A₂ k)) (S := Polynomial (A₁ k)) (toFirstRing c hc), AlgHom.commutes]
    simp only [toFirstRing, secondPoint_base, secondPoint_X, xyz_zero, xyz_one, xyz_two]
    exact first_second_T h2 h Polynomial.X

/-- The two Danielewski cylinders are isomorphic over any ring where two is invertible. -/
def cylinderEquiv (c : k) (hc : 2*c = 1) : Polynomial (A₁ k) ≃ₐ[k] Polynomial (A₂ k) :=
  AlgEquiv.ofAlgHom (toSecondRing c) (toFirstRing c hc) (second_after_first c hc)
    (first_after_second c hc)

end ZariskiCancellationCharZeroDimThree.Danielewski
