import ZariskiCancellationCharZeroDimThree.ZczDStableCountermodel
import ZariskiCancellationCharZeroDimThree.ZczDInvariantRing
import ZariskiCancellationCharZeroDimThree.ZczECylinder

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree.Danielewski

variable {k : Type} [Field k] [NeZero (2 : k)]

theorem cylinder_x (k : Type) [Field k] [NeZero (2 : k)] :
    cylinderField k (Polynomial.C (x k)) = Polynomial.C (x₂ k) := by
  change toSecondRing ((2 : k)⁻¹) (Charts.base (relation k 1) 0) = _
  simp only [toSecondRing, firstPoint_base, xyz_zero]
  rfl

theorem cylinder_z (k : Type) [Field k] [NeZero (2 : k)] :
    cylinderField k (Polynomial.C (z k)) = Polynomial.C (z₂ k) + Polynomial.C (x₂ k)*Polynomial.X := by
  change toSecondRing ((2 : k)⁻¹) (Charts.base (relation k 1) 2) = _
  simp only [toSecondRing, firstPoint_base, xyz_two, firstZ]
  rfl

/-- An explicit horizontal shear in the first trivialization, expressed in the second. -/
def movingCylinder (k : Type) [Field k] [NeZero (2 : k)] :
    Derivation k (Polynomial (A₂ k)) (Polynomial (A₂ k)) :=
  pushLnd (k := k) (A := Polynomial (A₁ k)) (B := Polynomial (A₂ k))
    (cylinderField k) (horizontalLnd (dY k))

theorem movingCylinder_isLND (k : Type) [Field k] [NeZero (2 : k)] :
    IsLND (k := k) (A := Polynomial (A₂ k)) (movingCylinder k) := by
  unfold movingCylinder
  exact pushLnd_isLND (k := k) (A := Polynomial (A₁ k)) (B := Polynomial (A₂ k))
    (cylinderField k) (horizontalLnd_isLND (dY_isLND k))

theorem movingCylinder_x (k : Type) [Field k] [NeZero (2 : k)] :
    movingCylinder k (Polynomial.C (x₂ k)) =
      2 * (Polynomial.C (z₂ k) + Polynomial.C (x₂ k)*Polynomial.X) := by
  rw [movingCylinder, ← cylinder_x, pushLnd_image (k := k) (A := Polynomial (A₁ k)) (B := Polynomial (A₂ k)), horizontalLnd_C, dY_on_x, map_mul,
    map_ofNat, map_mul, map_ofNat, cylinder_z, cylinder_x]

theorem movingCylinder_moves (k : Type) [Field k] [NeZero (2 : k)] :
    movingCylinder k (Polynomial.C (x₂ k)) ≠ 0 := by
  intro h
  rw [movingCylinder_x, ← cylinder_z, ← map_ofNat (cylinderField k) 2, ← map_mul,
    ← map_ofNat (Polynomial.C : A₁ k →+* Polynomial (A₁ k)) 2, ← map_mul] at h
  have hz := (cylinderField k).injective (h.trans (map_zero _).symm)
  have ha := Polynomial.C_injective (hz.trans (map_zero _).symm)
  have he := congrArg (pole k) ha
  rw [map_mul, map_ofNat, pole, point_z, mul_one, map_zero] at he
  exact two_ne_zero he

theorem x₂_not_in_cylinder_ML (k : Type) [Field k] [NeZero (2 : k)] :
    Polynomial.C (x₂ k) ∉ ML k (Polynomial (A₂ k)) :=
  fun h => movingCylinder_moves k (mem_ML.mp h _ (movingCylinder_isLND k))

theorem A₂_cylinder_ML_exp (k : Type) [Field k] [NeZero (2 : k)] :
    ML_exp k (Polynomial (A₂ k)) = ⊥ :=
  (ML_exp_bottom_iff (cylinderField k)).mp
    (ML_exp_cylinder_bot (ML_exp_A₁ (mul_inv_cancel₀ two_ne_zero)))

theorem A₂_cylinder_DK_exp (k : Type) [Field k] :
    DK_exp k (Polynomial (A₂ k)) = ⊤ := by
  let : IsDomain (A₂ k) := surface_domain k 2
  exact DK_exp_cylinder (shear₂_action k) (shear₂_moves k)

end ZariskiCancellationCharZeroDimThree.Danielewski
