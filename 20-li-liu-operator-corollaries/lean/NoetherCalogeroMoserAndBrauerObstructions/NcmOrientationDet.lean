import NoetherCalogeroMoserAndBrauerObstructions.NcmLimitSeparation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

open Matrix
variable {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}

noncomputable def orientDet (A : Matrix (Fin n) (Fin n) R) : R :=
  (1 - (2 : R) • A).det

theorem map_orientDet (f : R →+* S) (A : Matrix (Fin n) (Fin n) R) :
    f (orientDet A) = orientDet (A.map f) := by
  unfold orientDet
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.one_apply, apply_ite f, map_ofNat]

variable (k : Type*) [Field k] (m : ℕ)

theorem limit_orientation : orientDet (limitMatrix k m) = 1 := by
  have h : (1 - (2 : k) • limitMatrix k m).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    simp [limitMatrix, hij.ne, not_lt.mpr hij.le]
  rw [orientDet, det_of_isLowerTriangular _ h]
  simp [limitMatrix]

theorem orientation_nonzero : orientDet (spectral (rootVar k m)) ≠ 0 := by
  have h := specializes_nonzero (stepRatio k m) (ratio_independent k m)
    (orientDet (familyMatrix k m))
  rw [map_orientDet, map_orientDet, generic_family, special_family, limit_orientation] at h
  exact h one_ne_zero

end NoetherCalogeroMoserAndBrauerObstructions
