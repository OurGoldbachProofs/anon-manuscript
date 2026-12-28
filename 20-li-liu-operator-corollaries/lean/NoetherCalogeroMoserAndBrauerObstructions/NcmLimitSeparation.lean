import NoetherCalogeroMoserAndBrauerObstructions.NcmDegeneration
import NoetherCalogeroMoserAndBrauerObstructions.NcmSpectralResultant

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

open Matrix Polynomial
variable (k : Type*) [Field k] (n : ℕ)

theorem limit_polynomial : (limitMatrix k n).charpoly = X ^ n := by
  have h : (limitMatrix k n)ᵀ.IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    simp [limitMatrix, not_lt.mpr hij.le]
  rw [← charpoly_transpose, charpoly_of_isUpperTriangular _ h]
  simp [limitMatrix]

theorem limit_separator : separationTest (limitMatrix k n) ≠ 0 := by
  have ht : (limitMatrix k n - 1).charpoly = (X + 1 : k[X]) ^ n := by
    simpa [limit_polynomial] using charpoly_sub_scalar (limitMatrix k n) 1
  rw [separated_iff, limit_polynomial, ht]
  have hc : IsCoprime (X : k[X]) (X + 1) := ⟨-1,1, by ring⟩
  exact hc.pow

theorem generic_separation :
    IsCoprime (spectral (rootVar k n)).charpoly (spectral (rootVar k n) - 1).charpoly := by
  have h := specializes_nonzero (stepRatio k n) (ratio_independent k n)
    (separationTest (familyMatrix k n))
  rw [separation_map, separation_map, generic_family, special_family] at h
  exact (separated_iff _).mp (h (limit_separator k n))

end NoetherCalogeroMoserAndBrauerObstructions
