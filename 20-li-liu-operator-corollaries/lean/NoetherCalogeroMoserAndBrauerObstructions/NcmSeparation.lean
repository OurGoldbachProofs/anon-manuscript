import NoetherCalogeroMoserAndBrauerObstructions.NcmLax

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

open Matrix
variable {ι K : Type*} [DecidableEq ι] [Field K]
variable [Fintype ι]

theorem spectral_translate (x : ι → K) :
    (spectral x - 1).charpoly = (spectral x).charpoly.comp (Polynomial.X + 1) := by
  simpa using charpoly_sub_scalar (spectral x) 1

theorem spectral_neg_charpoly (x : ι → K) :
    (-spectral x).charpoly = (spectral x).charpoly := by
  have h : (spectral x)ᵀ = -(diagonal x * lax x) := by
    rw [spectral, transpose_mul, lax_skew, diagonal_transpose, mul_neg]
  rw [← charpoly_transpose, transpose_neg, h, neg_neg, spectral, charpoly_mul_comm]

theorem spectral_minor (x : ι → K) (s : Finset ι) :
    (spectral x).submatrix (Subtype.val : s → ι) Subtype.val =
      spectral (fun i : s => x i) := by
  ext i j
  rw [submatrix_apply, spectral_entry, spectral_entry]

theorem spectral_product (x : ι → K) :
    (spectral x).det = (lax x).det * ∏ i, x i := by
  rw [spectral, det_mul, det_diagonal]

end NoetherCalogeroMoserAndBrauerObstructions
