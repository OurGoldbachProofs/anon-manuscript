import NoetherCalogeroMoserAndBrauerObstructions.NcmLax

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

open Matrix
variable {ι K : Type*} [DecidableEq ι] [Field K]
variable [Fintype ι]

theorem spectral_dilation (x : ι → K) (a : K) (ha : a ≠ 0) :
    spectral (fun i => a * x i) = spectral x := by
  ext i j
  rw [spectral_entry, spectral_entry, ← mul_sub, mul_div_mul_left _ _ ha]

theorem spectral_negation (x : ι → K) : spectral (-x) = spectral x := by
  change spectral (fun i => -x i) = spectral x
  simpa using spectral_dilation x (-1) (neg_ne_zero.mpr one_ne_zero)

theorem spectral_inversion (x : ι → K) (h : ∀ i, x i ≠ 0) :
    spectral (fun i => (x i)⁻¹) = (spectral x)ᵀ := by
  ext i j
  rw [transpose_apply, spectral_entry, spectral_entry, inv_sub_inv (h i) (h j),
      div_div_eq_mul_div, mul_left_comm, inv_mul_cancel₀ (h j), mul_one]

theorem spectral_inversion_coeff (x : ι → K) (h : ∀ i, x i ≠ 0) :
    (spectral (fun i => (x i)⁻¹)).charpoly = (spectral x).charpoly := by
  rw [spectral_inversion _ h, charpoly_transpose]

end NoetherCalogeroMoserAndBrauerObstructions
