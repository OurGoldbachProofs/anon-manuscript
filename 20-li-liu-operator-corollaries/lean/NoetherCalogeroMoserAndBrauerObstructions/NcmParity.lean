import NoetherCalogeroMoserAndBrauerObstructions.NcmOddMinor

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

open Matrix
variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

theorem odd_ord_det (x : ι → K) (ho : Odd (Fintype.card ι)) :
    (spectral x).det = 0 := by
  let e := Fintype.equivFin ι
  have h : (reindex e e (spectral x)) = spectral (x ∘ e.symm) := by
    ext i j
    rw [reindex_apply, submatrix_apply, spectral_entry, spectral_entry]
    rfl
  have g := congrArg Matrix.det h
  rw [det_reindex_self, odd_spectral_det _ (by rwa [Fintype.card_fin])] at g
  exact g

theorem odd_coeff_zero (x : ι → K) {t : ℕ}
    (ht : t ≤ Fintype.card ι) (ho : Odd t) :
    (spectral x).charpoly.coeff (Fintype.card ι - t) = 0 := by
  rw [charpoly_coeff_eq_sum_minors _ _ ht]
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro s hs
  rw [spectral_minor]
  exact odd_ord_det _ (by rw [Fintype.card_coe, (Finset.mem_powersetCard.mp hs).2]; exact ho)

end NoetherCalogeroMoserAndBrauerObstructions
