import NoetherCalogeroMoserAndBrauerObstructions.NcmLinearElimination
import NoetherCalogeroMoserAndBrauerObstructions.NcmCoordinates

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

noncomputable section
open Matrix
variable (k : Type*) [Field k] (n : ℕ)

theorem recover_first_from_det (h₂ : (2 : k) ≠ 0)
    (L : IntermediateField k (ratField k n)) (hd : orientDet (spectral (rootVar k n)) ∈ L)
    (h : ∀ i : Fin n, i.val ≠ 1 → spectralTuple k n i ∈ L) :
    (spectral (rootVar k n)).charpoly.coeff (n - 2) ∈ L := by
  have ht : (2 : ratField k n) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero_iff (algebraMap k (ratField k n))
      (algebraMap k (ratField k n)).injective).mpr h₂
  have hm : (2 : ratField k n) ∈ L := by simpa only [map_ofNat] using L.algebraMap_mem 2
  rw [orientation_eval _ ht] at hd
  have he := L.div_mem hd (pow_mem hm n)
  rw [mul_div_cancel_left₀ _ (pow_ne_zero _ ht)] at he
  apply isolate_coefficient L _ _ _ _ _ (L.inv_mem hm) (inv_ne_zero ht) he
  · simp
  · intro j hj heq
    simp only [charpoly_natDegree_eq_dim, Fintype.card_fin] at hj
    rcases hj.eq_or_lt with e|hlt
    · subst j
      have t := (spectral (rootVar k n)).charpoly_monic.coeff_natDegree
      rw [charpoly_natDegree_eq_dim, Fintype.card_fin] at t
      rw [t]
      exact L.one_mem
    · exact recover_coefficients k n L h j hlt heq

end

end NoetherCalogeroMoserAndBrauerObstructions
