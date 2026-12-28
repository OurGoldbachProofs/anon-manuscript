import NoetherCalogeroMoserAndBrauerObstructions.NcmFFields
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

noncomputable section

open MvPolynomial Finset

variable (k : Type*) [Field k] (n : ℕ)

/-- Norm denominator, including the original factor. -/
def orbitDenominator (q : MvPolynomial (Fin n) k) : MvPolynomial (Fin n) k :=
  ∏ σ : Equiv.Perm (Fin n), rename σ q

theorem orbitDenominator_symmetric (q : MvPolynomial (Fin n) k) :
    (orbitDenominator k n q).IsSymmetric := by
  intro τ
  rw [orbitDenominator, map_prod]
  simp only [rename_rename]
  exact Equiv.prod_comp (Equiv.mulLeft τ) (fun σ : Equiv.Perm (Fin n) => rename σ q)

theorem orbitDenominator_nonzero (q : MvPolynomial (Fin n) k) (hq : q ≠ 0) :
    orbitDenominator k n q ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro σ _
  exact (map_ne_zero_iff (renameEquiv k σ) (renameEquiv k σ).injective).2 hq

theorem dvd_orbitDenominator (q : MvPolynomial (Fin n) k) : q ∣ orbitDenominator k n q := by
  have h := Finset.dvd_prod_of_mem (s := univ)
    (fun σ : Equiv.Perm (Fin n) => rename σ q) (mem_univ 1)
  simpa [orbitDenominator, Equiv.Perm.coe_one] using h

theorem symmetric_iff_image_mem (q : MvPolynomial (Fin n) k) :
    q.IsSymmetric ↔ algebraMap _ (ratField k n) q ∈ symField k n := by
  rw [mem_symField]
  simp only [permAction_polynomial, (IsFractionRing.injective (MvPolynomial (Fin n) k)
    (ratField k n)).eq_iff]
  rfl

end

end NoetherCalogeroMoserAndBrauerObstructions
