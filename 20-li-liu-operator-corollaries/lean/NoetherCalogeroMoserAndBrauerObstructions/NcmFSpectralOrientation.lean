import NoetherCalogeroMoserAndBrauerObstructions.NcmLax
import NoetherCalogeroMoserAndBrauerObstructions.NcmFDeterminantRoot

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

noncomputable section

open Matrix Equiv.Perm

variable (k : Type*) [Field k] (n : ℕ)

theorem spectral_form_covariant (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    permAction k n σ ((1 - (2 : ratField k n) • spectral (rootVar k n)) i j) =
      (1 - (2 : ratField k n) • spectral (rootVar k n)) (σ i) (σ j) := by
  simp [Matrix.one_apply, spectral_entry, permAction_rootVar, σ.injective.eq_iff, map_ofNat]

theorem spectral_form_symmetric_part {K : Type*} [Field K] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (x : ι → K) (hx : Function.Injective x) (i j : ι) :
    (1 - (2 : K) • spectral x) i j + (1 - (2 : K) • spectral x) j i = 2 := by
  by_cases h : i = j
  · subst j
    simp [spectral_entry, one_add_one_eq_two]
  · have hn : x i - x j ≠ 0 := sub_ne_zero.mpr (hx.ne h)
    simp only [Matrix.sub_apply, Matrix.one_apply, h, Ne.symm h, ↓reduceIte,
      Matrix.smul_apply, smul_eq_mul, spectral_entry]
    rw [← neg_sub (x i) (x j), div_neg]
    field_simp
    ring

/-- The signed square root in non-binary characteristic is obtained over the
symmetric field by congruence and a rank-one determinant identity. -/
theorem spectral_orientation_root (h₂ : (2 : k) ≠ 0) :
    ∃ p : ratField k n, p ^ 2 = (1 - (2 : ratField k n) • spectral (rootVar k n)).det ∧
      ∀ σ, permAction k n σ p = coeffSign (ratField k n) (sign σ) * p := by
  apply covariant_determinant_root k n _ (spectral_form_covariant k n) h₂ 1
  intro i j
  rw [spectral_form_symmetric_part _ (rootVar_injective k n)]
  change (2 : ratField k n) = 2 * 1 * 1
  rw [mul_one, mul_one]

theorem lax_orientation_root (h₂ : (2 : k) ≠ 0) :
    ∃ p : ratField k n, p ^ 2 = (lax (rootVar k n)).det ∧
      ∀ σ, permAction k n σ p = coeffSign (ratField k n) (sign σ) * p := by
  refine covariant_determinant_root k n _ ?_ h₂ 0 ?_
  · intro σ i j
    simp [lax, permAction_rootVar]
  · intro i j
    change _ = (2 : ratField k n) * 0 * 0
    simp only [lax, of_apply, mul_zero]
    rw [← neg_sub (rootVar k n i) (rootVar k n j), inv_neg, add_neg_cancel]

end

end NoetherCalogeroMoserAndBrauerObstructions
