import NoetherCalogeroMoserAndBrauerObstructions.NcmRelabel
import NoetherCalogeroMoserAndBrauerObstructions.NcmFFields

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

noncomputable section
open MvPolynomial Matrix
variable (k : Type*) [Field k] (n : ℕ)

theorem permute_spectral (σ : Equiv.Perm (Fin n)) :
    (spectral (rootVar k n)).map (permAction k n σ).toRingEquiv.toRingHom =
      spectral (rootVar k n ∘ σ) := by
  ext i j
  simp [spectral_entry, permAction_rootVar]

theorem charpoly_invariant (i : ℕ) :
    (spectral (rootVar k n)).charpoly.coeff i ∈ symField k n := by
  apply (mem_symField _ _ _).mpr
  intro σ
  let f := (permAction k n σ).toRingEquiv.toRingHom
  change f _ = _
  rw [← Polynomial.coeff_map, ← charpoly_map, permute_spectral, charpoly_relabel]

theorem moment_invariant (j : ℕ) : moment (rootVar k n) j ∈ symField k n := by
  apply (mem_symField _ _ _).mpr
  intro σ
  let f := (permAction k n σ).toRingEquiv.toRingHom
  change f _ = _
  conv_rhs => rw [← moment_relabel _ σ]
  simp only [moment, trace, diag_apply, diagonal_mul, map_sum, map_mul, Function.comp_apply]
  apply Finset.sum_congr rfl
  intro i _
  change f _ * ((_ ^ _ : Matrix _ _ _).map f) i i = _
  rw [Matrix.map_pow, permute_spectral]
  exact congrArg (· * _) (permAction_rootVar k n σ i)

theorem spectral_trace_mem (i : ℕ) :
    trace (diagonal (rootVar k n) * spectral (rootVar k n) ^ i) ∈ symField k n := by
  rcases Nat.even_or_odd i with ⟨j,rfl⟩|⟨j,rfl⟩
  · rw [← two_mul]
    exact moment_invariant k n j
  · rw [spectral_odd_trace _ (rootVar_injective k n)]
    exact zero_mem _

end

end NoetherCalogeroMoserAndBrauerObstructions
