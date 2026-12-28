import NoetherCalogeroMoserAndBrauerObstructions.NcmMoments
import NoetherCalogeroMoserAndBrauerObstructions.NcmHomogeneity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

open Matrix
variable {ι K : Type*} [DecidableEq ι] [Field K]
variable [Fintype ι]

theorem spectral_relabel (x : ι → K) (σ : Equiv.Perm ι) :
    spectral (x ∘ σ) = (spectral x).submatrix σ σ := by
  ext i j
  rw [submatrix_apply, spectral_entry, spectral_entry]
  rfl

theorem spectral_relabel_pow (x : ι → K) (σ : Equiv.Perm ι) (j : ℕ) :
    spectral (x ∘ σ) ^ j = (spectral x ^ j).submatrix σ σ := by
  induction j with
  | zero =>
    ext i k
    simp [Matrix.one_apply, σ.injective.eq_iff]
  | succ j ih =>
    rw [pow_succ, ih, spectral_relabel, submatrix_mul_equiv, pow_succ]

theorem charpoly_relabel (x : ι → K) (σ : Equiv.Perm ι) :
    (spectral (x ∘ σ)).charpoly = (spectral x).charpoly := by
  rw [spectral_relabel]
  simpa only [reindex_apply, Equiv.symm_symm] using charpoly_reindex σ.symm (spectral x)

theorem moment_relabel (x : ι → K) (σ : Equiv.Perm ι) (j : ℕ) :
    moment (x ∘ σ) j = moment x j := by
  simp only [moment, trace, diag_apply, diagonal_mul, spectral_relabel_pow, submatrix_apply,
    Function.comp_apply]
  exact Fintype.sum_equiv σ _ _ fun _ => rfl

theorem moment_dilation (x : ι → K) (a : K) (ha : a ≠ 0) (j : ℕ) :
    moment (fun i => a * x i) j = a * moment x j := by
  simp only [moment, trace, diag_apply, diagonal_mul, spectral_dilation x a ha, Finset.mul_sum,
    mul_assoc]

end NoetherCalogeroMoserAndBrauerObstructions
