import NoetherCalogeroMoserAndBrauerObstructions.NcmFVandermonde
import Mathlib.LinearAlgebra.Vandermonde

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

noncomputable section

open Matrix Equiv.Perm

variable (k : Type*) [Field k] (n : ℕ)

theorem vandermonde_sign (σ : Equiv.Perm (Fin n)) :
    permAction k n σ (vandermonde (rootVar k n)).det =
      coeffSign (ratField k n) (sign σ) * (vandermonde (rootVar k n)).det := by
  rw [AlgEquiv.map_det]
  have h : (vandermonde (rootVar k n)).map (permAction k n σ) =
      (vandermonde (rootVar k n)).submatrix σ id := by
    ext i j
    simp [vandermonde_apply, permAction_rootVar]
  change ((vandermonde (rootVar k n)).map (permAction k n σ)).det = _
  rw [h, det_permute]
  rfl

theorem columnSum_mem_sym (i : Fin n) :
    ∑ j, vandermonde (rootVar k n) j i ∈ symField k n := by
  apply (mem_symField k n _).mpr
  intro σ
  simp only [map_sum, vandermonde_apply, map_pow, permAction_rootVar]
  exact Equiv.sum_comp σ (fun j => rootVar k n j ^ i.val)

theorem covariantPair_mem_sym (A : Matrix (Fin n) (Fin n) (ratField k n))
    (he : ∀ (σ : Equiv.Perm (Fin n)) i j, permAction k n σ (A i j) = A (σ i) (σ j))
    (i j : Fin n) :
    ((vandermonde (rootVar k n))ᵀ * A * vandermonde (rootVar k n)) i j ∈ symField k n := by
  apply (mem_symField k n _).mpr
  intro σ
  simp only [Matrix.mul_apply, transpose_apply, vandermonde_apply, map_sum,
    map_mul, map_pow, permAction_rootVar, he]
  apply Fintype.sum_equiv σ
  intro b
  apply congrArg (· * (rootVar k n (σ b)) ^ j.val)
  exact Fintype.sum_equiv σ _ _ (fun _ => rfl)

end

end NoetherCalogeroMoserAndBrauerObstructions
