import NoetherCalogeroMoserAndBrauerObstructions.NcmWeighted
import NoetherCalogeroMoserAndBrauerObstructions.NcmPairCancellation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

open Matrix
variable {ι K : Type*} [DecidableEq ι] [Field K]
variable [Fintype ι]

theorem weighted_form_zero (x v : ι → K) :
    v ⬝ᵥ ((diagonal x * spectral x) *ᵥ v) = 0 := by
  apply skew_zero_diagonal_form
  · rw [transpose_mul, diagonal_transpose, weighted_skew]
  · intro i
    rw [diagonal_mul, spectral_entry, sub_self, div_zero, mul_zero]

theorem spectral_odd_form (x v : ι → K) (j : ℕ) :
    v ⬝ᵥ ((diagonal x * spectral x ^ (2 * j + 1)) *ᵥ v) = 0 := by
  induction j generalizing v with
  | zero =>
    simpa using weighted_form_zero x v
  | succ j ih =>
    have p := ih (spectral x *ᵥ v)
    conv_lhs at p =>
      lhs
      rw [← vecMul_transpose]
    rw [← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, ← mul_assoc,
      weighted_skew, neg_mul, neg_mul, neg_mulVec, dotProduct_neg, neg_eq_zero,
      mul_assoc, mul_assoc, ← pow_succ, ← pow_succ'] at p
    rw [show 2 * (j+1) + 1 = 2*j+1+1+1 by omega]
    exact p

theorem spectral_odd_trace (x : ι → K) (h : Function.Injective x) (j : ℕ) :
    (diagonal x * spectral x ^ (2*j+1)).trace = 0 := by
  rw [weighted_trace x h]
  have p := spectral_odd_form x (fun _ => 1) j
  rw [← mulVec_mulVec, dotProduct_mulVec] at p
  have e : (fun _ => (1 : K)) ᵥ* diagonal x = x := by
    ext i
    simp [vecMul_diagonal]
  rw [e] at p
  exact p

noncomputable def moment (x : ι → K) (j : ℕ) : K :=
  trace (diagonal x * spectral x ^ (2*j))

theorem moment_zero (x : ι → K) : moment x 0 = ∑ i, x i := by
  simp [moment]

end NoetherCalogeroMoserAndBrauerObstructions
