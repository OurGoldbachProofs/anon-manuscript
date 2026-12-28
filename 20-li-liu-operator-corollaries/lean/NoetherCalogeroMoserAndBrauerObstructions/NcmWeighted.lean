import NoetherCalogeroMoserAndBrauerObstructions.NcmLax

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

open Matrix
variable {ι K : Type*} [DecidableEq ι] [Field K]
variable [Fintype ι]

theorem spectral_weighted (x : ι → K) (h : Function.Injective x) :
    diagonal x * spectral x - (spectral x - 1) * diagonal x =
      vecMulVec (fun _ => 1) x := by
  have p := congrArg (· * diagonal x) (lax_commutator x h)
  have q : vecMulVec (fun _ : ι => (1 : K)) (fun _ => 1) * diagonal x =
      vecMulVec (fun _ => 1) x := by
    ext i j
    simp [mul_diagonal, vecMulVec_apply]
  simp only [sub_mul, one_mul, q] at p
  unfold spectral
  rw [← mul_assoc, sub_mul, one_mul]
  exact sub_sub_eq_add_sub _ _ _ |>.trans (by rw [add_sub_right_comm, p, sub_add_cancel])

theorem weighted_skew (x : ι → K) :
    (spectral x)ᵀ * diagonal x = -(diagonal x * spectral x) := by
  rw [spectral, transpose_mul, lax_skew, diagonal_transpose, mul_neg, neg_mul, mul_assoc]

theorem weighted_trace (x : ι → K) (h : Function.Injective x) (i : ℕ) :
    trace (diagonal x * spectral x ^ i) = x ⬝ᵥ ((spectral x ^ i) *ᵥ (fun _ => 1)) := by
  have p := congrArg (fun A => trace (A * spectral x ^ i)) (spectral_weighted x h)
  have q : trace (diagonal x * spectral x * spectral x ^ i) =
      trace (spectral x * diagonal x * spectral x ^ i) := by
    rw [trace_mul_cycle (spectral x) (diagonal x), mul_assoc, ← pow_succ', ← pow_succ, trace_mul_comm]
  simp only [sub_mul, one_mul, trace_sub, q, sub_sub_cancel, vecMulVec_mul,
    trace_vecMulVec, dotProduct_mulVec] at p ⊢
  exact p.trans (dotProduct_comm _ _)

end NoetherCalogeroMoserAndBrauerObstructions
