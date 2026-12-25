import TensorRigidity.SeparateFactorBasis

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace TensorRigidity.Separate

open Matrix Module

variable {K ι τ : Type*} [Field K] {s b : ℕ}

open scoped Kronecker

/-- The two-slot flattening. -/
def flattenTwo (M : Matrix ι (ι × τ) K) : Matrix (ι × ι) τ K :=
  Matrix.of (fun ij t => M ij.1 (ij.2, t))

/-- The single-slot flattening for the second position. -/
def swapFirst (M : Matrix ι (ι × τ) K) : Matrix ι (ι × τ) K :=
  Matrix.of (fun j it => M it.1 (j, it.2))

/-- Reshape one column into a square matrix. -/
def asSquare {σ : Type*} (N : Matrix (ι × ι) σ K) (k : σ) : Matrix ι ι K :=
  Matrix.of (fun i j => N (i,j) k)

theorem pair_entry {ν : Type*} [Fintype ν]
    (Y : Matrix ι ν K) (N : Matrix (ν × ν) τ K) (i j : ι) (t : τ) :
    ((Y ⊗ₖ Y) * N) (i,j) t = (Y * asSquare N t * Y.transpose) i j := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply, Finset.sum_comm]
  simp only [Matrix.mul_apply, Matrix.kronecker_apply, Matrix.transpose_apply,
    asSquare, Matrix.of_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b' _
  ring

variable [Fintype ι]

theorem fix_two (M : Matrix ι (ι × τ) K) (L : Matrix ι ι K)
    (h : L * M = M) (h' : L * swapFirst M = swapFirst M) :
    (L ⊗ₖ L) * flattenTwo M = flattenTwo M := by
  have e (i j : ι) (t : τ) : ∑ a, L i a * M a (j,t) = M i (j,t) :=
    congrArg (fun N : Matrix ι (ι × τ) K => N i (j,t)) h
  have e' (i j : ι) (t : τ) : ∑ a, L j a * M i (a,t) = M i (j,t) :=
    congrArg (fun N : Matrix ι (ι × τ) K => N j (i,t)) h'
  ext ⟨i,j⟩ t
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.kronecker_apply, flattenTwo, Matrix.of_apply, mul_assoc, ← Finset.mul_sum,
    e', e]

variable [Fintype τ]

theorem two_slot_rank_le (M : Matrix ι (ι × τ) K) (hs : M.rank = s)
    (he : LinearMap.range (swapFirst M).mulVecLin = LinearMap.range M.mulVecLin) :
    (flattenTwo M).rank ≤ s * s := by
  obtain ⟨Y, _, P, _, _, _, _, hp, hr⟩ := factor_columns M hs
    (Module.finBasisOfFinrankEq K (LinearMap.range M.mulVecLin) hs)
  have e := fix_two M (Y * P) (fix_range M Y P hr hp)
    (fix_range (swapFirst M) Y P (hr.trans he.symm) hp)
  rw [Matrix.mul_kronecker_mul, Matrix.mul_assoc] at e
  calc (flattenTwo M).rank
    _ = ((Y ⊗ₖ Y) * ((P ⊗ₖ P) * flattenTwo M)).rank := congrArg Matrix.rank e.symm
    _ ≤ (Y ⊗ₖ Y).rank := Matrix.rank_mul_le_left _ _
    _ ≤ s * s := by simpa using (Y ⊗ₖ Y).rank_le_card_width

/-- Rank factorization in the two-slot flattening, whose columns are
transported back from the support basis on both factors. -/
theorem factor_two (M : Matrix ι (ι × τ) K) (Y : Matrix ι (Fin s) K)
    (P : Matrix (Fin s) ι K) (hb : (flattenTwo M).rank = b)
    (hr : LinearMap.range Y.mulVecLin = LinearMap.range M.mulVecLin)
    (hp : P * Y = 1)
    (he : LinearMap.range (swapFirst M).mulVecLin = LinearMap.range M.mulVecLin) :
    ∃ (Z : Matrix (Fin b) τ K) (B : Fin b → Matrix (Fin s) (Fin s) K),
      LinearIndependent K Z.row ∧
      ∀ i j t, M i (j,t) = ∑ k, (Y * B k * Y.transpose) i j * Z k t := by
  obtain ⟨N, Z, _, _, _, hz, hm, _, _⟩ := factor_columns (flattenTwo M) hb
    (Module.finBasisOfFinrankEq K (LinearMap.range (flattenTwo M).mulVecLin) hb)
  have e := fix_two M (Y * P) (fix_range M Y P hr hp)
    (fix_range (swapFirst M) Y P (hr.trans he.symm) hp)
  let U := (P ⊗ₖ P) * N
  have hh : flattenTwo M = ((Y ⊗ₖ Y) * U) * Z := by
    rw [← e, Matrix.mul_kronecker_mul, hm, Matrix.mul_assoc, ← Matrix.mul_assoc (P ⊗ₖ P),
      ← Matrix.mul_assoc]
  refine ⟨Z, asSquare U, hz, ?_⟩
  intro i j t
  change flattenTwo M (i,j) t = _
  rw [hh, Matrix.mul_apply]
  simp only [pair_entry]

end TensorRigidity.Separate
