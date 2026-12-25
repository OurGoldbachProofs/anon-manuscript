import TensorRigidity.SeparateFactorFlatten

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace TensorRigidity.Separate

open Matrix Module

variable {K ι τ : Type*} [Field K] {s b : ℕ}

variable [Fintype τ]

theorem factor_by_range {ν : Type*} [Fintype ν] (M : Matrix ι τ K) (Y : Matrix ι ν K)
    (h : LinearMap.range Y.mulVecLin ≤ LinearMap.range M.mulVecLin) :
    ∃ W : Matrix τ ν K, Y = M * W := by
  have hc (j : ν) : Y.col j ∈ LinearMap.range M.mulVecLin := by
    apply h
    rw [Matrix.range_mulVecLin]
    exact Submodule.subset_span ⟨j,rfl⟩
  choose w hw using fun j => LinearMap.mem_range.mp (hc j)
  refine ⟨Matrix.of (fun i j => w j i),?_⟩
  ext i j
  exact (congrFun (hw j) i).symm

variable [Fintype ι]

/-- Right concision follows from the full support in the second position.
If a column x is killed by every compressed slice, the lift Pᵀx
annihilates that support and YᵀPᵀx = x. -/
theorem right_concise (M : Matrix ι (ι × τ) K) (Y : Matrix ι (Fin s) K)
    (P : Matrix (Fin s) ι K) (Z : Matrix (Fin b) τ K)
    (B : Fin b → Matrix (Fin s) (Fin s) K)
    (hr : LinearMap.range Y.mulVecLin = LinearMap.range M.mulVecLin)
    (hp : P * Y = 1)
    (he : LinearMap.range (swapFirst M).mulVecLin = LinearMap.range M.mulVecLin)
    (h : ∀ i j t, M i (j,t) = ∑ k, (Y * B k * Y.transpose) i j * Z k t)
    (x : Fin s → K) (hx : ∀ k, (B k).mulVec x = 0) : x = 0 := by
  let v := P.transpose *ᵥ x
  have hv : Y.transpose *ᵥ v = x := by
    dsimp [v]
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hp, Matrix.transpose_one, Matrix.one_mulVec]
  have e (k : Fin b) : (Y * B k * Y.transpose) *ᵥ v = 0 := by
    rw [← Matrix.mulVec_mulVec, hv, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
  have hkill : (swapFirst M).transpose *ᵥ v = 0 := by
    ext ⟨i,t⟩
    change ∑ j, M i (j,t) * v j = 0
    simp only [h, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro k _
    have he' : ∑ j, (Y * B k * Y.transpose) i j * v j = 0 := congrFun (e k) i
    calc ∑ j, (Y * B k * Y.transpose) i j * Z k t * v j
      _ = (∑ j, (Y * B k * Y.transpose) i j * v j) * Z k t := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = 0 := by rw [he', zero_mul]
  obtain ⟨W,hw⟩ := factor_by_range (swapFirst M) Y (hr.trans he.symm).le
  rw [← hv, hw, Matrix.transpose_mul, ← Matrix.mulVec_mulVec, hkill, Matrix.mulVec_zero]

/-- Simultaneous rank factorizations for the first and first-two-slot
flattenings. The nonzero distinguished vector is one of the support columns. -/
theorem factor_tensor (M : Matrix ι (ι × τ) K) (w : ι → K) (u : Fin s)
    (hs : M.rank = s) (hb : (flattenTwo M).rank = b)
    (hw : w ∈ LinearMap.range M.mulVecLin) (hne : w ≠ 0)
    (he : LinearMap.range (swapFirst M).mulVecLin = LinearMap.range M.mulVecLin) :
    ∃ (Y : Matrix ι (Fin s) K) (D : Matrix (Fin s) (ι × τ) K) (Z : Matrix (Fin b) τ K)
      (B : Fin b → Matrix (Fin s) (Fin s) K) (P : Matrix (Fin s) ι K),
      Y.col u = w ∧ LinearIndependent K Y.col ∧ LinearIndependent K D.row ∧ M = Y * D ∧
      LinearIndependent K Z.row ∧
      (∀ i j t, M i (j,t) = ∑ k, (Y * B k * Y.transpose) i j * Z k t) ∧
      (∀ x : Fin s → K, (∀ k, (B k).mulVec x = 0) → x = 0) ∧ P * Y = 1 := by
  let y : LinearMap.range M.mulVecLin := ⟨w,hw⟩
  have hy : y ≠ 0 := fun hy' => hne (congrArg Subtype.val hy')
  obtain ⟨A,ha⟩ := basis_at y u hy hs
  obtain ⟨Y,D,P,h₀,hY,hD,hM,hP,hR⟩ := factor_columns M hs A
  obtain ⟨Z,B,hZ,hB⟩ := factor_two M Y P hb hR hP he
  refine ⟨Y,D,Z,B,P,?_,hY,hD,hM,hZ,hB,right_concise M Y P Z B hR hP he hB,hP⟩
  rw [h₀,ha]

end TensorRigidity.Separate
