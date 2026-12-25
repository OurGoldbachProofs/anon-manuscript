import Mathlib

/-! # Row expansions of determinants

Rank-one updates, the formal Jacobi formula and the degree estimate hold
without assuming that a constant term is invertible.
-/

noncomputable section

namespace AlgebraicLifting.CharTwo.Transfer.EvenQ

open Matrix Polynomial Finset

variable {ι R K : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Field K]

def rows (A B : Matrix ι ι R) (s : Finset ι) : Matrix ι ι R :=
  Matrix.of (s.piecewise B A)

theorem det_scaled_rows (A B : Matrix ι ι R) (u : ι → R) :
    (A + Matrix.of (fun i j => u i * B i j)).det =
      ∑ s : Finset ι, (∏ i ∈ s, u i) * (rows A B s).det := by
  let T := Matrix.of (fun i j => u i * B i j)
  have he : (T + A).det = ∑ s : Finset ι, (rows A T s).det :=
    detRowAlternating.map_add_univ T A
  rw [add_comm, he]
  refine sum_congr rfl fun s _ => ?_
  let v := fun i => if i ∈ s then u i else 1
  have eq : rows A T s = Matrix.of (fun i j => v i * rows A B s i j) := by
    ext i j
    by_cases hi : i ∈ s <;> simp [rows, T, v, Finset.piecewise, hi]
  rw [eq, det_mul_column v (rows A B s)]
  simp [v]

theorem row_cofactor (M : Matrix ι ι R) (v : ι → R) (i : ι) :
    (M.updateRow i v).det = ∑ j, M.adjugate j i * v j := by
  rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose]
  rfl

theorem det_rank_one (M : Matrix ι ι R) (v : ι → R) (t : R) :
    (M + t • vecMulVec v v).det = M.det + t * ∑ i, ∑ j, M.adjugate j i * (v i * v j) := by
  let T : Matrix ι ι R := Matrix.of (fun _ j => v j)
  let u i := t * v i
  have he : t • vecMulVec v v = Matrix.of (fun i j => u i * T i j) := by
    ext i j
    simp [u, T, mul_assoc, Matrix.vecMulVec_apply]
  rw [he, det_scaled_rows]
  let s : Finset (Finset ι) := univ.image (fun i => {i})
  have hs : (∅ : Finset ι) ∉ s := by simp [s]
  rw [← sum_subset (subset_univ (insert ∅ s)) ?_, sum_insert hs]
  · simp only [prod_empty, one_mul, show rows M T ∅ = M by rfl]
    unfold s
    rw [sum_image (by intro i _ j _ hij; simpa using hij), mul_sum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    have eq : rows M T {i} = M.updateRow i v := by
      ext a b
      by_cases h : a = i <;> simp [rows, T, Finset.piecewise, h, updateRow_apply]
    rw [eq, prod_singleton, row_cofactor, mul_sum, mul_sum]
    exact sum_congr rfl fun j _ => by unfold u; ring
  · intro a _ ha
    have hcard : 1 < a.card := by
      have h₀ : 0 < a.card := card_pos.mpr (nonempty_iff_ne_empty.mpr (by
        intro he'
        exact ha (he'.symm ▸ mem_insert_self _ _)))
      have h₁ : a.card ≠ 1 := by
        intro h₁
        obtain ⟨i, rfl⟩ := card_eq_one.mp h₁
        exact ha (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i)))
      omega
    obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp hcard
    rw [det_zero_of_row_eq hij (by
      funext k
      simp [rows, T, Finset.piecewise, hi, hj]), mul_zero]

theorem derivative_det (M : Matrix ι ι R[X]) :
    derivative M.det = ∑ i, ∑ j, M.adjugate j i * derivative (M i j) := by
  have hdet (A : Matrix ι ι R[X]) :
      A.det = ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℤ) * ∏ i, A i (σ i) :=
    (det_transpose A).symm.trans (det_apply' Aᵀ)
  have he (i : ι) : (∑ j, M.adjugate j i * derivative (M i j)) =
      (M.updateRow i (fun j => derivative (M i j))).det := (row_cofactor _ _ _).symm
  rw [hdet, derivative_sum]
  simp only [he, hdet, derivative_mul, derivative_intCast, zero_mul, zero_add,
    derivative_prod_finset, Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun σ _ => congrArg (_ * ·) ?_
  let f := fun k => M.updateRow i (fun j => derivative (M i j)) k (σ k)
  rw [← prod_erase_mul univ f (mem_univ i)]
  congr 1
  · exact prod_congr rfl fun k hk => by simp [f, updateRow_apply, (mem_erase.mp hk).1]
  · simp [f]

def linear (A B : Matrix ι ι R) : Matrix ι ι R[X] := A.map C + (X : R[X]) • B.map C

theorem degree_linear (A B : Matrix ι ι K) : (linear A B).det.natDegree ≤ B.rank := by
  have he : linear A B = A.map C + Matrix.of (fun i j => X * B.map C i j) := rfl
  rw [he, det_scaled_rows (A.map C) (B.map C) (fun _ => X)]
  refine natDegree_sum_le_of_forall_le _ _ fun s _ => ?_
  have hm : rows (A.map C) (B.map C) s = C.mapMatrix (rows A B s) := by
    ext i j
    by_cases hi : i ∈ s <;> simp [rows, Finset.piecewise, hi]
  rw [hm, ← RingHom.map_det, prod_const, mul_comm]
  by_cases hd : (rows A B s).det = 0
  · simp [hd]
  have hli := (linearIndependent_rows_of_det_ne_zero hd).comp
    (Subtype.val : ↥s → ι) Subtype.val_injective
  have hrow : (rows A B s).row ∘ (Subtype.val : ↥s → ι) = B.row ∘ Subtype.val := by
    ext i j
    change rows A B s i.val j = B i.val j
    simp [rows, Finset.piecewise, i.property]
  rw [hrow] at hli
  have hr := B.rank_submatrix_le (Subtype.val : ↥s → ι) id
  rw [rank_eq_finrank_span_row, show (B.submatrix (Subtype.val : ↥s → ι) id).row =
      B.row ∘ Subtype.val from rfl, finrank_span_eq_card hli, Fintype.card_coe] at hr
  exact (natDegree_C_mul_X_pow_le _ _).trans hr

end AlgebraicLifting.CharTwo.Transfer.EvenQ
