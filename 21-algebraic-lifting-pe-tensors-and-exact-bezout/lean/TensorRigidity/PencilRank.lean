import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

noncomputable section
namespace TensorRigidity.Pencil
open Matrix Module

variable {K L m n : Type*} [Field K] [Field L] [Fintype m] [Fintype n]

theorem full_rows (A : Matrix m n K) :
    ∃ r : Fin A.rank → m, LinearIndependent K ((A.submatrix r id).row) := by
  classical
  obtain ⟨ι, a, ha, hs, hi⟩ := exists_linearIndependent' K A.row
  let := Fintype.ofInjective a ha
  have h : Fintype.card ι = A.rank := by
    rw [← finrank_span_eq_card hi, hs, rank_eq_finrank_span_row]
  let e := (Fintype.equivFinOfCardEq h).symm
  exact ⟨a ∘ e, hi.comp e e.injective⟩

theorem rank_minor (A : Matrix m n K) :
    ∃ (r : Fin A.rank → m) (c : Fin A.rank → n), (A.submatrix r c).det ≠ 0 := by
  obtain ⟨r, hr⟩ := full_rows A
  let M := (A.submatrix r id)ᵀ
  have hM : M.rank = A.rank := by
    unfold M
    rw [rank_transpose, hr.rank_matrix, Fintype.card_fin]
  obtain ⟨c, hc⟩ := full_rows M
  let e : Fin A.rank ≃ Fin M.rank := finCongr hM.symm
  refine ⟨r, c ∘ e, ?_⟩
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_surjective_iff_isUnit, Matrix.mulVec_surjective_iff_rank_eq_card,
    ← rank_transpose]
  exact LinearIndependent.rank_matrix (hc.comp e e.injective)

theorem specialize_rank {R : Type*} [CommRing R] (A : Matrix m n R)
    (f : R →+* K) (g : R →+* L) (hg : Function.Injective g) :
    (A.map f).rank ≤ (A.map g).rank := by
  obtain ⟨r, c, h⟩ := rank_minor (A.map f)
  have h' : (A.submatrix r c).det ≠ 0 := by
    intro H
    apply h
    change (f.mapMatrix (A.submatrix r c)).det = 0
    rw [← f.map_det, H, map_zero]
  have hg' : ((A.map g).submatrix r c).det ≠ 0 := by
    change (g.mapMatrix (A.submatrix r c)).det ≠ 0
    rw [← g.map_det]
    exact (map_ne_zero_iff g hg).mpr h'
  have he := rank_of_det_ne_zero hg'
  rw [Fintype.card_fin] at he
  exact he.ge.trans ((A.map g).rank_submatrix_le r c)

theorem extend_rank (A : Matrix m n K) (g : K →+* L) : (A.map g).rank = A.rank :=
  le_antisymm (specialize_rank A g (RingHom.id K) Function.injective_id)
    (specialize_rank A (RingHom.id K) g g.injective)

theorem specialization (A B : Matrix m n K) (z : K) :
    (A + z • B).rank ≤
      (A.map RatFunc.C + (RatFunc.X : RatFunc K) • B.map RatFunc.C).rank := by
  let M : Matrix m n (Polynomial K) := A.map Polynomial.C + (Polynomial.X : Polynomial K) • B.map Polynomial.C
  have h := specialize_rank M (Polynomial.evalRingHom z)
    (algebraMap (Polynomial K) (RatFunc K)) (RatFunc.algebraMap_injective K)
  have he : M.map (Polynomial.evalRingHom z) = A + z • B := by
    ext
    simp [M]
    rw [mul_comm]
  have hX : M.map (algebraMap (Polynomial K) (RatFunc K)) =
      A.map RatFunc.C + (RatFunc.X : RatFunc K) • B.map RatFunc.C := by
    ext
    simp [M]
    rw [mul_comm]
  rw [he, hX] at h
  exact h

end TensorRigidity.Pencil
