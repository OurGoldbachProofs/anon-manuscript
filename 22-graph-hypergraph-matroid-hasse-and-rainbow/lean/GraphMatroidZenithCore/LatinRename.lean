import GraphMatroidZenithCore.LatinMatch
import Mathlib.Algebra.MvPolynomial.Rename

noncomputable section
namespace GraphMatroidZenith

open MvPolynomial Matrix

variable {ι R : Type*} [CommRing R]

def latinRename (r c : Equiv.Perm ι) (d : (ι × ι) →₀ ℕ) : (ι × ι) →₀ ℕ :=
  Finsupp.equivMapDomain (Equiv.prodCongr r c) d

theorem latinRename_apply (r c : Equiv.Perm ι) (d : (ι × ι) →₀ ℕ) (a b : ι) :
    latinRename r c d (a,b) = d (r.symm a,c.symm b) := rfl

variable [Fintype ι] [DecidableEq ι]

theorem latinSubmatrix (r c : Equiv.Perm ι) (M : Matrix ι ι R) :
    (M.submatrix r.symm c.symm).det =
    (↑(r.sign : ℤ) * ↑(c.sign : ℤ) : R) * M.det := by
  change ((M.submatrix id c.symm).submatrix r.symm id).det = _
  rw [det_permute, det_permute', Equiv.Perm.sign_symm, Equiv.Perm.sign_symm, mul_assoc]

theorem latinMatrix_det_rename (r c : Equiv.Perm ι) (d : (ι × ι) →₀ ℕ) :
    (latinMatrix ℤ (latinRename r c d)).det =
      ((r.sign : ℤ) * (c.sign : ℤ)) * (latinMatrix ℤ d).det := by
  change ((latinMatrix ℤ d).submatrix r.symm c.symm).det = _
  rw [latinSubmatrix, Int.cast_id, Int.cast_id]

theorem latinMatrix_adj_rename (r c : Equiv.Perm ι) (d : (ι × ι) →₀ ℕ) (a b : ι) :
    (latinMatrix ℤ (latinRename r c d)).adjugate (c b) (r a) =
      ((r.sign : ℤ) * (c.sign : ℤ)) * (latinMatrix ℤ d).adjugate b a := by
  have h : (latinMatrix ℤ (latinRename r c d)).updateRow (r a) (Pi.single (c b) 1) =
      ((latinMatrix ℤ d).updateRow a (Pi.single b 1)).submatrix r.symm c.symm := by
    ext i j
    simp [updateRow_apply, Pi.single_apply, latinMatrix, latinRename_apply, Equiv.symm_apply_eq]
  rw [adjugate_apply, h, latinSubmatrix, adjugate_apply, Int.cast_id, Int.cast_id]

theorem latinPower_rename (r c : Equiv.Perm ι) (d : (ι × ι) →₀ ℕ) (k : ℕ) :
    latinPower ℤ k (latinRename r c d) =
    ((r.sign : ℤ) * (c.sign : ℤ)) ^ k * latinPower ℤ k d := by
  let e := Equiv.prodCongr r c
  have hh : Finsupp.mapDomain e.symm (latinRename r c d) = d := by
    rw [← Finsupp.equivMapDomain_eq_mapDomain]
    ext ⟨i,j⟩
    simp [Finsupp.equivMapDomain_apply, latinRename, e]
  have hm : (rename (R := ℤ) e.symm).mapMatrix (latinX ι ℤ) =
      (latinX ι ℤ).submatrix r.symm c.symm := by
    ext i j : 1
    exact rename_X _ _
  unfold latinPower
  rw [← coeff_rename_mapDomain e.symm e.symm.injective, hh, map_pow, AlgHom.map_det, hm,
    latinSubmatrix, mul_pow, ← map_intCast (C (σ := ι × ι) (R := ℤ)),
    ← map_intCast (C (σ := ι × ι) (R := ℤ)), ← map_mul, ← map_pow, coeff_C_mul,
    Int.cast_id, Int.cast_id]

end GraphMatroidZenith
