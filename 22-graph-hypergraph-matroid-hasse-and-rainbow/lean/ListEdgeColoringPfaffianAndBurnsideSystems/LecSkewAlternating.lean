import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Tactic.Ring
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fintype.Perm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace Lec.Skew


abbrev Slots (m : ℕ) := Fin m × Bool

variable {R : Type} [CommRing R] {m : ℕ}
variable (A : Matrix (Slots m) (Slots m) R)

/-- Antisymmetrization before division by the pair stabilizer size. -/
def raw : R :=
  ∑ σ : Equiv.Perm (Slots m), ((Equiv.Perm.sign σ : ℤ) : R) *
    ∏ i, A (σ (i,false)) (σ (i,true))

def pairProd (v : Slots m → Slots m → R) : R :=
  ∏ i : Fin m, A.toBilin' (v (i,false)) (v (i,true))

theorem pairProd_update (v : Slots m → Slots m → R) (i : Fin m)
    (b : Bool) (x : Slots m → R) :
    pairProd A (Function.update v (i,b) x) =
      A.toBilin' (if b then v (i,false) else x) (if b then x else v (i,true)) *
        ∏ j ∈ Finset.univ.erase i, A.toBilin' (v (j,false)) (v (j,true)) := by
  rw [pairProd, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  · cases b <;> simp [Function.update]
  refine Finset.prod_congr rfl fun j hj => ?_
  simp [Function.update, (Finset.mem_erase.mp hj).1]

def slotsEq (m : ℕ) : DecidableEq (Slots m) := inferInstance

def pairForm : (Slots m → Slots m → R) →ₘₗ[R] R where
  toFun := pairProd A
  map_update_add' := by
    rintro h v ⟨i,b⟩ x y
    have he : h = slotsEq m := Subsingleton.elim _ _
    subst h
    unfold slotsEq
    cases b <;> simp [pairProd_update, add_mul]
  map_update_smul' := by
    rintro h v ⟨i,b⟩ c x
    have he : h = slotsEq m := Subsingleton.elim _ _
    subst h
    unfold slotsEq
    cases b <;> simp [pairProd_update, mul_assoc]

theorem pairForm_apply (v : Slots m → Slots m → R) : pairForm A v = pairProd A v := rfl

theorem on_basis :
    (pairForm A).alternatization (Pi.basisFun R (Slots m)) = raw A := by
  rw [MultilinearMap.alternatization_apply, raw]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [MultilinearMap.domDomCongr_apply, Units.smul_def, zsmul_eq_mul]
  simp only [pairForm_apply, pairProd, Pi.basisFun_apply, Matrix.toBilin'_single]

theorem congr_entry (P : Matrix (Slots m) (Slots m) R) (i j : Slots m) :
    A.toBilin' (P.col i) (P.col j) = (P.transpose * (A * P)) i j := by
  simp only [Matrix.toBilin'_apply, Matrix.mul_apply, Matrix.col_apply, Matrix.transpose_apply,
    Finset.mul_sum, mul_assoc]

theorem on_columns (P : Matrix (Slots m) (Slots m) R) :
    (pairForm A).alternatization P.col = raw (P.transpose * (A * P)) := by
  rw [MultilinearMap.alternatization_apply, raw]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [MultilinearMap.domDomCongr_apply, Units.smul_def, zsmul_eq_mul]
  simp only [pairForm_apply, pairProd, congr_entry]

theorem raw_congr (P : Matrix (Slots m) (Slots m) R) :
    raw (P.transpose * (A * P)) = raw A * P.det := by
  rw [← on_columns]
  have he := congrArg (fun f : (Slots m → R) [⋀^Slots m]→ₗ[R] R => f P.col)
    ((pairForm A).alternatization.eq_smul_basis_det (Pi.basisFun R (Slots m)))
  simpa only [smul_apply, smul_eq_mul, on_basis, Pi.basisFun_det_apply,
    show Matrix.of P.col = P.transpose by rfl, Matrix.det_transpose] using he

theorem raw_smul (a : R) : raw (a • A) = a ^ m * raw A := by
  simp only [raw, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end Lec.Skew

