import ZariskiCancellationCharZeroDimThree.ZczHBase
import ZariskiCancellationCharZeroDimThree.ZczKTangent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section
namespace ZariskiCancellationCharZeroDimThree.Asanuma

variable (k : Type) [Field k] [CharP k 2]

theorem two_zero (R : Type) [CommRing R] [Algebra k R] : (2 : R) = 0 := by
  have h : (2 : k) = 0 := CharP.cast_eq_zero k 2
  rw [← map_ofNat (algebraMap k R) 2, h, map_zero]

theorem tangent_relation :
    (Cubic.jet (x k) 0)^2 * Cubic.jet (y k) 1 =
      (Cubic.jet (z k) 0)^4 + Cubic.jet (t k) (x k ^ 2) + (Cubic.jet (t k) (x k ^ 2))^6 := by
  apply TrivSqZeroExt.ext
  · rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul,
      TrivSqZeroExt.fst_pow, TrivSqZeroExt.fst_pow, TrivSqZeroExt.fst_pow]
    exact rel k
  · rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul,
      TrivSqZeroExt.snd_pow, TrivSqZeroExt.snd_pow, TrivSqZeroExt.snd_pow,
      TrivSqZeroExt.fst_pow, op_smul_eq_smul]
    change x k^2 * 1 + y k * (2 • (x k ^ 1 * 0)) =
      4 • (z k ^ 3 * 0) + x k ^ 2 + 6 • (t k ^ 5 * x k ^ 2)
    have h6 : (6 : A k) = 0 := by
      calc
        (6 : A k) = 2 * 3 := by ring
        _ = 0 := by rw [two_zero k, zero_mul]
    simp [nsmul_eq_mul, h6]

def tangentPoint : A k →ₐ[k] TrivSqZeroExt (A k) (A k) :=
  mkA k (S := TrivSqZeroExt (A k) (A k)) _ _ _ _ (tangent_relation k)

theorem tangentPoint_fst (a : A k) : (tangentPoint k a).fst = a := by
  have h : (TrivSqZeroExt.fstHom k (A k) (A k)).comp (tangentPoint k) = AlgHom.id k (A k) := by
    apply extA k
    · rw [AlgHom.comp_apply, tangentPoint, mkA_x]
      rfl
    · rw [AlgHom.comp_apply, tangentPoint, mkA_y]
      rfl
    · rw [AlgHom.comp_apply, tangentPoint, mkA_z]
      rfl
    · rw [AlgHom.comp_apply, tangentPoint, mkA_t]
      rfl
  exact DFunLike.congr_fun h a

/-- The tangent vector taking y to one and t to the square of x. -/
def tangentY : Derivation k (A k) (A k) :=
  Cubic.asDer (tangentPoint k) (tangentPoint_fst k)

theorem tangentY_y : tangentY k (y k) = 1 := by
  change (tangentPoint k (y k)).snd = 1
  rw [tangentPoint, mkA_y]
  rfl

end ZariskiCancellationCharZeroDimThree.Asanuma
