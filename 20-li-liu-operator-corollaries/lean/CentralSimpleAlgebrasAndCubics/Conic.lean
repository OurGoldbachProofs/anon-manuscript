import CentralSimpleAlgebrasAndCubics.QuaternionNorm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CentralSimpleAlgebrasAndCubics

open TensorProduct Surface
variable {F : Type*} [Field F] {a b c d : F}

def Conic (a b : F) : Prop :=
  ∃ x y z : F, a*x^2 + b*y^2 = z^2 ∧ (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)

variable [NeZero (2 : F)]

theorem split_iff_conic (ha : a ≠ 0) (hb : b ≠ 0) :
    Nonempty (QAlg a b ≃ₐ[F] Matrix (Fin 2) (Fin 2) F) ↔ Conic a b := by
  constructor
  · intro h
    obtain ⟨s,t,e⟩ := (split_iff_norm ha hb).mp h
    exact ⟨t,1,s,by rw [e]; ring, .inr (.inl one_ne_zero)⟩
  rintro ⟨x,y,z,e,nz⟩
  by_cases h : y = 0
  · subst y
    have hx : x ≠ 0 := by
      intro h
      subst x
      simp at e
      have hz : z = 0 := by simpa using e.symm
      simp [hz] at nz
    exact ⟨splitQuaternion (z/x) ha (by
      rw [div_pow,eq_div_iff (pow_ne_zero 2 hx)]
      simpa using e) hb⟩
  apply (split_iff_norm ha hb).mpr
  refine ⟨z/y,x/y,?_⟩
  rw [div_pow,div_pow,← mul_div_assoc,← sub_div,eq_div_iff (pow_ne_zero 2 h)]
  linear_combination e

noncomputable def quaternionSquare (ha : a ≠ 0) (hb : b ≠ 0) :
    QAlg a b ⊗[F] QAlg a b ≃ₐ[F] Matrix (Fin 4) (Fin 4) F := by
  letI := quaternion_azumaya (isUnit_iff_ne_zero.mpr (NeZero.ne _))
    (isUnit_iff_ne_zero.mpr ha) (isUnit_iff_ne_zero.mpr hb)
  letI := quaternion_simple ha hb
  exact (Algebra.TensorProduct.congr (AlgEquiv.refl (R := F) (A₁ := QAlg a b))
    (QuaternionAlgebra.starAe (c₁ := a) (c₂ := 0) (c₃ := b))).trans
    ((Central.tensorEnd F (QAlg a b)).trans
      (LinearMap.toMatrixAlgEquiv (QuaternionAlgebra.basisOneIJK a 0 b)))

noncomputable def biquaternionSquare (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    (QAlg a b ⊗[F] QAlg c d) ⊗[F] (QAlg a b ⊗[F] QAlg c d) ≃ₐ[F]
    Matrix (Fin 16) (Fin 16) F :=
  (Algebra.TensorProduct.tensorTensorTensorComm F F F F (QAlg a b) (QAlg c d)
    (QAlg a b) (QAlg c d)).trans <|
  (Algebra.TensorProduct.congr (quaternionSquare ha hb) (quaternionSquare hc hd)).trans <|
  (Matrix.kroneckerAlgEquiv (Fin 4) (Fin 4) F).trans <|
  Matrix.reindexAlgEquiv F F finProdFinEquiv

end CentralSimpleAlgebrasAndCubics
