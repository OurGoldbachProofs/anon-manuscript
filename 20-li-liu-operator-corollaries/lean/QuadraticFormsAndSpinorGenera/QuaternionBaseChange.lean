import QuadraticFormsAndSpinorGenera.QuaternionClass

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace QuadraticFormsAndSpinorGenera
namespace Surface

open TensorProduct

variable {R : Type*} [CommRing R] (F : Type*) [Field F] [Algebra R F]

def quaternionMap (M b : R) :
    QAlg M b →ₐ[R] QAlg (algebraMap R F M) (algebraMap R F b) where
  toFun q := ⟨algebraMap R F q.re, algebraMap R F q.imI, algebraMap R F q.imJ, algebraMap R F q.imK⟩
  map_zero' := by apply QuaternionAlgebra.ext <;> simp
  map_one' := by apply QuaternionAlgebra.ext <;> simp
  map_add' x y := by apply QuaternionAlgebra.ext <;> simp
  map_mul' x y := by apply QuaternionAlgebra.ext <;> simp
  commutes' z := by
    change _ = QuaternionAlgebra.mk (algebraMap R F z) 0 0 0
    simp [QuaternionAlgebra.algebraMap_eq]

noncomputable def extendQuaternion (M b : R) :
    F ⊗[R] QAlg M b →ₐ[F] QAlg (algebraMap R F M) (algebraMap R F b) :=
  Algebra.TensorProduct.lift (Algebra.ofId F _) (quaternionMap F M b)
    (fun x _ => Algebra.commutes x _)

theorem extend_apply (M b : R) (a : F) (q : QAlg M b) :
    extendQuaternion F M b (a ⊗ₜ[R] q) = a • quaternionMap F M b q := by
  rw [Algebra.smul_def]
  exact Algebra.TensorProduct.lift_tmul (Algebra.ofId F _) (quaternionMap F M b)
    (fun x _ => Algebra.commutes x _) a q

theorem extend_surj (M b : R) : Function.Surjective (extendQuaternion F M b) := by
  intro q
  refine ⟨q.re ⊗ₜ[R] 1 + q.imI ⊗ₜ[R] qi M b + q.imJ ⊗ₜ[R] qj M b +
    q.imK ⊗ₜ[R] qk M b,?_⟩
  simp only [map_add,extend_apply]
  apply QuaternionAlgebra.ext <;> simp [quaternionMap,qi,qj,qk]

noncomputable def quaternionBaseChange [Nontrivial R] (M b : R) :
    F ⊗[R] QAlg M b ≃ₐ[F] QAlg (algebraMap R F M) (algebraMap R F b) :=
  AlgEquiv.ofBijective (extendQuaternion F M b)
    (OrzechProperty.bijective_of_surjective_of_finrank_le
      (extendQuaternion F M b).toLinearMap (extend_surj F M b) (by
        unfold QAlg
        rw [Module.finrank_tensorProduct,Module.finrank_self,one_mul,
          QuaternionAlgebra.finrank_eq_four,QuaternionAlgebra.finrank_eq_four]))

/-- Any field-valued representative of the mapped point comes from an
Azumaya algebra over the original local ring. This applies in particular
to local rings on the surface and their fraction fields. -/
theorem local_extension [IsLocalRing R] {M u v x y z : R} (h₂ : IsUnit (2 : R))
    (hm : IsUnit M) (h : On M u v x y z)
    (nz : IsUnit u ∨ IsUnit v ∨ IsUnit x ∨ IsUnit y ∨ IsUnit z) :
    ∃ b, Atlas M u v x y z b ∧ IsAzumaya R (QAlg M b) ∧
      ∀ c : F, Atlas (algebraMap R F M) (algebraMap R F u) (algebraMap R F v)
        (algebraMap R F x) (algebraMap R F y) (algebraMap R F z) c →
      Nonempty (F ⊗[R] QAlg M b ≃ₐ[F] QAlg (algebraMap R F M) c) := by
  obtain ⟨b,hb,ha,_⟩ := local_atlas h₂ hm h nz
  refine ⟨b,hb,ha,?_⟩
  intro c hc
  obtain ⟨e⟩ := atlas_equiv (RingHom.id F) (fun _ => isUnit_iff_ne_zero.symm)
    (h.map (algebraMap R F)) (atlas_map (algebraMap R F) hb) hc
  exact ⟨(quaternionBaseChange F M b).trans e⟩

end Surface
end QuadraticFormsAndSpinorGenera
