import CentralSimpleAlgebrasAndCubics.CentralTensor

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! Azumaya property of a quaternion algebra with unit parameters.
A scaled real-part projection in the enveloping algebra gives all rank-one maps. -/

namespace CentralSimpleAlgebrasAndCubics
namespace Surface

open TensorProduct MulOpposite

variable {R : Type*} [CommRing R]

abbrev QAlg (M b : R) := QuaternionAlgebra R M 0 b

def qi (M b : R) : QAlg M b := ⟨0,1,0,0⟩
def qj (M b : R) : QAlg M b := ⟨0,0,1,0⟩
def qk (M b : R) : QAlg M b := ⟨0,0,0,1⟩

noncomputable def realProjector (M b : R) : QAlg M b ⊗[R] (QAlg M b)ᵐᵒᵖ :=
  (M*b) • (1 ⊗ₜ[R] op 1) +
  b • (qi M b ⊗ₜ[R] op (qi M b)) +
  M • (qj M b ⊗ₜ[R] op (qj M b)) -
      (qk M b ⊗ₜ[R] op (qk M b))

variable {M b : R}

theorem realProjector_apply (q : QAlg M b) :
    AlgHom.mulLeftRight R (QAlg M b) (realProjector M b) q =
      (4*M*b*q.re) • (1 : QAlg M b) := by
  simp only [realProjector, map_sub, map_add, map_smul, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, AlgHom.mulLeftRight_apply,unop_op]
  apply QuaternionAlgebra.ext <;> simp [qi,qj,qk] <;> ring

noncomputable def slice (t : R) (a c : QAlg M b) : QAlg M b ⊗[R] (QAlg M b)ᵐᵒᵖ :=
  (a ⊗ₜ[R] op 1) * (t • realProjector M b) * (c ⊗ₜ[R] op 1)

theorem slice_apply {t : R} (ht : 4*M*b*t = 1) (a c q : QAlg M b) :
    AlgHom.mulLeftRight R (QAlg M b) (slice t a c) q = (c*q).re • a := by
  rw [slice,map_mul,map_mul,map_smul,mul_apply_eq_comp,mul_apply_eq_comp,
    LinearMap.smul_apply,AlgHom.mulLeftRight_apply,unop_op,mul_one,AlgHom.mulLeftRight_apply,unop_op,mul_one,realProjector_apply,
    smul_smul,show t*(4*M*b*(c*q).re) = (c*q).re by linear_combination (c*q).re * ht,
    mul_smul_comm,mul_one]

theorem quaternion_coordinates (q : QAlg M b) :
    q.re • (1 : QAlg M b) + q.imI • qi M b + q.imJ • qj M b + q.imK • qk M b = q := by
  apply QuaternionAlgebra.ext <;> simp [qi,qj,qk]

theorem quaternion_dual {s t : R} (hs : M*s = 1) (ht : b*t = 1) (q : QAlg M b) :
    ((s • qi M b)*q).re = q.imI ∧
    ((t • qj M b)*q).re = q.imJ ∧
    (((-(s*t)) • qk M b)*q).re = q.imK := by
  simp [qi,qj,qk]
  refine ⟨?_,?_,?_⟩
  · linear_combination q.imI * hs
  · linear_combination q.imJ * ht
  · linear_combination b*t*q.imK * hs + q.imK * ht

theorem enveloping_surj (h₂ : IsUnit (2 : R)) (hm : IsUnit M) (hb : IsUnit b) :
    Function.Surjective (AlgHom.mulLeftRight R (QAlg M b)) := by
  obtain ⟨s,hs⟩ := hm.exists_right_inv
  obtain ⟨t,ht⟩ := hb.exists_right_inv
  have h₄ : IsUnit (4 : R) := by rw [show (4 : R) = 2 * 2 by ring]; exact h₂.mul h₂
  obtain ⟨d,hd⟩ := ((h₄.mul hm).mul hb).exists_right_inv
  intro f
  refine ⟨slice d (f 1) 1 + slice d (f (qi M b)) (s • qi M b) +
    slice d (f (qj M b)) (t • qj M b) + slice d (f (qk M b)) (-(s*t) • qk M b), ?_⟩
  apply LinearMap.ext
  intro q
  obtain ⟨hi,hj,hk⟩ := quaternion_dual hs ht q
  simp only [map_add,LinearMap.add_apply,slice_apply hd,one_mul,hi,hj,hk]
  simpa only [map_add,map_smul] using congrArg f (quaternion_coordinates q)

theorem quaternion_azumaya (h₂ : IsUnit (2 : R)) (hm : IsUnit M) (hb : IsUnit b) :
    IsAzumaya R (QuaternionAlgebra R M 0 b) where
  eq_of_smul_eq_smul := by
    intro a c h
    have he := congrArg QuaternionAlgebra.re (h (1 : QAlg M b))
    simpa using he
  bij := by
    apply OrzechProperty.bijective_of_surjective_of_finrank_le
      (AlgHom.mulLeftRight R (QAlg M b)).toLinearMap (enveloping_surj h₂ hm hb)
    nontriviality R
    rw [Module.finrank_tensorProduct]
    change _ ≤ Module.finrank R (QAlg M b →ₗ[R] QAlg M b)
    rw [Module.finrank_linearMap,← (opLinearEquiv R (M := QAlg M b)).finrank_eq]

universe u
variable {F : Type u} [Field F]

theorem ideal_preserved {A : Type*} [Ring A] [Algebra F A]
    (I : Ideal A) [I.IsTwoSided] {x : A} (hx : x ∈ I) (t : A ⊗[F] Aᵐᵒᵖ) :
    AlgHom.mulLeftRight F A t x ∈ I := by
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    rw [AlgHom.mulLeftRight_apply]
    exact I.mul_mem_right _ (I.mul_mem_left a hx)
  | add r s hr hs =>
    rw [map_add,LinearMap.add_apply]
    exact I.add_mem hr hs

theorem simple_azumaya (F A : Type*) [Field F] [Ring A] [Nontrivial A] [Algebra F A]
    [IsAzumaya F A] : IsSimpleRing A := by
  refine isSimpleRing_iff_isTwoSided_imp.mpr ⟨inferInstance,?_⟩
  intro I hi
  by_cases h : I = ⊥
  · exact .inl h
  right
  obtain ⟨x,hx,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one F hn
  obtain ⟨t,ht⟩ := (IsAzumaya.bij (R := F) (A := A)).2 (f.smulRight (1 : A))
  have e := ideal_preserved I hx t
  rw [ht, LinearMap.smulRight_apply,hf,one_smul] at e
  exact (Ideal.eq_top_iff_one I).mpr e

end Surface

open Surface TensorProduct
variable {F : Type*} [Field F] [NeZero (2 : F)] {a b c d : F}

theorem quaternion_simple (ha : a ≠ 0) (hb : b ≠ 0) :
    IsSimpleRing (QuaternionAlgebra F a 0 b) := by
  let _ := quaternion_azumaya (isUnit_iff_ne_zero.mpr (NeZero.ne _))
    (isUnit_iff_ne_zero.mpr ha) (isUnit_iff_ne_zero.mpr hb)
  exact simple_azumaya F _

theorem biquaternion_simple (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    IsSimpleRing (QuaternionAlgebra F a 0 b ⊗[F] QuaternionAlgebra F c 0 d) := by
  let _ := quaternion_azumaya (isUnit_iff_ne_zero.mpr (NeZero.ne _))
    (isUnit_iff_ne_zero.mpr ha) (isUnit_iff_ne_zero.mpr hb)
  let _ := quaternion_simple ha hb
  let _ := quaternion_simple hc hd
  exact Central.simpleTensor F _ _

end CentralSimpleAlgebrasAndCubics
