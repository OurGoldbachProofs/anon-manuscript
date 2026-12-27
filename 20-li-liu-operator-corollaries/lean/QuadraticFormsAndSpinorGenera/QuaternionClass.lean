import QuadraticFormsAndSpinorGenera.QuaternionAtlas

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

/-! The common class of the local presentations in the field Brauer set. -/

namespace QuadraticFormsAndSpinorGenera
namespace Surface

open TensorProduct MulOpposite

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

variable [NeZero (2 : F)] {M b c a d x y z : F}
def sizeOne (K A : Type*) [Field K] [Ring A] [Algebra K A] :
    Matrix (Fin 1) (Fin 1) A ≃ₐ[K] A where
  toFun P := P 0 0
  invFun x := Matrix.of (fun _ _ => x)
  left_inv P := by ext i j; fin_cases i; fin_cases j; rfl
  right_inv _ := rfl
  map_mul' P Q := by simp [Matrix.mul_apply]
  map_add' _ _ := rfl
  commutes' x := by rw [Algebra.algebraMap_eq_smul_one (A := Matrix (Fin 1) (Fin 1) A)]; simp [Algebra.smul_def]


def quaternionCSA (hm : M ≠ 0) (hb : b ≠ 0) : CSA.{u,u} F := by
  have : IsAzumaya F (QAlg M b) := quaternion_azumaya (isUnit_iff_ne_zero.mpr (NeZero.ne _))
    (isUnit_iff_ne_zero.mpr hm) (isUnit_iff_ne_zero.mpr hb)
  have : IsSimpleRing (QAlg M b) := simple_azumaya F (QAlg M b)
  exact ⟨AlgCat.of F (QAlg M b)⟩

def quaternionClass (hm : M ≠ 0) (hb : b ≠ 0) : BrauerGroup.{u,u} F :=
  Quotient.mk (Brauer.CSA_Setoid F) (quaternionCSA hm hb)

def trivialClass (F : Type u) [Field F] : BrauerGroup.{u,u} F :=
  Quotient.mk (Brauer.CSA_Setoid F) ⟨AlgCat.of F F⟩

theorem class_eq_of_equiv (hm : M ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (e : QAlg M b ≃ₐ[F] QAlg M c) : quaternionClass hm hb = quaternionClass hm hc := by
  apply Quotient.sound
  exact ⟨1,1,one_ne_zero,one_ne_zero,⟨e.mapMatrix (m := Fin 1)⟩⟩

theorem class_split (hm : M ≠ 0) (hb : b ≠ 0) (hs : IsSquare M) :
    quaternionClass hm hb = trivialClass F := by
  obtain ⟨s,h⟩ := hs
  have e := splitQuaternion s hm (by rw [sq,← h]) hb
  apply Quotient.sound
  exact ⟨1,2,one_ne_zero,by decide,⟨(sizeOne F (QAlg M b)).trans e⟩⟩

theorem atlas_class (hm : M ≠ 0) (h : On M a d x y z)
    (hb : Atlas M a d x y z b) (hc : Atlas M a d x y z c) :
    quaternionClass hm hb.unit.ne_zero = quaternionClass hm hc.unit.ne_zero := by
  obtain ⟨e⟩ := atlas_equiv (RingHom.id F) (fun _ => isUnit_iff_ne_zero.symm) h hb hc
  exact class_eq_of_equiv hm _ _ e

theorem point_class (hm : M ≠ 0) (h : On M a d x y z) (nz : Nonzero a d x y z) :
    ∃! B : BrauerGroup.{u,u} F, ∀ t, ∀ ht : Atlas M a d x y z t,
      quaternionClass hm ht.unit.ne_zero = B := by
  obtain ⟨b,hb⟩ := atlas_exists (RingHom.id F) (fun _ => isUnit_iff_ne_zero.symm)
    (isUnit_iff_ne_zero.mpr (NeZero.ne _)) (isUnit_iff_ne_zero.mpr hm) h nz
  exact ⟨quaternionClass hm hb.unit.ne_zero,fun _ ht => atlas_class hm h ht hb,
    fun _ hB => (hB b hb).symm⟩

end Surface
end QuadraticFormsAndSpinorGenera
