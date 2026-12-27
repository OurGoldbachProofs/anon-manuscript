import CentralSimpleAlgebrasAndCubics.CentralTensor

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CentralSimpleAlgebrasAndCubics
namespace Central

open TensorProduct Module

theorem tensorCentral (F A B : Type*) [Field F] [Ring A] [Ring B]
    [Algebra F A] [Algebra F B] [Nontrivial A]
    [Algebra.IsCentral F A] [Algebra.IsCentral F B] : Algebra.IsCentral F (A ⊗[F] B) where
  out x hx := by
    classical
    have h := Subalgebra.mem_center_iff.mp hx
    obtain ⟨y, hy⟩ := right_of_central x (fun a => h _) (Module.Free.chooseBasis F B)
    let f : B →ₐ[F] A ⊗[F] B := Algebra.TensorProduct.includeRight
    have hf : Function.Injective f :=
      Algebra.TensorProduct.includeRight_injective (FaithfulSMul.algebraMap_injective F A)
    change x = f y at hy
    have hcy : y ∈ Subalgebra.center F B := by
      refine Subalgebra.mem_center_iff.mpr (fun b => hf ?_)
      rw [map_mul, map_mul, ← hy, h]
    obtain ⟨r, hr⟩ := (Algebra.IsCentral.mem_center_iff F).mp hcy
    exact ⟨r, (hy.trans ((congrArg f hr).trans (f.commutes r))).symm⟩

universe u v

/-- Package a finite-dimensional central simple algebra for the Brauer quotient. -/
def pack (F : Type u) (A : Type v) [Field F] [Ring A] [Algebra F A]
    [IsSimpleRing A] [Algebra.IsCentral F A] [FiniteDimensional F A] : CSA.{u,v} F :=
  { toAlgCat := AlgCat.of F A }

def classOf (F : Type u) (A : Type v) [Field F] [Ring A] [Algebra F A]
    [IsSimpleRing A] [Algebra.IsCentral F A] [FiniteDimensional F A] : BrauerGroup.{u,v} F :=
  Quotient.mk (Brauer.CSA_Setoid F) (pack F A)

def baseClass (F : Type u) [Field F] : BrauerGroup.{u,u} F :=
  classOf F F

end Central
end CentralSimpleAlgebrasAndCubics
