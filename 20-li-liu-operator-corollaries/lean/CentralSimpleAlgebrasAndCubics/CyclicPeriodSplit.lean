import CentralSimpleAlgebrasAndCubics.CyclicPeriodProduct

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace CentralSimpleAlgebrasAndCubics
namespace Cyclic

open TensorProduct

noncomputable section
variable {F : Type*} [Field F] {a b c ω : F}

def matrixJoin (F : Type*) [Field F] (m n : ℕ) :
    (Matrix (Fin m) (Fin m) F ⊗[F] Matrix (Fin n) (Fin n) F) ≃ₐ[F]
      Matrix (Fin (m*n)) (Fin (m*n)) F :=
  (Matrix.kroneckerAlgEquiv (Fin m) (Fin n) F).trans (Matrix.reindexAlgEquiv F F finProdFinEquiv)

def stabilize (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hw : IsPrimitiveRoot ω 3) :
    (Symbol a b ω ⊗[F] Symbol a c ω) ≃ₐ[F] (Symbol a (b*c) ω ⊗[F] Mat F) :=
  (productEquiv ha hb hc hw).trans <|
    Algebra.TensorProduct.congr AlgEquiv.refl (split_left one_ne_zero hc hw (s:=1) (by simp))

def swapLast (F U V W : Type*) [Field F] [Ring U] [Ring V] [Ring W]
    [Algebra F U] [Algebra F V] [Algebra F W] :
    ((U ⊗[F] V) ⊗[F] W) ≃ₐ[F] ((U ⊗[F] W) ⊗[F] V) :=
  (Algebra.TensorProduct.assoc F F F U V W).trans <|
    (Algebra.TensorProduct.congr AlgEquiv.refl (Algebra.TensorProduct.comm F V W)).trans <|
    (Algebra.TensorProduct.assoc F F F U W V).symm

def cubeSplit (ha : a ≠ 0) (hb : b ≠ 0) (hw : IsPrimitiveRoot ω 3) :
    ((Symbol a b ω ⊗[F] Symbol a b ω) ⊗[F] Symbol a b ω) ≃ₐ[F] Matrix (Fin 27) (Fin 27) F :=
  let hbb := mul_ne_zero hb hb
  let g := split_right ha (mul_ne_zero hbb hb) hw (s:=b) (by ring)
  let idm := AlgEquiv.refl (R := F) (A₁ := Mat F)
  let h := (stabilize ha hbb hb hw).trans <|
    (Algebra.TensorProduct.congr g idm).trans (matrixJoin F 3 3)
  (Algebra.TensorProduct.congr (stabilize ha hb hb hw)
    (AlgEquiv.refl (R:=F) (A₁:=Symbol a b ω))).trans <|
  (swapLast F (Symbol a (b*b) ω) (Mat F) (Symbol a b ω)).trans <|
  (Algebra.TensorProduct.congr h idm).trans <| matrixJoin F 9 3

end

end Cyclic
end CentralSimpleAlgebrasAndCubics

