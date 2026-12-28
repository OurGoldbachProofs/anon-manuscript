import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Order

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

abbrev BinaryRing (G : Type) [Group G] := MonoidAlgebra (ZMod 2) G

variable {G : Type} [Group G]

def basisElt (c : G) : BinaryRing G := MonoidAlgebra.single c 1

theorem basis_square {c : G} (h : c*c=1) : basisElt c * basisElt c = 1 := by
  rw [basisElt,MonoidAlgebra.single_mul_single,h,one_mul]
  rfl

def FixedAreNorms {R : Type} [Ring R] (t : R) (M : Type) [AddCommGroup M] [Module R M]
     : Prop :=
  ∀ x : M, t • x = x → ∃ y : M, y + t • y = x

end LabuteMildnessAndTameGaloisSystems

end
