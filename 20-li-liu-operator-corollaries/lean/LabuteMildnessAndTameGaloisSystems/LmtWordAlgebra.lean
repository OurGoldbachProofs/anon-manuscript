import LabuteMildnessAndTameGaloisSystems.LmtOrderedWeights
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.FreeMonoid.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

abbrev WordAlgebra (A K : Type) [Field K] := MonoidAlgebra K (FreeMonoid A)

variable {A K : Type} [Field K]

def word (K : Type) [Field K] (s : List A) : WordAlgebra A K :=
  MonoidAlgebra.single (FreeMonoid.ofList s) 1

theorem word_mul (K : Type) [Field K] (s t : List A) :
    word K s * word K t = word K (s++t) := by
  rw [word,word,word,MonoidAlgebra.single_mul_single,one_mul,FreeMonoid.ofList_append]

def Homogeneous (w : A → ℕ) (n : ℕ) (f : WordAlgebra A K) : Prop :=
  ∀ m ∈ f.coeff.support, weight w m.toList = n

theorem word_grade (w : A → ℕ) (s : List A) (K : Type) [Field K] :
    Homogeneous w (weight w s) (word K s) := by
  classical
  intro m h
  simp [word] at h
  subst m
  rfl

end LabuteMildnessAndTameGaloisSystems

end
