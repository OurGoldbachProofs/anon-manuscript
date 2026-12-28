import LabuteMildnessAndTameGaloisSystems.LmtAvoidance
import Mathlib.LinearAlgebra.Dimension.Constructions

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace LabuteMildnessAndTameGaloisSystems

variable {A J D K : Type} [Field K] [Fintype D]
variable {W : J → List A} {w : A → ℕ}

structure System (W : J → List A) (w : A → ℕ) (D K : Type) where
  rhs : J → D → List A
  coeff : J → D → K
  rank : List A → ℕ
  homogeneous : ∀ i d, weight w (rhs i d) = weight w (W i)
  lower : ∀ i d (a b : List A), rank (a ++ rhs i d ++ b) < rank (a ++ W i ++ b)

def values (R : System W w D K) (f : List A → K) (a : List A) (i : J) (b : List A) : K :=
  ∑ d, R.coeff i d * f (a ++ R.rhs i d ++ b)

def Consistent (R : System W w D K) (f : List A → K) (s : List A) : Prop :=
  ∀ a i b, s = a ++ W i ++ b → f s = values R f a i b

end LabuteMildnessAndTameGaloisSystems

namespace LabuteMildnessAndTameGaloisSystems

variable {A J D K : Type} {W : J → List A} {w : A → ℕ}

theorem replacement_degree (R : System W w D K) (a b : List A) (i : J) (d : D) :
    weight w (a ++ R.rhs i d ++ b) = weight w (a ++ W i ++ b) := by
  simp only [weight_append,R.homogeneous]

end LabuteMildnessAndTameGaloisSystems

end
