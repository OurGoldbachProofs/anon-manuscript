import SolvableDescentAndGrunwaldSystems.SdgTrilinear

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

/-! A tame unit pairing kills the mixed increment of two unit directions. -/
variable {X A : Type*} [AddCommGroup X] [AddCommGroup A]

theorem tame_square (B : X →+ X →+ A) (U : Set X)
    (h : ∀ u ∈ U, ∀ v ∈ U, B u v = 0) (a b u v : X) (hu : u ∈ U) (hv : v ∈ U) :
    square (fun i j => B i j) a (a+u) b (b+v) = 0 := by
  rw [extract_pair,add_sub_cancel_left,add_sub_cancel_left]
  exact h u hu v hv

theorem affine_square (χ : X →+ A) (a : X) (x u y v : X) :
    square (fun i j => χ (a+i+j)) x u y v = 0 := by
  simp only [square,map_add]
  abel

end SolvableDescentAndGrunwaldSystems
