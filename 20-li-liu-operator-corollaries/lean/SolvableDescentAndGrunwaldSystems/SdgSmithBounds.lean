import SolvableDescentAndGrunwaldSystems.SdgSmithCounting

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

variable {A : Type*} [AddCommGroup A] [Fintype A]

theorem smith_box (l w h : ℕ)
    (hc : (Fintype.card A - 1) ^ ((l+1)*(w+1)*(h+1)) < Fintype.card A ^ (l*w*h)) :
    ∃ g : Fin h → Fin w → Fin l → A, forcesAll g :=
  smith_rectangular (by simpa only [pow_mul] using hc)

set_option exponentiation.threshold 4000
theorem smith_ternary :
    ∃ g : Fin 7 → Fin 7 → Fin 7 → ZMod 3, forcesAll g := by
  apply smith_box
  rw [ZMod.card]
  decide +kernel

theorem smith_four_colors (ha : Fintype.card A = 4) :
    ∃ g : Fin 13 → Fin 13 → Fin 13 → A, forcesAll g := by
  apply smith_box
  rw [ha]
  decide +kernel

end SolvableDescentAndGrunwaldSystems
