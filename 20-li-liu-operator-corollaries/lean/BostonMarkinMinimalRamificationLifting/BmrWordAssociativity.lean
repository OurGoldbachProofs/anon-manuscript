import BostonMarkinMinimalRamificationLifting.BmrWordProduct

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

variable {R ι : Type} [CommRing R]

def times (r : R) (a : Words R ι) : Words R ι := fun w => r * a w

theorem conv_scale (r : R) (a b : Words R ι) :
    convolution (times r a) b = times r (convolution a b) := by
  funext w
  induction w generalizing a with
  | nil => exact mul_assoc _ _ _
  | cons i w ih =>
    change r * a [] * b (i::w) + convolution (times r (fox i a)) b w =
      r * (a [] * b (i::w) + convolution (fox i a) b w)
    rw [ih, mul_add, mul_assoc]
    rfl
    
theorem fox_product (i : ι) (a b : Words R ι) :
    fox i (convolution a b) = times (a []) (fox i b) + convolution (fox i a) b := rfl

theorem conv_associative (f g h : Words R ι) :
    convolution (convolution f g) h = convolution f (convolution g h) := by
  funext w
  induction w generalizing f with
  | nil => exact mul_assoc _ _ _
  | cons i w ih =>
    rw [convolution_cons, fox_product, conv_add_left, conv_scale]
    change f [] * g [] * h (i::w) + (f [] * convolution (fox i g) h w +
      convolution (convolution (fox i f) g) h w) =
      f [] * (g [] * h (i::w) + convolution (fox i g) h w) +
      convolution (fox i f) (convolution g h) w
    rw [ih]
    ring

end BostonMarkinMinimalRamificationLifting

end
