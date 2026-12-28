import BostonMarkinMinimalRamificationLifting.BmrWordAssociativity

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

variable {R ι : Type} [CommRing R]

theorem conv_zero_left (a : Words R ι) : convolution 0 a = 0 := by
  have h := conv_add_left (0 : Words R ι) 0 a
  rw [zero_add] at h
  exact (add_left_cancel (h.symm.trans (add_zero _).symm))

theorem conv_zero_right (a : Words R ι) : convolution a 0 = 0 := by
  have h := conv_add_right a 0 0
  rw [zero_add] at h
  exact (add_left_cancel (h.symm.trans (add_zero _).symm))

theorem conv_right_id (a : Words R ι) : convolution a delta = a := by
  funext w
  induction w generalizing a with
  | nil => exact mul_one _
  | cons i w ih =>
    rw [convolution_cons, delta, mul_zero, zero_add, ih]
    rfl

theorem conv_left_id (a : Words R ι) : convolution delta a = a := by
  funext w
  cases w with
  | nil => exact one_mul _
  | cons i w =>
    change 1 * a (i::w) + convolution 0 a w = a (i::w)
    rw [conv_zero_left,one_mul]
    exact add_zero _

instance wordRing : Ring (Words R ι) where
  mul := convolution
  one := delta
  mul_assoc := conv_associative
  one_mul := conv_left_id
  mul_one := conv_right_id
  right_distrib := conv_add_left
  left_distrib := conv_add_right
  zero_mul := conv_zero_left
  mul_zero := conv_zero_right

end BostonMarkinMinimalRamificationLifting

end
