import ZariskiCancellationCharZeroDimThree.ZczGShift

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {R : Type*} [CommRing R] [CharP R 2]

/-- If the chart has the indicated values of q and t then y satisfies the equation. -/
theorem gupta_y_relation (d u b c z t : R)
    (hq : guptaQ z t = u ^ 2 + d * c) (ht : t = u ^ 4 + d * b) :
    d * (b + d * c ^ 2) = z ^ 4 + t + t ^ 6 := by
  rw [gupta_split, hq, gupta_square, ht, add_comm (u ^ 4) (d * _), add_assoc,
    CharTwo.add_cancel_left, add_comm, mul_add]

/-- Conversely the required t-shift is a polynomial in the cylinder coordinates. -/
theorem gupta_t_relation (d u c y z t : R)
    (hq : guptaQ z t = u ^ 2 + d * c) (hy : d * y = z ^ 4 + t + t ^ 6) :
    t = u ^ 4 + d * (y + d * c ^ 2) := by
  rw [gupta_split, hq, gupta_square] at hy
  rw [mul_add, hy, add_right_comm (u ^ 4 + _) t, CharTwo.add_cancel_right,
    CharTwo.add_cancel_left]

theorem gupta_w_relation (d u a c z t : R)
    (hq : guptaQ z t = u ^ 2 + d * c) (hz : z = guptaP u + d * a) :
    guptaH z t + d * (a + c * guptaDelta (guptaQ z t) (u ^ 2)) = u := by
  rw [guptaH, hq, gupta_cube, hz, guptaP, mul_add]
  have hu := CharTwo.add_self_eq_zero ((u ^ 2) ^ 3)
  have ha := CharTwo.add_self_eq_zero (d * a)
  have hc := CharTwo.add_self_eq_zero (d * (c * guptaDelta (u ^ 2 + d * c) (u ^ 2)))
  set e := d * (c * guptaDelta (u ^ 2 + d * c) (u ^ 2))
  calc
    _ = u + ((u ^ 2) ^ 3 + (u ^ 2) ^ 3) + (d * a + d * a) + (e + e) := by ring
    _ = u := by rw [hu, ha, hc, add_zero, add_zero, add_zero]

theorem gupta_z_relation (d u c z t w : R)
    (hq : guptaQ z t = u ^ 2 + d * c) (hu : u = guptaH z t + d * w) :
    z = guptaP u + d * (w + c * guptaDelta (guptaQ z t) (u ^ 2)) := by
  have hz : u = z + ((u ^ 2) ^ 3 + d * (c * guptaDelta (guptaQ z t) (u ^ 2))) + d * w := by
    rw [hq, ← gupta_cube, ← hq]
    exact hu
  rw [guptaP, mul_add, add_assoc u, add_comm (d * w), ← add_assoc ((u ^ 2) ^ 3)]
  rw [add_assoc z] at hz
  exact CharTwo.add_eq_iff_eq_add.mp hz.symm

end ZariskiCancellationCharZeroDimThree
