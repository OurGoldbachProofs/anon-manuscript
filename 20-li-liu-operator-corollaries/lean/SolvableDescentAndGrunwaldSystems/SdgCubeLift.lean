import SolvableDescentAndGrunwaldSystems.SdgMultiplicative

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

variable {X Y Z H : Type*} [CommGroup H]

theorem row_quotient (a : H) (b : X → H) (c : Y → H) (d : Z → H)
    (x u : X) (y : Y) (z : Z) :
    gridProduct a b c d u y z / gridProduct a b c d x y z = b u / b x := by
  unfold gridProduct
  rw [div_eq_div_iff_mul_eq_mul]
  ac_rfl

theorem cube_rebase (a : H) (b : X → H) (c : Y → H) (d : Z → H)
    (x u : X) (y v : Y) (z w : Z) :
    gridProduct a b c d u v w = gridProduct a b c d x y z *
      (b u / b x) * (c v / c y) * (d w / d z) := by
  unfold gridProduct
  calc
    _ = a * ((b x * (b u / b x)) * (c y * (c v / c y))) * (d z * (d w / d z)) := by
      simp only [mul_div_cancel]
      ac_rfl
    _ = _ := by ac_rfl

theorem freeze_rows (a h : H) (b : X → H) (c : Y → H) (d : Z → H)
    (x : X) (y : Y) (z : Z) :
    gridProduct (a*h) b c d x y z = gridProduct a b c d x y z * h := by
  unfold gridProduct
  ac_rfl

end SolvableDescentAndGrunwaldSystems
