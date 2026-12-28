import ZariskiCancellationCharZeroDimThree.ZczGMaps

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {R : Type*} [CommRing R] [CharP R 2]

/-- The affine parameters are recovered exactly, including in the fiber x = 0. -/
theorem gupta_left (m : ℕ) (r : Fin 4 → R) :
    guptaBack m (guptaForward m r).1 (guptaForward m r).2 = r := by
  let d := r 0 ^ m
  let u := r 1
  let a := r 2
  let b := r 3
  let z := guptaP u + d * a
  let t := u ^ 4 + d * b
  let c := guptaC d u a b
  let y := b + d * c ^ 2
  let w := a + c * guptaDelta (guptaQ z t) (u ^ 2)
  have hq : guptaQ z t = u ^ 2 + d * c := gupta_q_forward d u a b
  have hu : guptaH z t + d * w = u := gupta_w_relation d u a c z t hq rfl
  have hc : guptaD d y z t w = c := gupta_transfer d u a b c y z t w hq rfl rfl rfl
  change ![r 0, guptaH z t + d * w, w + guptaD d y z t w *
    guptaDelta (guptaQ z t) ((guptaH z t + d * w) ^ 2), y + d * guptaD d y z t w ^ 2] = r
  rw [hu, hc, show w + c * guptaDelta (guptaQ z t) (u ^ 2) = a from CharTwo.add_cancel_right _ _,
    show y + d * c ^ 2 = b from CharTwo.add_cancel_right _ _]
  exact gupta_tuple r

/-- On the hypersurface all five coordinates are recovered, including the free one. -/
theorem gupta_right (m : ℕ) (v : Fin 4 → R) (w : R)
    (he : v 0 ^ m * v 1 = v 2 ^ 4 + v 3 + v 3 ^ 6) :
    guptaForward m (guptaBack m v w) = (v,w) := by
  let d := v 0 ^ m
  let y := v 1
  let z := v 2
  let t := v 3
  let u := guptaH z t + d * w
  let c := guptaD d y z t w
  let a := w + c * guptaDelta (guptaQ z t) (u ^ 2)
  let b := y + d * c ^ 2
  have hq : guptaQ z t = u ^ 2 + d * c := gupta_q_backward d y z t w he
  have ht : t = u ^ 4 + d * b := gupta_t_relation d u c y z t hq he
  have hz : z = guptaP u + d * a := gupta_z_relation d u c z t w hq rfl
  have hy : y = b + d * c ^ 2 := (CharTwo.add_cancel_right _ _).symm
  have hw : w = a + c * guptaDelta (guptaQ z t) (u ^ 2) := (CharTwo.add_cancel_right _ _).symm
  have hc : c = guptaC d u a b := gupta_transfer d u a b c y z t w hq ht hy hw
  change (![v 0, b + d * guptaC d u a b ^ 2, guptaP u + d * a, u ^ 4 + d * b],
    a + guptaC d u a b * guptaDelta (guptaQ (guptaP u + d * a) (u ^ 4 + d * b)) (u ^ 2)) = (v,w)
  rw [← hc, ← ht, ← hz, ← hy, ← hw]
  exact Prod.ext (gupta_tuple v) rfl

end ZariskiCancellationCharZeroDimThree
