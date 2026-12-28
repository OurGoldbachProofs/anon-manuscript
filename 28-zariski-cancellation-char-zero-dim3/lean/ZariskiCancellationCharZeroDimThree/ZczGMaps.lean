import ZariskiCancellationCharZeroDimThree.ZczGRelations
import ZariskiCancellationCharZeroDimThree.ZczGTransfer
import ZariskiCancellationCharZeroDimThree.ZczGEquation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ZariskiCancellationCharZeroDimThree

variable {R : Type*} [CommRing R]

/-- Affine parameters indexed by x,u,a,b supply x,y,z,t and the extra coordinate w. -/
def guptaForward (m : ℕ) (r : Fin 4 → R) : (Fin 4 → R) × R :=
  let x := r 0
  let u := r 1
  let a := r 2
  let b := r 3
  let d := x ^ m
  let z := guptaP u + d * a
  let t := u ^ 4 + d * b
  let c := guptaC d u a b
  let y := b + d * c ^ 2
  let w := a + c * guptaDelta (guptaQ z t) (u ^ 2)
  (![x,y,z,t], w)

/-- Inverse polynomial formulas, valid without inverting x. -/
def guptaBack (m : ℕ) (v : Fin 4 → R) (w : R) : Fin 4 → R :=
  let x := v 0
  let y := v 1
  let z := v 2
  let t := v 3
  let d := x ^ m
  let u := guptaH z t + d * w
  let c := guptaD d y z t w
  let a := w + c * guptaDelta (guptaQ z t) (u ^ 2)
  let b := y + d * c ^ 2
  ![x,u,a,b]

theorem gupta_forward_eqn [CharP R 2] (m : ℕ) (r : Fin 4 → R) :
    let v := (guptaForward m r).1
    v 0 ^ m * v 1 = v 2 ^ 4 + v 3 + v 3 ^ 6 :=
  gupta_y_relation (r 0 ^ m) (r 1) (r 3) (guptaC (r 0 ^ m) (r 1) (r 2) (r 3)) _ _
    (gupta_q_forward _ _ _ _) rfl

end ZariskiCancellationCharZeroDimThree
