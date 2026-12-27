import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Bitwise

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace RotaLorentzianAndAbsorption

-- Occurrences carry labels 0 through 7. Repeated labels give parallel copies.
abbrev FourGrid := Fin 4 → Fin 4 → ℕ

def vamosInput : FourGrid :=
  ![![5,2,0,1],![0,1,3,4],![6,4,5,3],![4,5,1,5]]

def vamosTest (v : Fin 4 → ℕ) : Bool :=
  let a := v 0
  let b := v 1
  let c := v 2
  let d := v 3
  let m : ℕ := (1 <<< a) ||| (1 <<< b) ||| (1 <<< c) ||| (1 <<< d)
  a < 8 && b < 8 && c < 8 && d < 8 &&
    a != b && a != c && a != d && b != c && b != d && c != d &&
    m != 15 && m != 51 && m != 195 && m != 60 && m != 204

def fourSolved (g : FourGrid) : Bool :=
  vamosTest (g 0) && vamosTest (g 1) && vamosTest (g 2) && vamosTest (g 3)

def moveFour (g : FourGrid) (i a b : Fin 4) : FourGrid :=
  fun k j => if j = i then
    (if k = a then g b j else if k = b then g a j else g k j)
  else g k j

theorem vamosRows :
    fourSolved (fun i c => vamosInput c i) = true ∧
    vamosTest (vamosInput 0) = true ∧ vamosTest (vamosInput 1) = true ∧
    vamosTest (vamosInput 2) = true ∧ vamosTest (vamosInput 3) = false := by
  decide +kernel

set_option maxHeartbeats 6000000 in
theorem radiusTwoTrap :
    ∀ i a b j c d : Fin 4,
      fourSolved (moveFour (moveFour vamosInput i a b) j c d) = false := by
  decide +kernel

theorem radiusThreeRepair :
    let g := moveFour vamosInput 1 0 3
    let h := moveFour g 0 0 1
    (vamosTest (g 1) && vamosTest (g 2) && vamosTest (g 3)) = true ∧
    (vamosTest (h 1) && vamosTest (h 2) && vamosTest (h 3)) = true ∧
    fourSolved (moveFour h 0 0 2) = true := by
  decide +kernel

end RotaLorentzianAndAbsorption
