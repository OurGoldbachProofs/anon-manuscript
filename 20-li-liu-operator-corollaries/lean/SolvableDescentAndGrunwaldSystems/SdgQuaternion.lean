import SolvableDescentAndGrunwaldSystems.SdgBinaryDefects
import SolvableDescentAndGrunwaldSystems.SdgInvolution

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

theorem quaternion_squares :
    ∀ x : ZMod 2 × ZMod 2, x ≠ 0 → binaryDefect 1 1 x x = 1 := by decide

theorem dihedral_squares (x : ZMod 2 × ZMod 2) :
    binaryDefect 0 0 x x = x.2*x.1 := by simp [binaryDefect]

theorem quaternion_real_failure {H : Type*} [Group H]
    (ρ : H →* Multiplicative (ZMod 2 × ZMod 2)) (s : H) (hs : s*s = 1)
    (hn : (ρ s).toAdd ≠ 0) :
    ¬ ∃ u, solvesDefect (fun x y => binaryDefect 1 1 x.toAdd y.toAdd) ρ u := by
  apply real_place_obstruction _ (binary_cocycle 1 1) ρ s hs
  intro a
  rw [quaternion_squares _ hn]
  exact (show ∀ b : ZMod 2, b+b+1 ≠ 0 by decide) a

end SolvableDescentAndGrunwaldSystems
