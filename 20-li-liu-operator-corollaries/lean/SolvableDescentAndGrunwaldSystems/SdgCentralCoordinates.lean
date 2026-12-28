import SolvableDescentAndGrunwaldSystems.SdgBinaryDefects

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

/-! In a dihedral quotient the commutator detects exactly one pair of square classes. -/
def wedgeBit (x y : ZMod 2 × ZMod 2) := x.2*y.1 - y.2*x.1

theorem wedge_swap (x y : ZMod 2 × ZMod 2) : wedgeBit x y = -wedgeBit y x := by
  rw [wedgeBit,wedgeBit,neg_sub]

theorem wedge_unit : wedgeBit (1,0) (0,1) = 1 := by decide

theorem isolating_commutator {I J : Type*} [DecidableEq I] [DecidableEq J]
    (a i : I) (b j : J) :
    wedgeBit (if i=a then 1 else 0, 0) (0, if j=b then 1 else 0) =
      if (i,j) = (a,b) then 1 else 0 := by
  by_cases h : i = a <;> by_cases k : j = b <;> simp [h,k,wedgeBit]

end SolvableDescentAndGrunwaldSystems
