import MalleConjectureAndStackyTamagawaSystems.MstExteriorCocycle
import MalleConjectureAndStackyTamagawaSystems.MstCommutatorDefect

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MalleConjectureAndStackyTamagawaSystems

def basisOne := packVector (1,0,0,0) 0
def basisTwo := packVector (0,1,0,0) 0
def basisThree := packVector (0,0,1,0) 0
def basisFour := packVector (0,0,0,1) 0
def centerBit := packVector 0 (1,0,0,0,0)

theorem firstDefect : basisOne * basisTwo = basisTwo * basisOne * centerBit := rfl
theorem secondDefect : basisThree * basisFour = basisFour * basisThree * centerBit := rfl

theorem noGlobalPrimitive {A : Type*} [AddCommGroup A] (ι : ZMod 2 →+ A) (hi : ι 1 ≠ 0) :
    ¬coboundaryOn (liftedCocycle ι) Set.univ := by
  apply unequalDefects firstDefect secondDefect
  change ι 1 - ι 0 - ι 0 ≠ ι 0 - ι 0 - ι 0
  simpa using hi

end MalleConjectureAndStackyTamagawaSystems
