import OddHilbert

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

namespace OddHilbert

def left34 : List Entry := [⟨2, 1, 2, 2, 1⟩, ⟨17, 7, 2, 2, 0⟩]

theorem guard34 : guard 3 3 34 := by decide +kernel
theorem primes34 : primeData 3 left34 rows3 := by decide +kernel
theorem table34 : certificate 3 3 34 1 2 left34 rows3 := by decide +kernel

theorem cubic34 : exclusion 3 3 34 1 2 left34 rows3 :=
  exclusion_of_certificate primes34 table34

theorem cubic34Obstruction : obstruction 3 3 34 1 2 left34 rows3 :=
  integral_obstruction guard34 cubic34

#print axioms guard34
#print axioms primes34
#print axioms table34
#print axioms cubic34
#print axioms cubic34Obstruction

end OddHilbert

