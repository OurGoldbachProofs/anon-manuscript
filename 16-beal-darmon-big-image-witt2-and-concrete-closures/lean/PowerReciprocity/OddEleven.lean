import OddHilbert
import OddElevenFinal

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000

namespace OddHilbert

theorem primes11 : primeData 11 left11 rows11 := by
  norm_num [primeData, left11, rows11, row5, row16, row27, row38, row49, row60,
    row71, row82, row93, row104, row115]

theorem eleventh : exclusion 11 2 459 8 1 left11 rows11 :=
  exclusion_of_certificate primes11 table11

theorem eleventhObstruction : obstruction 11 2 459 8 1 left11 rows11 :=
  integral_obstruction guard11 eleventh

#print axioms eleventhObstruction
#print axioms primes11
#print axioms eleventh
end OddHilbert
