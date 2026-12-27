import Mathlib
import OddCoveringSystemsDistortion.CoverAmbient
import OddCoveringSystemsDistortion.CoverBridge
import OddCoveringSystemsDistortion.CoverCyclotomy
import OddCoveringSystemsDistortion.CoverExamples
import OddCoveringSystemsDistortion.CoverSurvivors
import OddCoveringSystemsDistortion.CoverSparse
import OddCoveringSystemsDistortion.CoverSupport
import OddCoveringSystemsDistortion.CoverWalls

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace OddCoveringSystemsDistortion

variable {L : List Class}

theorem hough_nielsen_int (hp : Proper L) (hd : Distinct L) (hc : CoversInt L) :
    ∃ c ∈ L, 2 ∣ c.2 ∨ 3 ∣ c.2 :=
  two_or_three hp hd ((covers_iff_int hp).mpr hc)

theorem odd_squarefree_int (hp : Proper L) (hd : Distinct L)
    (ho : ∀ c ∈ L, Odd c.2) (hf : ∀ c ∈ L, Squarefree c.2) : ¬CoversInt L :=
  fun hc => bbmst_squarefree hp hd ho hf ((covers_iff_int hp).mpr hc)

end OddCoveringSystemsDistortion

#print axioms OddCoveringSystemsDistortion.hough_nielsen_int
#print axioms OddCoveringSystemsDistortion.odd_squarefree_int
