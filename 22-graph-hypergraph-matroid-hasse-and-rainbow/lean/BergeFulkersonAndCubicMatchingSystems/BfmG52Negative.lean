import BergeFulkersonAndCubicMatchingSystems.BfmPoleVerify
import BergeFulkersonAndCubicMatchingSystems.BfmPetersenMap
import BergeFulkersonAndCubicMatchingSystems.BfmG52

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace Bfm

namespace G52

/-- The restriction proof works one four-pole at a time.
    No condition is imposed on colours outside its eight vertices. -/
theorem noPetersen : ¬ Petersen star := by
  rintro ⟨p,h⟩
  let c := fun e => (p e).val
  have hl (v : Fin 52) : Line (c (star v).1) (c (star v).2.1) (c (star v).2.2) := by
    obtain ⟨j,hj⟩ := h v
    exact starLine hj
  have b (e : Fin 78) : c e < 15 := (p e).isLt
  have w0 : inRow 2 (fourPole (c 11) (c 13)) (c 2) (c 6) = true :=
    restrictW (certifyW _ (b 4))
      (hl 6) (hl 1) (hl 5) (hl 7) (hl 3) (hl 4) (hl 0) (hl 2)
  have w1 : inRow 2 (fourPole (c 11) (c 19)) (c 24) (c 26) = true :=
    restrictW (certifyW _ (b 17))
      (hl 9) (hl 14) (hl 8) (hl 10) (hl 11) (hl 12) (hl 13) (hl 15)
  have w2 : inRow 2 (fourPole (c 38) (c 40)) (c 6) (c 33) = true :=
    restrictW (certifyW _ (b 31))
      (hl 23) (hl 18) (hl 22) (hl 24) (hl 20) (hl 21) (hl 17) (hl 19)
  have w3 : inRow 2 (fourPole (c 38) (c 46)) (c 26) (c 52) = true :=
    restrictW (certifyW _ (b 44))
      (hl 26) (hl 31) (hl 25) (hl 27) (hl 28) (hl 29) (hl 30) (hl 32)
  have w4 : inRow 2 (fourPole (c 63) (c 65)) (c 33) (c 2) = true :=
    restrictW (certifyW _ (b 57))
      (hl 40) (hl 35) (hl 39) (hl 41) (hl 37) (hl 38) (hl 34) (hl 36)
  have w5 : inRow 2 (fourPole (c 63) (c 71)) (c 52) (c 24) = true :=
    restrictW (certifyW _ (b 69))
      (hl 43) (hl 48) (hl 42) (hl 44) (hl 45) (hl 46) (hl 47) (hl 49)
  have a0 : inRow 11 (arm (c 27) (c 2) (c 24)) (c 6) (c 26) = true :=
    restrictF (certifyF _ (b 27)) (hl 16) (b 11) w0 w1
  have a1 : inRow 11 (arm (c 53) (c 6) (c 26)) (c 33) (c 52) = true :=
    restrictF (certifyF _ (b 53)) (hl 33) (b 38) w2 w3
  have a2 : inRow 11 (arm (c 77) (c 33) (c 52)) (c 2) (c 24) = true :=
    restrictF (certifyF _ (b 77)) (hl 50) (b 63) w4 w5
  exact excludeRing (certifyRing _ (b 27)) (hl 51) (b 2) (b 24) a0 a1 a2

theorem noThree : ¬ Three star := fun h => noPetersen (threePetersen h)

end G52

end Bfm
