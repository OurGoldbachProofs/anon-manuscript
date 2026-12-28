import BostonMarkinMinimalRamificationLifting.BmrAffineBracket
import BostonMarkinMinimalRamificationLifting.BmrDiagonalMaps
import BostonMarkinMinimalRamificationLifting.BmrDiagonalSize
import BostonMarkinMinimalRamificationLifting.BmrInterfaces

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

noncomputable section

namespace BostonMarkinMinimalRamificationLifting

variable {c m d : ℕ}

def slope (g : model c m d) : ZMod (4^c) := 1 + 4 * (toRotor g).b

theorem slope_mul (a b : model c m d) : slope (a*b) = slope a * slope b := by
  unfold slope
  rw [map_mul]
  change 1 + 4 * (rotorMul _ _).b = _
  simp only [rotorMul]
  ring

theorem slope_on_letter (i : Places d) :
    slope (inertia c m i) = if i = some none then 5 else 1 := by
  rcases i with _|(_|j)
  · change 1 + 4 * (0 : ZMod (4^c)) = 1
    ring
  · change 1 + 4 * (1 : ZMod (4^c)) = 5
    ring
  · change 1 + 4 * (0 : ZMod (4^c)) = 1
    ring

theorem slope_frob (F : FrobeniusSystem d) (h : CyclotomicFrobenius F) :
    slope (F (model c m d) (inertia c m) none) = 113 :=
  h _ (model_two c m d) (inertia c m) c slope
    (by change 1 + 4 * (0 : ZMod (4^c)) = 1; ring) slope_mul slope_on_letter

end BostonMarkinMinimalRamificationLifting

end
