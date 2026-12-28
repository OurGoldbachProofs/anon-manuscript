import SolvableDescentAndGrunwaldSystems.SdgIntegration
import SolvableDescentAndGrunwaldSystems.SdgCentralSpan

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SolvableDescentAndGrunwaldSystems

/-! Coordinatewise prescription of every interior cell by independent binary signs. -/
variable {I : Type} {m n r : ℕ}

def bitPlane (g : Fin m → Fin n → Fin r → (I → ZMod 2)) (i : I) (k : Fin (r+1)) :=
  fun a b => integrateGrid g a b k i

theorem bit_plane_differences (g : Fin m → Fin n → Fin r → (I → ZMod 2))
    (a : Fin m) (b : Fin n) (c : Fin r) (i : I) :
    delta (fun x y z => bitPlane g i z x y) a.castSucc a.succ b.castSucc b.succ
      c.castSucc c.succ = g a b c i :=
  congrFun (congrFun (congrFun (congrFun (adjacent_integral g) a) b) c) i

end SolvableDescentAndGrunwaldSystems
