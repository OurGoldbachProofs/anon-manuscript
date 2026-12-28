import NoetherCalogeroMoserAndBrauerObstructions.NcmBGroup

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

/-- Modulo two, the octic normal coordinate is an additive character. -/
def brauerLow : ZMod 8 →+* ZMod 2 := ZMod.castHom (by decide) _

theorem brauerLow_weight : ∀ n m, brauerLow (brauerWeight n m) = 1 := by
  decide +kernel

theorem brauerLow_mul (g h : Brauer64) :
    brauerLow (g*h).l = brauerLow g.l + brauerLow h.l := by
  change brauerLow (g.l * brauerWeight h.n h.m + h.l) = _
  rw [map_add, map_mul, brauerLow_weight, mul_one]

theorem brauerMiddle_mul (g h : Brauer64) : (g*h).m = g.m + h.m := rfl

set_option maxHeartbeats 1500000 in
/-- The central coordinate can be eliminated before checking commutation. -/
theorem brauerCoordinate_check :
    ∀ (a b p q : ZMod 2) (z w : ZMod 8),
    p*b = a*q → z * brauerWeight p q + w = w * brauerWeight a b + z →
    b * brauerLow w = q * brauerLow z := by
  decide +kernel

theorem brauerCoordinate_symm {g h : Brauer64} (e : g*h = h*g) :
    g.m * brauerLow h.l = h.m * brauerLow g.l := by
  have ek : g.k + h.k + h.n * g.m = h.k + g.k + g.n * h.m := congrArg Brauer64.k e
  rw [add_comm h.k g.k] at ek
  exact brauerCoordinate_check _ _ _ _ _ _ (add_left_cancel ek) (congrArg Brauer64.l e)

end NoetherCalogeroMoserAndBrauerObstructions
