import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finsupp.SMul
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Tactic.Abel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace NoetherCalogeroMoserAndBrauerObstructions

/-- The Wang cocycle in the cyclotomic module of order eight. -/
def wangCocycle (g : (ZMod 8)ˣ) : ZMod 8 :=
  if g.val = 3 ∨ g.val = 5 then 4 else 0

theorem wangCocycle_add : ∀ g h, wangCocycle (g*h) =
    wangCocycle g + g.val * wangCocycle h := by
  decide +kernel

theorem wangCocycle_double : ∀ g, wangCocycle g + wangCocycle g = 0 := by
  decide +kernel

theorem wangCocycle_local : ∀ g : (ZMod 8)ˣ, ∃ r : ZMod 8,
    wangCocycle g = r - g.val * r := by
  decide +kernel

theorem wangCocycle_global : ¬ ∃ r : ZMod 8, ∀ g : (ZMod 8)ˣ,
    wangCocycle g = r - g.val * r := by
  decide +kernel

theorem wangUnit_square : ∀ g : (ZMod 8)ˣ, g*g = 1 := by
  decide +kernel

end NoetherCalogeroMoserAndBrauerObstructions
