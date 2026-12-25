import Poisson.VariableEdge
import Poisson.Mixed
import Poisson.EvenGuard
import Poisson.CoupledGuard
import Poisson.Side
import Poisson.WallMixed
import Poisson.WallEven
import Poisson.WallDual
import Poisson.WallSigns
import Poisson.Transfer
import Poisson.StateResults

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace Poisson

open Mixed in
theorem firstTwo :
    let gain := Band1.saving + Band2.saving
    let test := fun s : ℚ => width*(B-eps+s/2)-G-eps
    bracket (test Band1.saving) (-1185474620) ∧ test Band1.saving < 0 ∧
    bracket gain 409687267582 ∧ bracket (test gain) 1687648 ∧
    0 < test gain ∧ test gain < margin ∧
    cap1 + cap2 < cap ∧ cap < demand (41892/10^5) := by decide +kernel

theorem gains :
    0 < Mixed.margin ∧ 0 < Even.margin ∧ 0 < Coupled.margin :=
  ⟨Mixed.enough.2.2.2.2.2, Even.supports.2.2.2.2.2.2.2.2.2.2,
    Coupled.supports.2.2.2.2.2.2.2.2.2.2⟩

theorem exponents :
    (1000/2409:ℚ) < 5000/12027 ∧ 5000/12027 < Mixed.x ∧
    Mixed.x = 41892833/10^8 ∧ Mixed.x < 418930/10^6 ∧ Mixed.x < 418935/10^6 ∧
    (25/18:ℚ) < 5000/3583 ∧ 5000/3583 < Even.x ∧
    Even.x = 1457052/10^6 ∧ 14573/10^4-Even.x = 248/10^6 ∧
    (500/403:ℚ) < 500/381 ∧ 500/381 < Coupled.x ∧
    Coupled.x = 1350944/10^6 ∧ 13511/10^4-Coupled.x = 156/10^6 ∧
    (130/100:ℚ) < 500/381 ∧ (500/381:ℚ) < 132/100 := by decide +kernel

#print axioms firstTwo
#print axioms gains
#print axioms exponents
end Poisson
