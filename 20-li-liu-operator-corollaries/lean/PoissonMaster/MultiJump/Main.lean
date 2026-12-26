import PoissonMaster.MultiJump.VariableEdge
import PoissonMaster.MultiJump.Mixed
import PoissonMaster.MultiJump.EvenGuard
import PoissonMaster.MultiJump.CoupledGuard
import PoissonMaster.MultiJump.Side
import PoissonMaster.MultiJump.WallMixed
import PoissonMaster.MultiJump.WallEven
import PoissonMaster.MultiJump.WallDual
import PoissonMaster.MultiJump.WallSigns
import PoissonMaster.MultiJump.Transfer
import PoissonMaster.MultiJump.StateResults

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace PoissonMaster.MultiJump

theorem gains :
    0 < Mixed.margin ∧ 0 < Even.margin ∧ 0 < Coupled.margin :=
  ⟨Mixed.enough.2.2.2.2.2, Even.supports.2.2.2.2.2.2.2.2.2.2,
    Coupled.supports.2.2.2.2.2.2.2.2.2.2⟩

theorem exponents :
    (5000/12027:ℚ) < 416/1000 ∧ (416/1000:ℚ) < 3125/7512 ∧
    (3125/7512:ℚ) < 41619/10^5 ∧ (41619/10^5:ℚ) < 4163/10^4 ∧
    4163/10^4 < Mixed.barrier ∧ Mixed.barrier < Mixed.critical ∧
    Mixed.critical < Mixed.x ∧ Mixed.x = 418888771606/10^12 ∧
    Mixed.x < 4189/10^4 ∧ (4189/10^4:ℚ) < 41892/10^5 ∧
    (41892/10^5:ℚ) < 41892833/10^8 ∧
    (5000/3583:ℚ) < 100000/71559 ∧ (100000/71559:ℚ) < 13998/10^4 ∧
    (13998/10^4:ℚ) < 14/10 ∧ 14/10 < Even.target ∧ Even.target < Even.x ∧
    Even.x = 1457046943/10^9 ∧ Even.x < 1457052/10^6 ∧
    (500/381:ℚ) < 50000/38031 ∧ (50000/38031:ℚ) < 13172/10^4 ∧
    (13172/10^4:ℚ) < 132/100 ∧ (132/100:ℚ) < 1325/1000 ∧
    1325/1000 < Coupled.target ∧ Coupled.target < Coupled.x ∧
    Coupled.x = 1350943026/10^9 ∧ Coupled.x < 1350944/10^6 := by decide +kernel

end PoissonMaster.MultiJump
