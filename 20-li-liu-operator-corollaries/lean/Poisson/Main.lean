import Poisson.VariableEdge
import Poisson.Variation
import Poisson.SplitGain
import Poisson.Short
import Poisson.EvenGuard
import Poisson.CoupledGuard
import Poisson.Side
import Poisson.WallMixed
import Poisson.WallEven
import Poisson.WallDual
import Poisson.WallSigns
import Poisson.WallPrivate
import Poisson.WallShared
import Poisson.Transfer
import Poisson.StateResults

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace Poisson

theorem gains :
    0 < Mixed.margin ∧ 0 < Even.margin ∧ 0 < Coupled.margin :=
  ⟨Mixed.enough.2.2.2.2.2, Even.supports.2.2.2.2.2.2.2.2.2.2,
    Coupled.supports.2.2.2.2.2.2.2.2.2.2⟩

theorem exponents :
    (3125/7512:ℚ) < 40000/96153 ∧ (40000/96153:ℚ) < 416056/10^6 ∧
    (416056/10^6:ℚ) < 4161/10^4 ∧ 4161/10^4 < Mixed.barrier ∧
    Mixed.barrier < Mixed.critical ∧ Mixed.critical < Mixed.x ∧
    Mixed.x = 418879683287/10^12 ∧ Mixed.x < 41888/10^5 ∧
    (41888/10^5:ℚ) < 418888771606/10^12 ∧
    (100000/71559:ℚ) < 125000/89441 ∧ (125000/89441:ℚ) < 1398/1000 ∧
    (1398/1000:ℚ) < 139823/10^5 ∧ (139823/10^5:ℚ) < 13985/10^4 ∧
    13985/10^4 < Even.target ∧ Even.target < Even.x ∧
    Even.x = 14570464155/10^10 ∧ Even.x < 1457046943/10^9 ∧
    (50000/38031:ℚ) < 100000/76057 ∧ (100000/76057:ℚ) < 131523/10^5 ∧
    (131523/10^5:ℚ) < 1315395/10^6 ∧ (1315395/10^6:ℚ) < 13155/10^4 ∧
    13155/10^4 < Coupled.target ∧ Coupled.target < Coupled.x ∧
    Coupled.x = 13509427838/10^10 ∧ Coupled.x < 1350943026/10^9 := by decide +kernel

theorem uniformBounds :
    (2:ℕ)^1700 * 128^160 < 2^3071 ∧ 3^14*10^61 < (32:ℕ)^45 ∧
    6*256^2*64*10^28*10^16 < (10:ℕ)^61 ∧
    (1/4:ℚ) < 5/18 ∧ (1/3:ℚ) < 3/8 ∧
    (1/4:ℚ) * (1/8) = 1/32 ∧ (1/8:ℚ)^4 / (24*6) = 1/589824 := by decide +kernel

#print axioms uniformBounds
#print axioms gains
#print axioms exponents
end Poisson
