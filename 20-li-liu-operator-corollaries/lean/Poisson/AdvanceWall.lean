import Poisson.AdvanceWallUpper
import Poisson.AdvanceWallEven0
import Poisson.AdvanceWallEven1
import Poisson.AdvanceWallEven2
import Poisson.AdvanceWallEven3
import Poisson.AdvanceWallEven4
import Poisson.AdvanceWallEven5
import Poisson.AdvanceWallDual0
import Poisson.AdvanceWallDual1
import Poisson.WallShared
import Poisson.WallMixed

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
namespace Poisson.ReversePower

/-- The charge for deletion of a mark. -/
theorem marked {ι : Type} [Fintype ι] (y : ι → ℝ) (s j k m a b c d : ℝ)
    (hs : ∑ i, y i = s) (hj : ∑ i, (y i)^2 = j) (hk : ∑ i, (y i)^3 = k) :
    ∑ i, y i*(m+a*y i+b*j+c*(y i)^2+d*k) =
      s*m+(a+s*b)*j+(c+s*d)*k := by
  simp_rw [show ∀ i, y i*(m+a*y i+b*j+c*(y i)^2+d*k) =
    y i*(m+b*j+d*k)+(y i)^2*a+(y i)^3*c from fun _ => by ring]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    ← Finset.sum_mul, hs, hj, hk]
  ring

/-- The parent and child perturbation each have an L² residual. -/
theorem residual (u v y z : ℝ) :
    z*(2*(u+v)*y-z*y^2) ≤ 2*(u^2+v^2) := by
  nlinarith only [sq_nonneg (u-v), sq_nonneg (z*y-u-v)]

theorem weight (m s r t : ℝ) (hs : s+r=m) (ht : 4*t^2 ≤ s*r) :
    16*t^2 ≤ m^2 := by
  subst m
  nlinarith only [ht,sq_nonneg (s-r)]

abbrev survives (x : ℚ) (debt u v w : ℕ) : Prop :=
  let b := 2*x/(1+2*x)-1/10^10
  0 < b ∧ b < 1 ∧ 2*((u:ℚ)+v)/(1-b/2)+w+1+10^6 < debt


theorem shifts :
    survives (139801/10^5) 37663288 679925 667830 0 ∧
    survives (139801/10^5) 34304753 1060309 1066687 0 ∧
    survives (139801/10^5) 12017302 1743644 1714380 0 ∧
    survives (32881/25000) 14339382 388624 398567 5507 ∧
    survives (32881/25000) 8905526 525951 531046 9969 ∧
    survives (32881/25000) 10167808 654946 675481 12932 := by decide +kernel

theorem bounds :
    (5000000/12019077:ℚ) < 832019/2000000 ∧ (832019/2000000:ℚ) < 41601/10^5 ∧
    (832019/2000000:ℚ) - 5000000/12019077 < 42/10^7 ∧
    (139765/10^5:ℚ) < 25000/17887 ∧ (25000/17887:ℚ) < 1397779/10^6 ∧
    (1397779/10^6:ℚ) - 25000/17887 < 12/10^5 ∧
    (131507/10^5:ℚ) < 2500000/1901011 ∧ (2500000/1901011:ℚ) < 82199/62500 ∧
    (82199/62500:ℚ) - 2500000/1901011 < 1/10^4 := by decide +kernel

#print axioms marked
#print axioms residual
#print axioms weight
#print axioms shifts
#print axioms bounds
end Poisson.ReversePower
