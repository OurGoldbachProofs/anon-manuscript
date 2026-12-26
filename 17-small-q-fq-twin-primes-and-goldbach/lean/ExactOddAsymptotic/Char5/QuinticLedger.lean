import Std

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace ExactOddAsymptotic.Char5.QuinticLedger

/-- Integral numerators are supplied by exact quadrature, in units of 1/(4·10^30). -/
theorem common_rounding :
    44905 * (4*10^30 : Nat) < 179621671032045760281897834 * 10^9 ∧
    179621671032045760281897834 * 10^9 ≤ 44906 * (4*10^30 : Nat) := by decide

theorem refined_rounding :
    1553 * (4*10^30 : Nat) < 6213031710525899506275210 * 10^9 ∧
    6213031710525899506275210 * 10^9 ≤ 1554 * (4*10^30 : Nat) := by decide

theorem plain_margin : (13^13 : Nat)^2 < 125^3 * (3^3 * 10^10)^2 := by decide

theorem two_block_deficit :
    (125 : Nat)^9 * (8^8 * 3^3 * 22^22 * 9^9)^2 < (11^11 * 31^31)^2 := by decide

theorem area_change :
    5 * (2970240 * 11633440 : Nat) =
      18048 * (457 * 11633440 + 1433 * 2970240) ∧
    1433 * 18048 * (38675 : Nat) = 17196 * 5 * 11633440 := by decide

/-- Doubling the degree denominator restores the balanced factorization. -/
theorem restored_balance : 111 + 111 = (400 : Nat) - 178 ∧
    154 + 178 < 3 * (111 : Nat) ∧ 13 * (178 : Int) - 7 * 154 > 3*400 := by decide

theorem no_mixed_cancellation (u v x y c d : Int) :
    (u*v-c*(u+v)+d) + (x*y-c*(x+y)+d) -
      (u*y-c*(u+y)+d) - (x*v-c*(x+v)+d) = (u-x)*(v-y) := by
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_add]
  omega

end ExactOddAsymptotic.Char5.QuinticLedger
