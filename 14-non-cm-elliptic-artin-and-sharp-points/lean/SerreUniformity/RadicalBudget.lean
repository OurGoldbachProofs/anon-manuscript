import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformity.RadicalBudget

/-- Primitive exponents after cancelling the common ideal, away from 2 and 3. -/
def residual (a b : ℕ) := (3*a - min (3*a) (2*b), 2*b - min (3*a) (2*b))

theorem modelInvariant (a b t : ℕ) :
    residual (a+4*t) (b+6*t) = residual a b := by
  unfold residual
  apply Prod.ext <;> simp only <;> omega

theorem scalarTwist (a b t : ℕ) :
    residual (a+2*t) (b+3*t) = residual a b := by
  unfold residual
  apply Prod.ext <;> simp only <;> omega

theorem kodairaTriples :
    residual 1 1 = (1,0) ∧ residual 1 2 = (0,1) ∧
    residual 2 2 = (2,0) ∧ residual 2 3 = (0,0) := by decide

theorem noUniversalPowers : ¬ ∀ a b : ℕ, 3 ∣ (residual a b).1 ∧ 2 ∣ (residual a b).2 := by
  intro h
  exact (by decide : ¬ 3 ∣ (residual 1 1).1) (h 1 1).1

def cFour (a : ℤ) := -48*a
def cSix (b : ℤ) := -864*b
def discriminant (a b : ℤ) := -16*(4*a^3+27*b^2)

theorem cubicIdentity (a b : ℤ) :
    cFour a ^ 3 - cSix b ^ 2 = 1728 * discriminant a b := by
  unfold cFour cSix discriminant
  ring

theorem concreteCancellation :
    discriminant 5 5 = -18800 ∧ discriminant 5 25 = -278000 ∧
    discriminant 25 25 = -1270000 ∧
    (cFour 5 ^ 3 / 691200) % 25 = 5 ∧
    (cSix 25 ^ 2 / 3456000) % 25 = 10 := by decide

theorem pointDeficit (n d : ℕ) : d ≤ n + (d - n) := by omega

/-- All masses are normalized by the absolute field degree. S includes 2 and 3. -/
structure Contacts where
  height : ℝ
  zero : ℝ
  one : ℝ
  poles : ℝ
  deficitThree : ℝ
  deficitTwo : ℝ
  fieldCost : ℝ
  constant : ℝ

def EffectiveVojta (c : Contacts) (eps : ℝ) : Prop :=
  (1-eps)*c.height ≤ c.fieldCost + c.zero + c.one + c.poles + c.constant

def weightedDefect (c : Contacts) :=
  2*c.deficitThree + 3*c.deficitTwo + 6*(c.fieldCost + c.constant)

structure DivisorBounds (c : Contacts) (p : ℕ) : Prop where
  atZero : 3*c.zero ≤ c.height + c.deficitThree
  atOne : 2*c.one ≤ c.height + c.deficitTwo
  atInfinity : (p : ℝ)*c.poles ≤ c.height

theorem heightBudget {c : Contacts} {p : ℕ} {eps : ℝ}
    (ha : EffectiveVojta c eps) (hd : DivisorBounds c p) :
    (1-6*eps)*c.height ≤ 6*c.poles + weightedDefect c := by
  unfold weightedDefect
  unfold EffectiveVojta at ha
  linarith [hd.atZero, hd.atOne]

theorem poleBudget {c : Contacts} {p : ℕ} {eps : ℝ}
    (ha : EffectiveVojta c eps) (hd : DivisorBounds c p) (he : 6*eps ≤ 1) :
    ((1-6*eps)*p-6)*c.poles ≤ weightedDefect c := by
  have h := mul_le_mul_of_nonneg_left hd.atInfinity (sub_nonneg.mpr he)
  linarith [heightBudget ha hd]

theorem ratioBound {c : Contacts} {p : ℕ} {r : ℝ}
    (ha : EffectiveVojta c (1/60)) (hd : DivisorBounds c p)
    (hm : 0 < c.poles) (hr : weightedDefect c ≤ r*c.poles) :
    9 * (p : ℝ) ≤ 60 + 10*r := by
  have h := poleBudget ha hd (by norm_num)
  apply le_of_mul_le_mul_right _ hm
  linarith

theorem semistableBudget {c : Contacts} {p : ℕ}
    (ha : EffectiveVojta c (1/60)) (hd : DivisorBounds c p)
    (hz : c.deficitThree = 0) (ho : c.deficitTwo = 0) :
    9*c.height ≤ 60*(c.poles+c.fieldCost+c.constant) := by
  have h := heightBudget ha hd
  unfold weightedDefect at h
  linarith

theorem costOfMovingField (disc extension extra M H : ℝ)
    (hdisc : extension = disc+extra)
    (hs : 9*H ≤ 60*(M+extension)) :
    9*H ≤ 60*(M+disc+extra) := by linarith

theorem integralCase {c : Contacts} {p : ℕ}
    (ha : EffectiveVojta c (1/60)) (hd : DivisorBounds c p)
    (hp : c.poles = 0) : 9*c.height ≤ 10*weightedDefect c := by
  linarith [heightBudget ha hd]

end SerreUniformity.RadicalBudget

#print axioms SerreUniformity.RadicalBudget.modelInvariant
#print axioms SerreUniformity.RadicalBudget.scalarTwist
#print axioms SerreUniformity.RadicalBudget.kodairaTriples
#print axioms SerreUniformity.RadicalBudget.noUniversalPowers
#print axioms SerreUniformity.RadicalBudget.cubicIdentity
#print axioms SerreUniformity.RadicalBudget.concreteCancellation
#print axioms SerreUniformity.RadicalBudget.pointDeficit
#print axioms SerreUniformity.RadicalBudget.heightBudget
#print axioms SerreUniformity.RadicalBudget.poleBudget
#print axioms SerreUniformity.RadicalBudget.ratioBound
#print axioms SerreUniformity.RadicalBudget.semistableBudget
#print axioms SerreUniformity.RadicalBudget.costOfMovingField
#print axioms SerreUniformity.RadicalBudget.integralCase
