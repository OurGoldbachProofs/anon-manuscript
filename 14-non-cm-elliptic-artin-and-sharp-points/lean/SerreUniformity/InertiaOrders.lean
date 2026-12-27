import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace SerreUniformity.InertiaOrders

/-- Inertia after semistable reduction up to scalar twist. The integers are
the original absolute ramification, the extra index and the projective order. -/
structure InertialData (p d : ℕ) where
  e : ℕ
  index : ℕ
  order : ℕ
  localDegree : e ≤ d
  scalarTwist : index ≤ 3
  tame : p - 1 ≤ e * index * order

inductive Polyhedral
  | alternatingFour
  | symmetricFour
  | alternatingFive

def maximumOrder : Polyhedral → ℕ
  | .alternatingFour => 3
  | .symmetricFour => 4
  | .alternatingFive => 5

theorem inertiaCeiling {p d : ℕ} (I : InertialData p d)
    (kind : Polyhedral) (h : I.order ≤ maximumOrder kind) :
    p ≤ 3 * maximumOrder kind * d + 1 := by
  have hh := Nat.mul_le_mul (Nat.mul_le_mul I.localDegree I.scalarTwist) h
  have he := le_trans I.tame hh
  rw [show d * 3 * maximumOrder kind = 3 * maximumOrder kind * d by ring] at he
  omega

theorem exceptionalCeiling {p d : ℕ} (I : InertialData p d)
    (kind : Polyhedral) (h : I.order ≤ maximumOrder kind) :
    p ≤ 15 * d + 1 := by
  have hu := inertiaCeiling I kind h
  cases kind <;> simp only [maximumOrder] at hu <;> omega

/-- On projective inertia the index of a tame descent can be halved
when its last quadratic step acts by scalars. -/
theorem localIndices {t : ℕ} (ht : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 6) :
    t / Nat.gcd t 2 ≤ 3 := by
  rcases ht with rfl | rfl | rfl | rfl | rfl <;> decide

def normalizerNS (p : ℕ) : ℕ := 2 * (p^2 - 1)
def normalizerS (p : ℕ) : ℕ := 2 * (p - 1)^2

theorem nsPrimeToLevel {p : ℕ} (hp : p.Prime) (h : 2 < p) : ¬ p ∣ normalizerNS p := by
  apply hp.not_dvd_mul (Nat.not_dvd_of_pos_of_lt (by decide) h)
  intro hv
  have hs : p ∣ p^2 := by rw [sq]; exact dvd_mul_right p p
  have ha := Nat.dvd_sub hs hv
  have hpos : 1 ≤ p^2 := Nat.one_le_pow 2 p (by omega)
  rw [Nat.sub_sub_self hpos] at ha
  exact hp.not_dvd_one ha

/-- Tate's Kummer degree divides the normalizer order. The last factor
accounts for the splitting twist. -/
theorem tatePole {p v n e : ℕ} (hp : p.Prime) (hn : ¬ p ∣ n)
    (he : ¬ p ∣ e) (hKummer : p ∣ n * (e * v)) : p ∣ v :=
  (hp.dvd_mul.mp ((hp.dvd_mul.mp hKummer).resolve_left hn)).resolve_left he

theorem poleInNS {p v e : ℕ} (hp : p.Prime) (hl : 2 < p) (he : e = 1 ∨ e = 2)
    (h : p ∣ normalizerNS p * (e * v)) : p ∣ v := by
  apply tatePole hp (nsPrimeToLevel hp hl) _ h
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

/-- A split semisimple element in this normalizer is scalar or trace zero. -/
theorem residueSigns {p q : ℕ} (h : p ∣ q - 1 ∨ p ∣ q + 1) (hq : 1 < q) :
    p ≤ q + 1 := by
  rcases h with h | h
  · exact le_trans (Nat.le_of_dvd (by omega) h) (by omega)
  · exact Nat.le_of_dvd (by omega) h

section Field

variable {F : Type*} [Field F]

def disc (a d : F) := a^2 - 4*d

theorem splitDiscriminant (x y : F) : disc (x+y) (x*y) = (x-y)^2 := by
  unfold disc
  ring

theorem nonsplitDiscriminant (a b u : F) :
    disc (2*a) (a^2-u*b^2) = u*(2*b)^2 := by
  unfold disc
  ring

theorem outsideTrace (a : F) : a + (-a) = 0 := add_neg_cancel a

/-- The five projective orders give the following trace test. -/
def polyTest (z : F) := (z-4)*z*(z-1)*(z-2)*(z^2-3*z+1)

theorem projectiveTest {x y z : F} (hxy : x*y ≠ 0)
    (hz : z*(x*y) = (x+y)^2)
    (h : x = y ∨ x+y = 0 ∨ x^2+x*y+y^2 = 0 ∨ x^2+y^2 = 0 ∨
      x^4+x^3*y+x^2*y^2+x*y^3+y^4 = 0) : polyTest z = 0 := by
  have h1 : (z-4)*(x*y) = (x-y)^2 := by linear_combination hz
  have h2 : (z-1)*(x*y) = x^2+x*y+y^2 := by linear_combination hz
  have h3 : (z-2)*(x*y) = x^2+y^2 := by linear_combination hz
  have h4 : (z^2-3*z+1)*(x*y)^2 = x^4+x^3*y+x^2*y^2+x*y^3+y^4 := by
    linear_combination (z*(x*y) + (x+y)^2 - 3*x*y) * hz
  unfold polyTest
  rcases h with h | h | h | h | h
  · rw [h, sub_self, zero_pow (by decide)] at h1
    rw [h] at hxy
    have he := (mul_eq_zero.mp h1).resolve_right hxy
    rw [he, zero_mul, zero_mul, zero_mul, zero_mul]
  · rw [h, zero_pow (by decide)] at hz
    rw [(mul_eq_zero.mp hz).resolve_right hxy, mul_zero, zero_mul, zero_mul, zero_mul]
  · rw [h] at h2
    rw [(mul_eq_zero.mp h2).resolve_right hxy, mul_zero, zero_mul, zero_mul]
  · rw [h] at h3
    rw [(mul_eq_zero.mp h3).resolve_right hxy, mul_zero, zero_mul]
  · rw [h] at h4
    rw [(mul_eq_zero.mp h4).resolve_right (pow_ne_zero 2 hxy), mul_zero]

end Field

end SerreUniformity.InertiaOrders

#print axioms SerreUniformity.InertiaOrders.inertiaCeiling
#print axioms SerreUniformity.InertiaOrders.exceptionalCeiling
#print axioms SerreUniformity.InertiaOrders.localIndices
#print axioms SerreUniformity.InertiaOrders.nsPrimeToLevel
#print axioms SerreUniformity.InertiaOrders.tatePole
#print axioms SerreUniformity.InertiaOrders.poleInNS
#print axioms SerreUniformity.InertiaOrders.residueSigns
#print axioms SerreUniformity.InertiaOrders.splitDiscriminant
#print axioms SerreUniformity.InertiaOrders.nonsplitDiscriminant
#print axioms SerreUniformity.InertiaOrders.outsideTrace
#print axioms SerreUniformity.InertiaOrders.projectiveTest
