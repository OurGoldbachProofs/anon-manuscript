import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace EllipticQuotient

section
variable {K : Type*} [CommRing K]

def rhs (b c : K) : K := c^3 + 36*b*c^2 - 144*b^2*c - 576*b^3
def cubic (a b c : K) : K := 64*a^3 - rhs b c
def first (a b c : K) : K := -a * (64*a^3 - 4*c^3 + 576*c*b^2)
def second (a b c : K) : K := 2*b * (64*a^3 - 4*c^3)
def third (a b c : K) : K := 2*(64*a^3)*c + c^4 + 288*b^2*c^2 - 6912*b^4

theorem invariant (a b c : K) (h : cubic a b c = 0) :
    cubic (first a b c) (second a b c) (third a b c) = 0 := by
  have he := sub_eq_zero.mp (show 64*a^3 - rhs b c = 0 from h)
  unfold cubic first second third
  rw [mul_pow, show (-a)^3 = -(a^3) by ring, ← mul_assoc, mul_neg, he]
  unfold rhs
  ring

theorem derivativeIdentity (z : K) :
    3 * cubic 0 1 z - (z+12)*(144 - 72*z - 3*z^2) = 1152*z := by
  unfold cubic rhs
  ring

/-- A line y = ax+c through an elliptic triple goes to the line through
    the three images under multiplication by -2. Denominators are cleared. -/
theorem lineImage (x y a c : K) (hy : y = a*x+c) (he : y^2 = x^3 + 16) :
    first a 1 c * (2*y*(x^4-128*x)) + second a 1 c * (x^6+320*x^3-2048) +
      third a 1 c * (8*y^3) = 0 := by
  let q := (128*a^3-8*c^3)*x^3 - 1152*a^2*c*x^2 -
    (1024*a^4*c+8*a*c^4+1152*a*c^2)*x -
    (1024*a^3*c^2+16384*a^3+8*c^5+2432*c^3)
  calc
    _ = (x^3+16-y^2)*q := by
      rw [hy]
      unfold first second third q
      ring
    _ = 0 := by rw [he, sub_self, zero_mul]
end

section
variable {K : Type*} [Field K] [CharZero K]

theorem noCommonRoot (z : K) (h : cubic 0 1 z = 0) (hd : 144 - 72*z - 3*z^2 = 0) :
    False := by
  have hi := derivativeIdentity z
  rw [h, hd, mul_zero, mul_zero, sub_zero] at hi
  have hz := (mul_eq_zero.mp hi.symm).resolve_left (by norm_num)
  rw [hz] at h
  norm_num [cubic, rhs] at h

theorem noBasePoint (a b c : K) (h₁ : first a b c = 0)
    (h₂ : second a b c = 0) (h₃ : third a b c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  unfold first at h₁
  unfold second at h₂
  unfold third at h₃
  by_cases hb : b = 0
  · subst b
    rcases mul_eq_zero.mp h₁ with h | h
    · have ha := neg_eq_zero.mp h
      subst a
      norm_num at h₃
      simp [h₃]
    · norm_num at h
      rw [sub_eq_zero.mp h] at h₃
      ring_nf at h₃
      norm_num at h₃
      subst c
      norm_num at h
      simp [h]
  · have he := (mul_eq_zero.mp h₂).resolve_left (mul_ne_zero (by norm_num) hb)
    rw [he, zero_add] at h₁
    have hzero : a = 0 ∨ c = 0 := by
      rcases mul_eq_zero.mp h₁ with ha | hc
      · exact Or.inl (neg_eq_zero.mp ha)
      · exact Or.inr ((mul_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right
          (pow_ne_zero 2 hb))).resolve_left (by norm_num))
    have hc : c = 0 := by
      rcases hzero with ha | hc
      · rw [ha] at he
        norm_num at he
        exact he
      · exact hc
    subst c
    norm_num at h₃
    exact (hb h₃).elim
end

section
variable {E : Type*} [AddCommGroup E] (w : E →+ E) (t T : E)

/-- The translated graph has total coordinate sum zero. -/
theorem zeroSum (hw : ∀ x, w (w x) = -x - w x) :
    t + (w t + T) + (w (w t) - T) = 0 := by
  rw [hw]
  abel

/-- Cyclic rotation sends the label y - w x to w² T. -/
theorem cyclicLabel (hw : ∀ x, w (w x) = -x - w x) :
    (w (w t) - T) - w (w t + T) = w (w T) := by
  rw [map_add, hw T]
  abel

theorem thirdPower (hw : ∀ x, w (w x) = -x - w x) : w (w (w t)) = t := by
  rw [hw (w t), hw t]
  abel

theorem distinctLabels (hw : ∀ x, w (w x) = -x - w x) (h : w T ≠ T) :
    w (w T) ≠ T ∧ w (w T) ≠ w T := by
  have he := thirdPower w T hw
  constructor
  · intro h₂
    exact h ((congrArg w h₂).symm.trans he)
  · intro h₂
    exact h (h₂.symm.trans ((congrArg w h₂).symm.trans he))

theorem minusDoubleGraph (ht : T + T + T = 0) :
    -(w t + T) - (w t + T) = w (-t - t) + T ∧
    -(w (w t) - T) - (w (w t) - T) = w (w (-t - t)) - T := by
  have h : -(T+T) = T := neg_eq_of_add_eq_zero_left (by rw [← add_assoc, ht])
  simp only [map_sub, map_neg]
  constructor
  · calc
      _ = -w t - w t + -(T+T) := by abel
      _ = _ := by rw [h]
  · calc
      _ = -w (w t) - w (w t) - -(T+T) := by abel
      _ = _ := by rw [h]
end

theorem torsionTangent {K : Type*} [CommRing K] (x : K) (h : x^3 = -4) :
    9*x^4 = 4*(-3)*(x+2*x) := by
  rw [show x^4 = x*x^3 by ring, h]
  ring

/-- A transposition cannot preserve the direction (1,w,w²). -/
theorem reversedSlope {K : Type*} [CommRing K] [IsDomain K] (w : K)
    (h : w^2 + w + 1 = 0) (hne : w ≠ 1) : w^2 ≠ w := by
  have hn : w ≠ 0 := by
    intro he
    rw [he, zero_pow (by decide : (2:ℕ) ≠ 0), zero_add, zero_add] at h
    exact one_ne_zero h
  intro he
  exact hne (mul_left_cancel₀ hn (by rw [← pow_two, he, mul_one]))

/-- Five nonidentity permutations of (1,m,-1-m), tested in the first two slots. -/
theorem fiveDeterminants (m : ℤ) (hm : 2 ≤ m) :
    -1-m ≠ m ∧ 1 ≠ m*m ∧ -1-m ≠ m*m ∧
    1 ≠ m*(-1-m) ∧ m ≠ m*(-1-m) := by
  constructor
  · omega
  have h : 4 ≤ m*m := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

def imageDegree (m : ℕ) : ℕ := 1 + m^2 + (m+1)^2

theorem degreeFormula (m : ℕ) : imageDegree m = 2*(m^2 + m + 1) := by
  unfold imageDegree
  ring

theorem unbounded (B : ℕ) : ∃ m ≥ 2, B < imageDegree m := by
  refine ⟨B+2, by omega, ?_⟩
  rw [degreeFormula]
  omega

theorem noDelta (g δ : ℕ) (hg : g = 1) (h : g + δ = (3-1)*(3-2)/2) :
    δ = 0 := by omega

/-- Orders of successive graph approximations on a ramified invariant branch. -/
theorem orderGain (v : ℕ → ℕ) (h₀ : 1 ≤ v 0) (h : ∀ n, 2*v n ≤ v (n+1))
    (n : ℕ) : 2^n ≤ v n := by
  induction n with
  | zero => exact h₀
  | succ n ih =>
    rw [pow_succ, Nat.mul_comm]
    exact (Nat.mul_le_mul_left 2 ih).trans (h n)

theorem punctureBudget (q r e : ℕ) (hq : 1 < q) (he : 0 < e)
    (rh : r*(q-1) ≤ 2*(q-1)) (intersection : r = 3*e) : False := by
  have h : r ≤ 2 := le_of_mul_le_mul_right rh (by omega)
  omega

#print axioms invariant
#print axioms derivativeIdentity
#print axioms lineImage
#print axioms noCommonRoot
#print axioms noBasePoint
#print axioms zeroSum
#print axioms cyclicLabel
#print axioms thirdPower
#print axioms distinctLabels
#print axioms minusDoubleGraph
#print axioms torsionTangent
#print axioms reversedSlope
#print axioms fiveDeterminants
#print axioms degreeFormula
#print axioms unbounded
#print axioms noDelta
#print axioms orderGain
#print axioms punctureBudget

end EllipticQuotient
