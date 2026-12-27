import GeneralizedFermatOrderThree.HexagonFibres
import Mathlib.Tactic.Linarith
import Mathlib.Data.Rat.Lemmas

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GeneralizedFermatOrderThree

/-- v(x) ≥ a, including x = 0. The last rule cancels an element of exact order. -/
structure Filtration (K : Type*) [Field K] where
  ge : K → ℚ → Prop
  mono {x : K} {a b : ℚ} : ge x a → b ≤ a → ge x b
  add {x y : K} {a : ℚ} : ge x a → ge y a → ge (x+y) a
  sub {x y : K} {a : ℚ} : ge x a → ge y a → ge (x-y) a
  mul {x y : K} {a b : ℚ} : ge x a → ge y b → ge (x*y) (a+b)
  shift {x y : K} {a b : ℚ} :
    (∀ t, ge x t ↔ t ≤ a) → ge (x*y) b → ge y (b-a)

variable {K : Type*} [Field K] (V : Filtration K)

def Exact (x : K) (a : ℚ) : Prop := ∀ t, V.ge x t ↔ t ≤ a

theorem ternaryDifference (u s z : K) (h : (1-u)*s = z-z^2*u) :
    (1-u)*(s-z^2) = z-z^2 := by
  linear_combination h

/-- Integral polynomial-rule error is retained before division by 1-u. -/
theorem ternaryChart (u s z du ds dz dz₂ : K) (m : ℚ)
    (hm : m ≤ 3) (hu : Exact V (1-u) (m/6))
    (h : (1-u)*s = z-z^2*u) (hr : V.ge (z-z^2) (1/2))
    (hi : V.ge u 0) (hd : V.ge du (m/2-2))
    (h₁ : V.ge dz (-1/2)) (h₂ : V.ge dz₂ (-1/2))
    (jet : V.ge ((1-u)*ds-((s-z^2)*du+dz-u*dz₂)) 0) :
    V.ge (s-z^2) (1/2-m/6) ∧ V.ge ds (-3/2+m/6) := by
  rw [← ternaryDifference u s z h] at hr
  have hs := V.shift hu hr
  refine ⟨hs, ?_⟩
  have aux : V.ge ((s-z^2)*du+dz-u*dz₂) (-3/2+m/3) :=
    V.sub (V.add (V.mono (V.mul hs hd) (by linarith)) (V.mono h₁ (by linarith)))
      (V.mono (V.mul hi h₂) (by linarith))
  have num := V.add (V.mono jet (by show -3/2+m/3 ≤ 0; linarith)) aux
  rw [sub_add_cancel] at num
  exact V.mono (V.shift hu num) (by linarith)

/-- The low-order branch of (1-z)u³ = 1+z, for an integral cubic unit. -/
theorem ternaryKummer (u z du dz : K) (m : ℚ) (hm : m ≤ 2)
    (hc : Exact V ((1-z)*3*u^2) 1)
    (hu : V.ge (1+u^3) 0) (hd : V.ge dz (m/2-1))
    (jet : V.ge ((1-z)*3*u^2*du-(1+u^3)*dz) 0) :
    V.ge du (m/2-2) := by
  have hu' := V.mul hu hd
  have hv := V.add (V.mono jet (by show 0+(m/2-1) ≤ 0; linarith)) hu'
  rw [sub_add_cancel] at hv
  exact V.mono (V.shift hc hv) (by linarith)

/-- Depth of each factor when the sum is below three times their separation. -/
theorem threeDepths (a b c m : ℚ)
    (hs : a+b+c=m/2) (h : m < 3)
    (hab : a < 1/2 → a = b ∧ a = c)
    (hbc : b < 1/2 → b = a ∧ b = c)
    (hca : c < 1/2 → c = a ∧ c = b) :
    a = m/6 ∧ b = m/6 ∧ c = m/6 := by
  have aux : a < 1/2 ∨ b < 1/2 ∨ c < 1/2 := by
    by_contra! bad
    linarith
  rcases aux with ha | hb | hc
  · obtain ⟨u,v⟩ := hab ha
    exact ⟨by linarith, by linarith, by linarith⟩
  · obtain ⟨u,v⟩ := hbc hb
    exact ⟨by linarith, by linarith, by linarith⟩
  · obtain ⟨u,v⟩ := hca hc
    exact ⟨by linarith, by linarith, by linarith⟩

theorem dyadicSquareDepth (a b : ℚ) (sum : a+b=1)
    (hab : a < 1 → a=b) (hba : b < 1 → b=a) :
    a=1/2 ∧ b=1/2 := by
  have heq : a=b := by
    by_cases h : a < 1
    · exact hab h
    · exact (hba (by linarith)).symm
  exact ⟨by linarith, by linarith⟩

theorem dyadicChart (t i r dt di dr : K) (h : ℚ)
    (hv : Exact V (1-t) h) (hp : V.ge (1+t) h)
    (hr : V.ge (r+i) (1-h)) (ht : V.ge dt (2*h-2)) (hi : V.ge di (-1))
    (hh : h ≤ 1)
    (jet : V.ge ((1-t)*dr-((r+i)*dt+(1+t)*di)) 0) :
    V.ge dr (-1) := by
  have aux : V.ge ((r+i)*dt+(1+t)*di) (h-1) :=
    V.add (V.mono (V.mul hr ht) (by linarith)) (V.mono (V.mul hp hi) (by linarith))
  have num := V.add (V.mono jet (by show h-1 ≤ 0; linarith)) aux
  rw [sub_add_cancel] at num
  exact V.mono (V.shift hv num) (by linarith)

theorem binarySimpleDerivative (z : K) (h : (2 : K) = 0) :
    1+2*z = 1 ∧ 1+6*z+12*z^2+8*z^3 = 1 := by
  constructor
  · rw [h, zero_mul, add_zero]
  · linear_combination (3*z+6*z^2+4*z^3)*h

def offThreeD (x : ℚ) : ℚ := -5*x/13 + 4/13 * min x (1/3)

theorem shortThreeLoss (k : ℚ) :
    k-offThreeD (4/3)-1/6 = k+16/39-1/6 ∧
    2*k-offThreeD (7/6)-2/6 = 2*k+27/78-1/3 ∧
    3*k-offThreeD (1/2)-1/2 = 3*k+7/78-1/2 := by
  norm_num [offThreeD, min_def]

#print axioms ternaryDifference
#print axioms ternaryChart
#print axioms ternaryKummer
#print axioms threeDepths
#print axioms dyadicSquareDepth
#print axioms dyadicChart
#print axioms binarySimpleDerivative
#print axioms shortThreeLoss

end GeneralizedFermatOrderThree
