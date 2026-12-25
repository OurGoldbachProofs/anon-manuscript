import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option warningAsError true

namespace MultiModulus

theorem originalDebit :
    (4 : ℚ) * (13/50) * (87/100 - 2*(13/50))^2 /
      ((87/100)^2*(2-87/100)^2) = 12740000/96648561 := by norm_num

theorem originalPrice (T Q : ℚ) (t : T ≤ 455338763575 / 10^12)
    (q : Q ≤ 1016222685245 / 10^12) :
    14018301 / 10^9 < 1 - T - 3/5*(Q - 12740000/96648561) := by
  linarith

/-- Necessary constraints from one, five, and six short primes. -/
theorem constantWall (u v w : ℚ)
    (single : 1 - u ≤ 0) (five : 1 - 5*u + 10*v ≤ 0)
    (six : 1 - 6*u + 15*v - 10*w ≤ 0) :
    2 ≤ 3*u - 1 ∧ 3/5 ≤ 2*u - 1 - v ∧
    9/5 ≤ 4*u - 1 - 3*v ∧ 9/10 ≤ 3*u - 1 - 3*v + w := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem constantWitness :
    (1:ℚ) - 5 + 10*(2/5) = 0 ∧
    (1:ℚ) - 6 + 15*(2/5) - 10*(1/10) = 0 := by norm_num

/-- Penalize a short pair only where five short primes can coexist. -/
noncomputable def penalty (x y : ℝ) : ℝ :=
  if 2 < x + 3*(113/125) - 2*y then max 0 (7*(x+y)-5) else 0

theorem penaltyNonneg (x y : ℝ) : 0 ≤ penalty x y := by
  unfold penalty
  split <;> simp

theorem pairForced (x y v w r : ℝ) (total : 2 < x+y+v+w+r)
    (f : v+y < 113/125) (g : w+y < 113/125) (h : r+y < 113/125) :
    7*(x+y)-5 ≤ penalty x y := by
  have hxy : 2 < x+3*(113/125)-2*y := by linarith
  simp [penalty, hxy]

theorem fullFive (s : Finset (Fin 5 × Fin 5)) (x : Fin 5 → ℝ)
    (e : s.card = 10) (ht : 8 ≤ ∑ ij ∈ s, (x ij.1 + x ij.2))
    (h : ∀ ij ∈ s, 7*(x ij.1+x ij.2)-5 ≤ penalty (x ij.1) (x ij.2)) :
    1-5 + (∑ ij ∈ s, (1 - penalty (x ij.1) (x ij.2))) ≤ 0 := by
  have hp := Finset.sum_le_sum h
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, e] at hp
  rw [Finset.sum_sub_distrib, Finset.sum_const, e]
  norm_num at hp ⊢
  linarith

/-- The complementary short triple is charged five if only one pair is long. -/
theorem loneLong (p q x y v : ℝ) (total : 2 < p+q+x+y+v)
    (hx : p+x < 113/125) (hy : q+x < 113/125) :
    x-y-v < -(24/125) := by linarith

/-- If just two long pairs meet at p, their other ends are large. -/
theorem twoLong (p r y : ℝ) (hl : 2-113/125 < p+r)
    (hs : p+y < 113/125) : y+24/125 < r := by linarith

theorem fivePrice (j k cost paid : ℝ) (hj : j+k=10) (hc : 0 ≤ cost)
    (hk : (k=1 ∧ 5 ≤ paid) ∨ (k=2 ∧ 4 ≤ paid) ∨ (3 ≤ k ∧ k ≤ paid)) :
    1-5+j-cost-paid ≤ 0 := by
  rcases hk with h|h|h <;> linarith

theorem manyTriples (s j k cost paid : ℝ) (hs : 6 ≤ s)
    (hj : 2*j ≤ s*(s-1)) (hk : s*(s-1)*(s-2) ≤ 12*k)
    (hp : k ≤ paid) (hc : 0 ≤ cost) : 1-s+j-cost-paid ≤ 0 := by
  have he : 0 ≤ (s-1)*(s-2)*(s-6) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  linarith

/-- All short primes in the presence of one large prime. -/
theorem largePrime (s j k cost paid : ℝ)
    (hs : s=1 ∨ s=2 ∨ s=3 ∨ s=4) (hj : 2*j = s*(s-1))
    (hk : 6*k = s*(s-1)*(s-2)) (hp : k ≤ paid) (hc : 0 ≤ cost) :
    1-s+j-cost-paid ≤ 0 := by
  rcases hs with h|h|h|h <;> subst s <;> linarith

/-- Conservative rational enclosures for the five separate loss integrals. -/
structure CellBudget (t p u v w : ℝ) : Prop where
  triple : t ≤ 644164/1000000
  pair : p ≤ 123374/1000000
  four : u ≤ 200186/1000000
  five : v ≤ 29846/1000000
  rest : w ≤ 1248/1000000

theorem priceMargin {t p u v w : ℝ} (h : CellBudget t p u v w) :
    59/50000 < 1-t-p-u-v-w := by
  rcases h with ⟨a,b,c,d,e⟩
  linarith

/-- Finite inequality before sending the rounding errors to zero.
    The terms have already been multiplied by log X. -/
theorem compareWindows {t p u v w : ℝ} (h : CellBudget t p u v w)
    (short primeLong hS hL gS gL mass errS errL : ℝ)
    (pos : 0 ≤ mass) (minor : hS-gS ≤ short)
    (rounding : mass*hL-errS ≤ hS)
    (price : primeLong-(t+p+u+v+w) ≤ hL-gL)
    (pnt : 1-errL ≤ primeLong) :
    59/50000*mass - (gS-mass*gL) - errS - mass*errL ≤ short := by
  have h1 : 59/50000 - errL ≤ hL-gL := by linarith [priceMargin h]
  linarith only [minor, rounding, mul_le_mul_of_nonneg_left h1 pos]

end MultiModulus
#print axioms MultiModulus.originalDebit
#print axioms MultiModulus.originalPrice
#print axioms MultiModulus.constantWall
#print axioms MultiModulus.constantWitness
#print axioms MultiModulus.penaltyNonneg
#print axioms MultiModulus.pairForced
#print axioms MultiModulus.fullFive
#print axioms MultiModulus.loneLong
#print axioms MultiModulus.twoLong
#print axioms MultiModulus.fivePrice
#print axioms MultiModulus.manyTriples
#print axioms MultiModulus.largePrime
#print axioms MultiModulus.priceMargin
#print axioms MultiModulus.compareWindows
